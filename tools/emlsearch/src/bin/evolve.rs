//! Evolutionary + Tamari + Bit-Opcode EML Program Searcher.
//!
//! Mirrors the exact lower-cut complex `eml` arithmetic (`arg in [-pi, pi)`,
//! `ln 0 = -inf`, quarter-turn trig reduction, ulp cancellation snap, and
//! overflow/underflow rejection) from `tools/emlsearch/src/main.rs`.
//!
//! Usage:
//!   evolve [--seconds 35] [--seed 42] [--max-k 65] [--strict] [--pool-k 15]
//!          [--closure-k 19] [--threads N] [--tol 1e-11] [--targets id1,id2,...]
//!
//! Outputs `HIT\t<id>\t<K>\t<ln0>\t<err>\t<word>` lines for any candidate within `tol`,
//! followed by a summary table of best hits and closest near-misses per target.

use std::collections::{HashMap, HashSet};
use std::f64::consts::{LN_2, PI};
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

// ---------------------------------------------------------------------------
// Exact lower-cut complex EML arithmetic (matching tools/emlsearch/src/main.rs)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct C {
    re: f64,
    im: f64,
}

#[inline]
fn js_round(x: f64) -> f64 {
    (x + 0.5).floor()
}

#[inline]
fn is_neg_zero(x: f64) -> bool {
    x == 0.0 && x.is_sign_negative()
}

fn reduced_trig(im: f64) -> C {
    if !im.is_finite() {
        return C { re: f64::NAN, im: f64::NAN };
    }
    let quarter = PI / 2.0;
    let steps = js_round(im / quarter);
    let delta = im - steps * quarter;
    let sine = if delta == 0.0 { 0.0 } else { delta.sin() };
    let cosine = if delta == 0.0 { 1.0 } else { delta.cos() };
    let axis = (steps.rem_euclid(4.0) as i32) & 3;
    match axis {
        0 => C { re: cosine, im: sine },
        1 => C { re: -sine, im: cosine },
        2 => C { re: -cosine, im: -sine },
        _ => C { re: sine, im: -cosine },
    }
}

fn cis(im: f64, mag: f64) -> C {
    let t = reduced_trig(im);
    if mag == f64::INFINITY {
        let f = |p: f64| {
            if p == 0.0 {
                0.0
            } else if p > 0.0 {
                f64::INFINITY
            } else {
                f64::NEG_INFINITY
            }
        };
        return C { re: f(t.re), im: f(t.im) };
    }
    C { re: mag * t.re, im: mag * t.im }
}

#[inline]
fn signed_zero(p: f64) -> f64 {
    if p < 0.0 || is_neg_zero(p) {
        -0.0
    } else {
        0.0
    }
}

fn underflow_cis(im: f64) -> C {
    let t = reduced_trig(im);
    C { re: signed_zero(t.re), im: signed_zero(t.im) }
}

fn cexp(z: C) -> C {
    if z.re == f64::NEG_INFINITY && z.im.is_finite() {
        return underflow_cis(z.im);
    }
    if z.re == f64::INFINITY && z.im.is_finite() {
        return cis(z.im, f64::INFINITY);
    }
    if !z.re.is_finite() || !z.im.is_finite() {
        return C { re: f64::NAN, im: f64::NAN };
    }
    let m = z.re.exp();
    if m == 0.0 {
        return underflow_cis(z.im);
    }
    if m == f64::INFINITY {
        return cis(z.im, f64::INFINITY);
    }
    cis(z.im, m)
}

fn log_mag(re: f64, im: f64) -> f64 {
    let (ax, ay) = (re.abs(), im.abs());
    let large = f64::MAX / 4.0;
    if ax > large || ay > large {
        return (ax / 2.0).hypot(ay / 2.0).ln() + LN_2;
    }
    ax.hypot(ay).ln()
}

fn clog(z: C) -> C {
    if z.re == 0.0 && z.im == 0.0 {
        if is_neg_zero(z.re) {
            return C { re: f64::NEG_INFINITY, im: -PI };
        }
        return C { re: f64::NEG_INFINITY, im: if is_neg_zero(z.im) { -0.0 } else { 0.0 } };
    }
    let arg = if z.re < 0.0 && z.im == 0.0 { -PI } else { z.im.atan2(z.re) };
    let re = log_mag(z.re, z.im);
    if re.is_nan() || arg.is_nan() {
        return C { re: f64::NAN, im: f64::NAN };
    }
    C { re, im: arg }
}

#[inline]
fn unit_ulp(s: f64) -> f64 {
    let ax = s.abs();
    if !(ax > 0.0) || !ax.is_finite() {
        0.0
    } else {
        2f64.powi(ax.log2().floor() as i32 - 52)
    }
}

#[inline]
fn cancelled(diff: f64, l: f64, r: f64) -> f64 {
    if diff == 0.0 || !diff.is_finite() {
        return diff;
    }
    let scale = l.abs().max(r.abs());
    if scale > 0.0 && diff.abs() <= 2.0 * unit_ulp(scale) {
        0.0
    } else {
        diff
    }
}

#[inline]
fn eml(x: C, y: C) -> C {
    let a = cexp(x);
    let b = clog(y);
    let re = cancelled(a.re - b.re, a.re, b.re);
    let im = cancelled(a.im - b.im, a.im, b.im);
    if re.is_nan() || im.is_nan() {
        C { re: f64::NAN, im: f64::NAN }
    } else {
        C { re, im }
    }
}

#[inline]
fn exp_underflows(a: C) -> bool {
    if !a.re.is_finite() || !a.im.is_finite() {
        return false;
    }
    if a.re == 0.0 && a.im == 0.0 {
        return false;
    }
    let m = a.re.exp();
    m == 0.0 || m < 2f64.powi(-1022)
}

#[inline]
fn part_key(x: f64) -> u64 {
    if x == 0.0 {
        return if x.is_sign_negative() { 1 } else { 2 };
    }
    if x == f64::INFINITY {
        return 3;
    }
    if x == f64::NEG_INFINITY {
        return 4;
    }
    let b = x.to_bits();
    let rounded = b.wrapping_add(1u64 << 15) >> 16;
    rounded | (1u64 << 63)
}

#[inline]
fn val_key(v: C) -> u128 {
    ((part_key(v.re) as u128) << 64) | (part_key(v.im) as u128)
}

#[inline]
fn coarse_bits(x: f64) -> i64 {
    if x == 0.0 {
        return 0;
    }
    if !x.is_finite() {
        return if x.is_sign_positive() { i64::MAX - 1 } else { i64::MIN + 1 };
    }
    let b = (x.abs().to_bits() >> 24) as i64;
    if x.is_sign_negative() { -b } else { b }
}

#[inline]
fn coarse(x: f64) -> i64 {
    if !x.is_finite() {
        return if x.is_sign_positive() { i64::MAX - 1 } else { i64::MIN + 1 };
    }
    if x.abs() <= 1e-11 {
        return 0;
    }
    coarse_bits(x)
}

// ---------------------------------------------------------------------------
// Fast deterministic xoshiro256** PRNG
// ---------------------------------------------------------------------------

struct Rng([u64; 4]);

impl Rng {
    fn new(seed: u64) -> Self {
        let mut s = seed.wrapping_add(0x9e3779b97f4a7c15);
        let mut splitmix = || {
            s = s.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = s;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        };
        Self([splitmix(), splitmix(), splitmix(), splitmix()])
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        let res = (self.0[1].wrapping_mul(5)).rotate_left(7).wrapping_mul(9);
        let t = self.0[1] << 17;
        self.0[2] ^= self.0[0];
        self.0[3] ^= self.0[1];
        self.0[1] ^= self.0[2];
        self.0[0] ^= self.0[3];
        self.0[2] ^= t;
        self.0[3] = self.0[3].rotate_left(45);
        res
    }

    #[inline]
    fn usize(&mut self, n: usize) -> usize {
        if n <= 1 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }

    #[inline]
    fn f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

// ---------------------------------------------------------------------------
// Binary / Dyck EML Program Representation (1 = '1', 0 = 'E')
// ---------------------------------------------------------------------------

fn rpn_to_bits(rpn: &str) -> Vec<u8> {
    rpn.bytes().map(|b| if b == b'1' { 1 } else { 0 }).collect()
}

fn bits_to_rpn(bits: &[u8]) -> String {
    bits.iter().map(|&b| if b == 1 { '1' } else { 'E' }).collect()
}

fn is_valid_dyck(bits: &[u8]) -> bool {
    if bits.is_empty() || bits.len() % 2 == 0 {
        return false;
    }
    let mut h: i32 = 0;
    for &b in bits {
        h += if b == 1 { 1 } else { -1 };
        if h < 1 {
            return false;
        }
    }
    h == 1
}

/// Evaluate a Dyck bitstring under exact lower-cut float64 EML rules.
/// Returns `Some((value, touched_ln0))` if valid without overflow/underflow/NaN.
fn eval_bits(bits: &[u8], strict: bool) -> Option<(C, bool)> {
    let mut st: [(C, bool); 128] = [(C { re: 0.0, im: 0.0 }, false); 128];
    let mut sp = 0usize;
    for &b in bits {
        if b == 1 {
            if sp >= st.len() {
                return None;
            }
            st[sp] = (C { re: 1.0, im: 0.0 }, false);
            sp += 1;
        } else {
            if sp < 2 {
                return None;
            }
            sp -= 1;
            let (bv, bl) = st[sp];
            let (av, al) = st[sp - 1];
            if exp_underflows(av) {
                return None;
            }
            if av.re.is_finite() && av.re.exp() == f64::INFINITY {
                return None;
            }
            let fl = al || bl || (bv.re == 0.0 && bv.im == 0.0);
            if strict && fl {
                return None;
            }
            let v = eml(av, bv);
            if v.re.is_nan() || v.im.is_nan() {
                return None;
            }
            let fin = v.re.is_finite() && v.im.is_finite();
            if !fin && !fl {
                return None;
            }
            st[sp - 1] = (v, fl);
        }
    }
    if sp != 1 {
        return None;
    }
    Some(st[0])
}

/// Evaluate every subtree in a Dyck bitstring, returning node spans and values.
#[derive(Clone, Copy)]
struct Span {
    start: usize,
    end: usize,
    left: usize,
    right: usize,
}

fn parse_spans(bits: &[u8]) -> Option<Vec<Span>> {
    let n = bits.len();
    let mut spans = Vec::with_capacity(n);
    let mut st: Vec<usize> = Vec::with_capacity(64);
    for (i, &b) in bits.iter().enumerate() {
        if b == 1 {
            spans.push(Span { start: i, end: i + 1, left: usize::MAX, right: usize::MAX });
            st.push(i);
        } else {
            let r = st.pop()?;
            let l = st.pop()?;
            let start = spans[l].start;
            spans.push(Span { start, end: i + 1, left: l, right: r });
            st.push(i);
        }
    }
    if st.len() == 1 {
        Some(spans)
    } else {
        None
    }
}

fn eval_subtree_values(bits: &[u8], strict: bool) -> Option<Vec<(C, bool)>> {
    let n = bits.len();
    let mut vals = vec![(C { re: 0.0, im: 0.0 }, false); n];
    let mut st: Vec<usize> = Vec::with_capacity(64);
    for (i, &b) in bits.iter().enumerate() {
        if b == 1 {
            vals[i] = (C { re: 1.0, im: 0.0 }, false);
            st.push(i);
        } else {
            let r = st.pop()?;
            let l = st.pop()?;
            let (av, al) = vals[l];
            let (bv, bl) = vals[r];
            if exp_underflows(av) || (av.re.is_finite() && av.re.exp() == f64::INFINITY) {
                return None;
            }
            let fl = al || bl || (bv.re == 0.0 && bv.im == 0.0);
            if strict && fl {
                return None;
            }
            let v = eml(av, bv);
            if v.re.is_nan() || v.im.is_nan() {
                return None;
            }
            let fin = v.re.is_finite() && v.im.is_finite();
            if !fin && !fl {
                return None;
            }
            vals[i] = (v, fl);
            st.push(i);
        }
    }
    if st.len() == 1 {
        Some(vals)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Bit-opcode macros (prefix, suffix, uses_ln0)
// ---------------------------------------------------------------------------

struct BitOpcode {
    pre: &'static [u8],
    suf: &'static [u8],
    uses_ln0: bool,
}

const BIT_OPCODES: &[BitOpcode] = &[
    // exp(x): ..10
    BitOpcode { pre: &[], suf: &[1, 0], uses_ln0: false },
    // e - ln(x): 1..0
    BitOpcode { pre: &[1], suf: &[0], uses_ln0: false },
    // exp(x) - 1: ..1100
    BitOpcode { pre: &[], suf: &[1, 1, 0, 0], uses_ln0: false },
    // e - x: 1..100
    BitOpcode { pre: &[1], suf: &[1, 0, 0], uses_ln0: false },
    // e^e / x: 1..010
    BitOpcode { pre: &[1], suf: &[0, 1, 0], uses_ln0: false },
    // ln(x): 11..0100
    BitOpcode { pre: &[1, 1], suf: &[0, 1, 0, 0], uses_ln0: false },
    // e^e / x - 1: 1..01100
    BitOpcode { pre: &[1], suf: &[0, 1, 1, 0, 0], uses_ln0: false },
    // 1 - ln(x): 1110100..0
    BitOpcode { pre: &[1, 1, 1, 0, 1, 0, 0], suf: &[0], uses_ln0: false },
    // x - 1: 11..01001100
    BitOpcode { pre: &[1, 1], suf: &[0, 1, 0, 0, 1, 1, 0, 0], uses_ln0: false },
    // 1 - x: 1110100..100
    BitOpcode { pre: &[1, 1, 1, 0, 1, 0, 0], suf: &[1, 0, 0], uses_ln0: false },
    // e / x: 1110100..010
    BitOpcode { pre: &[1, 1, 1, 0, 1, 0, 0], suf: &[0, 1, 0], uses_ln0: false },
    // -x: 11111010000..100 (uses ln 0)
    BitOpcode { pre: &[1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0], suf: &[1, 0, 0], uses_ln0: true },
    // 1/x: 11111010000..010 (uses ln 0)
    BitOpcode { pre: &[1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0], suf: &[0, 1, 0], uses_ln0: true },
    // -ln(x): 11111010000..0 (uses ln 0)
    BitOpcode { pre: &[1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0], suf: &[0], uses_ln0: true },
    // (2x-1)/(1-x) [0x1a8c]: 11..01101010001100
    BitOpcode {
        pre: &[1, 1],
        suf: &[0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0],
        uses_ln0: false,
    },
    // x/(2x-1) [0x3522]: 11101..011010100100010
    BitOpcode {
        pre: &[1, 1, 1, 0, 1],
        suf: &[0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0],
        uses_ln0: false,
    },
];

// ---------------------------------------------------------------------------
// Embedded best-known.json constants (also dynamically augmented if JSON present)
// ---------------------------------------------------------------------------

const BEST_KNOWN_CONSTANTS: &[(&str, &str)] = &[
    ("1", "1"),
    ("e", "11E"),
    ("0", "111E1EE"),
    ("-inf", "11111E1EEEE"),
    ("-1", "11111E1EEEE11EE"),
    ("-e", "11111E1EEEE11E1EE"),
    ("1/e", "11111E1EEEE11EE1E"),
    ("1/e-strict", "11111EEE1EE11E1EE1E"),
    ("2", "111111EEE1EE11EE1EE"),
    ("e^2", "111111EEE1EE11EE1EE1E"),
    ("ipi", "111111E1EEEE11E1E1EEE"),
    ("-e-strict", "1111E11E1EEE1EE11E1E1EE"),
    ("ipi-strict", "111111E1E1EEE1EE11E1EEE"),
    ("-2", "111111E1EEEE11E1E1EEE11EE"),
    ("ln2", "11111111EEE1EE11EE1EEE1EE"),
    ("-ln2", "111E111111E1EEEE11EEE1E1EEE"),
    ("-1/2", "1111111E1EEEE11EEE11E1E1EEE1E"),
    ("1/2", "111E11111E1EEEE11E1E1EE1EEE1E"),
    ("3", "11111111EEE1EE11EEE1EE11EE1EE"),
    ("-1/2-strict", "1111111EEE1EE11E1EEE11E1E1EEE1E"),
    ("1/2-strict", "111E111111EEE1EE11E1EEE1E1EEE1E"),
    ("-3/2", "1111111E1EEEE11EEE11E1E1EEE11EE"),
    ("-2ipi", "11111E1E1EEEE11111E1E1EEEE1E1EE"),
    ("2ipi", "111111E1E1EEEE1EE1111E1E1EEE1EE"),
    ("-3/2-strict", "1111111EEE1EE11E1EEE11E1E1EEE11EE"),
    ("-3", "11111111EEE1EE11EE1EEE11E1E1EEE11EE"),
    ("1/3", "111E111111E1EEEE11EEE11E1E1EE1EEE1E"),
    ("-2/3", "111E111111E1EEEE11EEE11E1E1EE1EEE11EE"),
    ("1/3-strict", "111E111111EEE1EE11E1EEE11E1E1EE1EEE1E"),
    ("2/3", "111E1111111EEE1EE11EE1EEE11E1E1EE1EEE1E"),
    ("3/2", "111E1EE1111111E1EEEE11EEE11E1E1EEE1E1EE"),
    ("4", "1111111111EEE1EE11EEE1EE11EEE1EE11EE1EE"),
    ("-1/3", "111E1111111EEE1EE11EE1EEE11E1E1EE1EEE11EE"),
    ("-5/2", "111111111E1EEEE11EEE11E1E1EEE11EEE1EE11EE"),
    ("5/2", "111E1EE1111111E1EEEE11EEE11E1E1EEE11EE1EE"),
    ("-ipi", "11111E1E1EEEE11111E1EEEE11111E1E1EEEE1E1E1EEE"),
    ("-ipi-strict", "11111E1E1EEEE11111111E1E1EEEE1E1E1EEE1EE11E1EEE"),
    ("i", "111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE1E1E"),
    ("sqrt2", "111111111EEE1EE11EE1EEEE1EE111111111EEE1EE11EE1EEE1EEE1EE1E1E"),
    ("pi", "1111111111E1EEEE11E1E1EEEE1EEE1EE111111111EEE1EE11EE1EEEE1EE1111111E1EEEE11E1E1EEEE1EE1E1EE1E"),
];

// ---------------------------------------------------------------------------
// Targets: open best-known records + famous new mathematical constants
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct Target {
    id: &'static str,
    re: f64,
    im: f64,
    /// Current record K (None for new constants); search caps at record_k - 2 when Some.
    record_k: Option<usize>,
    /// Effective max K for this target in this run.
    max_k: usize,
    is_record: bool,
}

fn default_targets(cli_max_k: usize, strict: bool) -> Vec<Target> {
    let phi = 0.5 * (1.0 + 5.0_f64.sqrt());
    let e_pi = PI.exp();
    let i_to_i = (-PI / 2.0).exp();
    let ln_pi = PI.ln();
    let zeta2 = PI * PI / 6.0;
    let sqrt3 = 3.0_f64.sqrt();
    let ln3 = 3.0_f64.ln();
    let sin1 = 1.0_f64.sin();
    let cos1 = 1.0_f64.cos();
    let gamma = 0.5772156649015328606065120900824_f64;

    let rec_one_third = if strict { 37 } else { 35 };
    let rec_neg_ipi = if strict { 47 } else { 45 };

    let raw: &[(&'static str, f64, f64, Option<usize>, bool)] = &[
        // Open best-known.json records to try to beat
        ("-3", -3.0, 0.0, Some(35), true),
        ("1/3", 1.0 / 3.0, 0.0, Some(rec_one_third), true),
        ("4", 4.0, 0.0, Some(39), true),
        ("2/3", 2.0 / 3.0, 0.0, Some(39), true),
        ("-1/3", -1.0 / 3.0, 0.0, Some(41), true),
        ("-ipi", 0.0, -PI, Some(rec_neg_ipi), true),
        ("i", 0.0, 1.0, Some(57), true),
        ("sqrt2", 2.0_f64.sqrt(), 0.0, Some(61), true),
        ("pi", PI, 0.0, Some(93), true),
        // Famous new mathematical constants
        ("phi", phi, 0.0, None, false),
        ("e^pi", e_pi, 0.0, None, false),
        ("i^i", i_to_i, 0.0, None, false),
        ("ln(pi)", ln_pi, 0.0, None, false),
        ("zeta2", zeta2, 0.0, None, false),
        ("sqrt3", sqrt3, 0.0, None, false),
        ("ln3", ln3, 0.0, None, false),
        ("sin1", sin1, 0.0, None, false),
        ("cos1", cos1, 0.0, None, false),
        ("gamma", gamma, 0.0, None, false),
    ];

    raw.iter()
        .map(|&(id, re, im, record_k, is_record)| {
            let max_k = match record_k {
                Some(rk) => rk.saturating_sub(2).min(cli_max_k.max(rk.saturating_sub(2))),
                None => cli_max_k,
            };
            // Ensure odd K >= 3
            let max_k = if max_k % 2 == 0 { max_k.saturating_sub(1) } else { max_k }.max(3);
            Target { id, re, im, record_k, max_k, is_record }
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Exact Seed Pool & 1-Gate Closure Index
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct SeedEntry {
    bits: Vec<u8>,
    val: C,
    ln0: bool,
}

struct SeedPool {
    /// Seeds for mutation (all unique K <= pool_k + best-known.json constants)
    mutation_seeds: Vec<SeedEntry>,
    /// Index of mutation seeds grouped by length <= k for fast shrinking
    short_indices: Vec<usize>,
    /// Larger exact closure pool (all unique K <= closure_k + best-known.json)
    closure_seeds: Vec<SeedEntry>,
    /// Coarse bucket map: (coarse(val.re), coarse(val.im)) -> indices into closure_seeds
    val_buckets: HashMap<(i64, i64), Vec<u32>>,
    /// Coarse bucket map: (coarse(exp(val).re), coarse(exp(val).im)) -> indices into closure_seeds
    exp_buckets: HashMap<(i64, i64), Vec<u32>>,
}

impl SeedPool {
    fn build(pool_k: usize, closure_k: usize, strict: bool) -> Self {
        let max_k = pool_k.max(closure_k);
        let max_leaves = (max_k + 1) / 2;

        // Bottom-up deduplicated enumeration of exact trees up to max_leaves
        let mut nodes_val: Vec<C> = vec![C { re: 1.0, im: 0.0 }];
        let mut nodes_ln0: Vec<bool> = vec![false];
        let mut nodes_l: Vec<u32> = vec![u32::MAX];
        let mut nodes_r: Vec<u32> = vec![u32::MAX];
        let mut level: Vec<usize> = vec![0, 0, 1];
        let mut seen: HashMap<u128, u8> = HashMap::new();
        seen.insert(val_key(C { re: 1.0, im: 0.0 }), 1);

        for n in 2..=max_leaves {
            let mut next_nodes: Vec<(C, u32, u32, bool)> = Vec::new();
            for i in 1..n {
                let j = n - i;
                for a in level[i]..level[i + 1] {
                    let av = nodes_val[a];
                    if exp_underflows(av) || (av.re.is_finite() && av.re.exp() == f64::INFINITY) {
                        continue;
                    }
                    for b in level[j]..level[j + 1] {
                        let bv = nodes_val[b];
                        let fl = nodes_ln0[a] || nodes_ln0[b] || (bv.re == 0.0 && bv.im == 0.0);
                        if strict && fl {
                            continue;
                        }
                        let v = eml(av, bv);
                        if v.re.is_nan() || v.im.is_nan() {
                            continue;
                        }
                        let fin = v.re.is_finite() && v.im.is_finite();
                        if !fin && !fl {
                            continue;
                        }
                        let kk = val_key(v);
                        let c = seen.entry(kk).or_insert(0);
                        if *c < 2 {
                            *c += 1;
                            next_nodes.push((v, a as u32, b as u32, fl));
                        }
                    }
                }
            }
            for (v, l, r, fl) in next_nodes {
                nodes_val.push(v);
                nodes_ln0.push(fl);
                nodes_l.push(l);
                nodes_r.push(r);
            }
            level.push(nodes_val.len());
        }

        let reconstruct = |id: usize| -> Vec<u8> {
            let mut out = Vec::new();
            let mut st = vec![(id, false)];
            while let Some((u, done)) = st.pop() {
                if nodes_l[u] == u32::MAX {
                    out.push(1);
                } else if !done {
                    st.push((u, true));
                    st.push((nodes_r[u] as usize, false));
                    st.push((nodes_l[u] as usize, false));
                } else {
                    out.push(0);
                }
            }
            out
        };

        let mut mutation_seeds: Vec<SeedEntry> = Vec::new();
        let mut closure_seeds: Vec<SeedEntry> = Vec::new();
        let mut seen_bits: HashSet<Vec<u8>> = HashSet::new();

        let pool_leaves = (pool_k + 1) / 2;
        for leaves in 1..=max_leaves {
            for id in level[leaves]..level[leaves + 1] {
                let bits = reconstruct(id);
                let entry = SeedEntry { bits: bits.clone(), val: nodes_val[id], ln0: nodes_ln0[id] };
                if leaves <= pool_leaves {
                    mutation_seeds.push(entry.clone());
                }
                if seen_bits.insert(bits) {
                    closure_seeds.push(entry);
                }
            }
        }

        // Add all best-known.json constants (respecting strict mode)
        for &(_id, rpn) in BEST_KNOWN_CONSTANTS {
            let bits = rpn_to_bits(rpn);
            if let Some((val, ln0)) = eval_bits(&bits, strict) {
                if strict && ln0 {
                    continue;
                }
                let entry = SeedEntry { bits: bits.clone(), val, ln0 };
                mutation_seeds.push(entry.clone());
                if seen_bits.insert(bits) {
                    closure_seeds.push(entry);
                }
            }
        }

        // Also add exact 1-step bit-opcode variants of best-known constants (e.g. ln(3), exp(ln2), etc.) to mutation seeds?
        // Keep mutation seeds clean (K <= pool_k + best-known.json) and let evolution discover bit-opcode wraps!

        let mut short_indices: Vec<usize> = (0..mutation_seeds.len()).collect();
        short_indices.sort_by_key(|&i| mutation_seeds[i].bits.len());

        // Build coarse value & exp(value) hash buckets for O(1) 1-gate closure
        let mut val_buckets: HashMap<(i64, i64), Vec<u32>> = HashMap::with_capacity(closure_seeds.len());
        let mut exp_buckets: HashMap<(i64, i64), Vec<u32>> = HashMap::with_capacity(closure_seeds.len());

        for (i, s) in closure_seeds.iter().enumerate() {
            let idx = i as u32;
            if s.val.re.is_finite() && s.val.im.is_finite() {
                val_buckets.entry((coarse(s.val.re), coarse(s.val.im))).or_default().push(idx);
            }
            if s.val.im.is_finite() && !s.val.re.is_nan() && !exp_underflows(s.val) {
                if !(s.val.re.is_finite() && s.val.re.exp() == f64::INFINITY) {
                    let ev = cexp(s.val);
                    if ev.re.is_finite() && ev.im.is_finite() {
                        exp_buckets.entry((coarse(ev.re), coarse(ev.im))).or_default().push(idx);
                    }
                }
            }
        }

        // Cap huge bucket (0, 0) to keep closure lookups strictly O(1)
        if let Some(v) = val_buckets.get_mut(&(0, 0)) {
            v.sort_by_key(|&i| closure_seeds[i as usize].bits.len());
            v.truncate(64);
        }
        if let Some(v) = exp_buckets.get_mut(&(0, 0)) {
            v.sort_by_key(|&i| closure_seeds[i as usize].bits.len());
            v.truncate(64);
        }

        Self { mutation_seeds, short_indices, closure_seeds, val_buckets, exp_buckets }
    }

    /// Look up a strictly shorter tree in `closure_seeds` with value within `rel_tol` of `v`.
    fn find_shorter_approx(&self, v: C, max_len: usize, rel_tol: f64, strict: bool) -> Option<&SeedEntry> {
        if !v.re.is_finite() || !v.im.is_finite() {
            return None;
        }
        let kr = coarse(v.re);
        let ki = coarse(v.im);
        let scale = v.re.abs().max(v.im.abs()).max(1.0);
        let tol = rel_tol * scale;
        let mut best: Option<&SeedEntry> = None;
        for dr in -1..=1 {
            for di in -1..=1 {
                if let Some(bucket) = self.val_buckets.get(&(kr + dr, ki + di)) {
                    for &idx in bucket {
                        let s = &self.closure_seeds[idx as usize];
                        if s.bits.len() >= max_len || (strict && s.ln0) {
                            continue;
                        }
                        if (s.val.re - v.re).abs() <= tol && (s.val.im - v.im).abs() <= tol {
                            if best.map(|b| s.bits.len() < b.bits.len()).unwrap_or(true) {
                                best = Some(s);
                            }
                        }
                    }
                }
            }
        }
        best
    }
}

// ---------------------------------------------------------------------------
// Genetic / Simulated-Annealing Moves (All Dyck-validity preserving)
// ---------------------------------------------------------------------------

/// Move 1: Random Tamari left or right rotation at an internal node (preserves K!).
fn move_tamari(bits: &[u8], rng: &mut Rng) -> Option<Vec<u8>> {
    let spans = parse_spans(bits)?;
    // Collect (node_idx, is_right_rot)
    let mut cands: Vec<(usize, bool)> = Vec::new();
    for (i, sp) in spans.iter().enumerate() {
        if sp.left == usize::MAX {
            continue;
        }
        if spans[sp.left].left != usize::MAX {
            cands.push((i, true)); // right rotation: E(E(A,B),C) -> E(A,E(B,C))
        }
        if spans[sp.right].left != usize::MAX {
            cands.push((i, false)); // left rotation: E(A,E(B,C)) -> E(E(A,B),C)
        }
    }
    if cands.is_empty() {
        return None;
    }
    let (u_idx, is_right) = cands[rng.usize(cands.len())];
    let u = spans[u_idx];
    let mut out = Vec::with_capacity(bits.len());
    out.extend_from_slice(&bits[..u.start]);
    if is_right {
        let l = spans[u.left];
        let a = spans[l.left];
        let b = spans[l.right];
        let c = spans[u.right];
        out.extend_from_slice(&bits[a.start..a.end]);
        out.extend_from_slice(&bits[b.start..b.end]);
        out.extend_from_slice(&bits[c.start..c.end]);
        out.push(0);
        out.push(0);
    } else {
        let a = spans[u.left];
        let r = spans[u.right];
        let b = spans[r.left];
        let c = spans[r.right];
        out.extend_from_slice(&bits[a.start..a.end]);
        out.extend_from_slice(&bits[b.start..b.end]);
        out.push(0);
        out.extend_from_slice(&bits[c.start..c.end]);
        out.push(0);
    }
    out.extend_from_slice(&bits[u.end..]);
    Some(out)
}

/// Move 2: Subtree crossover between two parents keeping K <= max_k.
fn move_crossover(p1: &[u8], p2: &[u8], max_k: usize, rng: &mut Rng) -> Option<Vec<u8>> {
    let sp1 = parse_spans(p1)?;
    let sp2 = parse_spans(p2)?;
    for _ in 0..8 {
        let u = sp1[rng.usize(sp1.len())];
        let v = sp2[rng.usize(sp2.len())];
        let old_len = u.end - u.start;
        let ins_len = v.end - v.start;
        let new_len = p1.len() - old_len + ins_len;
        if new_len <= max_k && new_len >= 1 && (old_len != p1.len() || ins_len != p2.len()) {
            let mut out = Vec::with_capacity(new_len);
            out.extend_from_slice(&p1[..u.start]);
            out.extend_from_slice(&p2[v.start..v.end]);
            out.extend_from_slice(&p1[u.end..]);
            return Some(out);
        }
    }
    None
}

/// Move 3: Bit-opcode macro mutation (wrap/unwrap with unary bit-opcodes or eml(seed, x) / eml(x, seed)).
fn move_bit_opcode(bits: &[u8], pool: &SeedPool, max_k: usize, strict: bool, rng: &mut Rng) -> Option<Vec<u8>> {
    let spans = parse_spans(bits)?;
    // Apply at root 45% of the time, or at a random subtree 55% of the time
    let u = if rng.f64() < 0.45 {
        spans[bits.len() - 1]
    } else {
        spans[rng.usize(spans.len())]
    };
    let sub = &bits[u.start..u.end];
    let mode = rng.usize(10);

    if mode < 4 {
        // Wrap with unary bit-opcode
        for _ in 0..6 {
            let op = &BIT_OPCODES[rng.usize(BIT_OPCODES.len())];
            if strict && op.uses_ln0 {
                continue;
            }
            let delta = op.pre.len() + op.suf.len();
            if bits.len() + delta <= max_k {
                let mut out = Vec::with_capacity(bits.len() + delta);
                out.extend_from_slice(&bits[..u.start]);
                out.extend_from_slice(op.pre);
                out.extend_from_slice(sub);
                out.extend_from_slice(op.suf);
                out.extend_from_slice(&bits[u.end..]);
                return Some(out);
            }
        }
    } else if mode < 8 {
        // Wrap with eml(seed, sub) or eml(sub, seed)
        let rem = max_k.saturating_sub(bits.len() + 1);
        if rem >= 1 {
            for _ in 0..8 {
                let seed = &pool.mutation_seeds[rng.usize(pool.mutation_seeds.len())];
                if seed.bits.len() > rem || (strict && seed.ln0) {
                    continue;
                }
                let mut out = Vec::with_capacity(bits.len() + seed.bits.len() + 1);
                out.extend_from_slice(&bits[..u.start]);
                if rng.next_u64() & 1 == 0 {
                    out.extend_from_slice(&seed.bits);
                    out.extend_from_slice(sub);
                } else {
                    out.extend_from_slice(sub);
                    out.extend_from_slice(&seed.bits);
                }
                out.push(0);
                out.extend_from_slice(&bits[u.end..]);
                return Some(out);
            }
        }
    } else {
        // Unwrap a matching unary bit-opcode (or peel one eml gate)
        for op in BIT_OPCODES {
            let d = op.pre.len() + op.suf.len();
            if sub.len() > d && sub.starts_with(op.pre) && sub.ends_with(op.suf) {
                let inner = &sub[op.pre.len()..sub.len() - op.suf.len()];
                if is_valid_dyck(inner) {
                    let mut out = Vec::with_capacity(bits.len() - d);
                    out.extend_from_slice(&bits[..u.start]);
                    out.extend_from_slice(inner);
                    out.extend_from_slice(&bits[u.end..]);
                    return Some(out);
                }
            }
        }
        // Fallback: peel eml(L, R) -> L or R
        if u.left != usize::MAX {
            let child = if rng.next_u64() & 1 == 0 { spans[u.left] } else { spans[u.right] };
            let mut out = Vec::with_capacity(bits.len() - (u.end - u.start) + (child.end - child.start));
            out.extend_from_slice(&bits[..u.start]);
            out.extend_from_slice(&bits[child.start..child.end]);
            out.extend_from_slice(&bits[u.end..]);
            return Some(out);
        }
    }
    None
}

/// Move 4: Subtree simplification / shrinking (stochastic + value-guided exact compression).
fn move_shrink(bits: &[u8], pool: &SeedPool, strict: bool, rng: &mut Rng) -> Option<Vec<u8>> {
    if bits.len() <= 3 {
        return None;
    }
    let spans = parse_spans(bits)?;
    // Collect non-leaf subtrees
    let internal: Vec<usize> = spans
        .iter()
        .enumerate()
        .filter_map(|(i, s)| if s.left != usize::MAX { Some(i) } else { None })
        .collect();
    if internal.is_empty() {
        return None;
    }

    // 45% of the time: value-guided compression (replace any subtree with a strictly shorter equivalent!)
    if rng.f64() < 0.45 {
        if let Some(vals) = eval_subtree_values(bits, strict) {
            // Try up to 4 random internal subtrees for value-guided compression
            for _ in 0..4 {
                let idx = internal[rng.usize(internal.len())];
                let u = spans[idx];
                let sub_len = u.end - u.start;
                if sub_len <= 3 {
                    continue;
                }
                if let Some(rep) = pool.find_shorter_approx(vals[idx].0, sub_len, 1e-11, strict) {
                    let mut out = Vec::with_capacity(bits.len() - sub_len + rep.bits.len());
                    out.extend_from_slice(&bits[..u.start]);
                    out.extend_from_slice(&rep.bits);
                    out.extend_from_slice(&bits[u.end..]);
                    return Some(out);
                }
            }
        }
    }

    // Otherwise stochastic shrink: replace a random internal subtree with a strictly shorter seed or child
    let idx = internal[rng.usize(internal.len())];
    let u = spans[idx];
    let sub_len = u.end - u.start;
    if rng.f64() < 0.35 {
        // Promote left or right child
        let child = if rng.next_u64() & 1 == 0 { spans[u.left] } else { spans[u.right] };
        let mut out = Vec::with_capacity(bits.len() - sub_len + (child.end - child.start));
        out.extend_from_slice(&bits[..u.start]);
        out.extend_from_slice(&bits[child.start..child.end]);
        out.extend_from_slice(&bits[u.end..]);
        return Some(out);
    }

    // Replace with a shorter seed from pool (binary search cutoff on sorted short_indices)
    let cut = pool.short_indices.partition_point(|&i| pool.mutation_seeds[i].bits.len() < sub_len);
    if cut == 0 {
        return None;
    }
    for _ in 0..6 {
        let seed = &pool.mutation_seeds[pool.short_indices[rng.usize(cut)]];
        if strict && seed.ln0 {
            continue;
        }
        let mut out = Vec::with_capacity(bits.len() - sub_len + seed.bits.len());
        out.extend_from_slice(&bits[..u.start]);
        out.extend_from_slice(&seed.bits);
        out.extend_from_slice(&bits[u.end..]);
        return Some(out);
    }
    None
}

// ---------------------------------------------------------------------------
// Shared Hall of Fame & Target Scoring
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct HitRecord {
    k: usize,
    ln0: bool,
    err: f64,
    word: String,
}

struct TargetArchive {
    best_overall: Option<HitRecord>,
    /// Shortest hit within tol
    best_hit: Option<HitRecord>,
    /// Emitted (k, word) dedup set so we don't spam identical hits
    emitted: HashSet<String>,
    /// All distinct short hits within tol (up to 64 per target)
    hits: Vec<HitRecord>,
}

impl TargetArchive {
    fn new() -> Self {
        Self { best_overall: None, best_hit: None, emitted: HashSet::new(), hits: Vec::new() }
    }
}

#[inline]
fn rel_err(v: C, t: &Target) -> f64 {
    let scale = t.re.abs().max(t.im.abs()).max(1.0);
    (v.re - t.re).hypot(v.im - t.im) / scale
}

#[inline]
fn fitness(err: f64, k: usize, tol: f64) -> f64 {
    if err <= tol {
        // Hit zone: strongly pressure K downward!
        -25.0 + 0.5 * (k as f64) + 0.05 * (err + 1e-17).log10()
    } else {
        (err + 1e-16).log10() + 0.015 * (k as f64)
    }
}

/// Record a candidate (bits, val, ln0) against target `ti`.
fn record_candidate(
    ti: usize,
    t: &Target,
    bits: &[u8],
    val: C,
    ln0: bool,
    tol: f64,
    archives: &[Mutex<TargetArchive>],
    out_lock: &Mutex<()>,
) -> f64 {
    let err = rel_err(val, t);
    if !err.is_finite() {
        return f64::INFINITY;
    }
    let k = bits.len();
    if k > t.max_k {
        return err;
    }
    let mut arch = archives[ti].lock().unwrap();
    let better_overall = match &arch.best_overall {
        None => true,
        Some(prev) => {
            if err <= tol && prev.err <= tol {
                k < prev.k || (k == prev.k && err < prev.err)
            } else {
                err < prev.err
            }
        }
    };
    if better_overall {
        arch.best_overall = Some(HitRecord { k, ln0, err, word: bits_to_rpn(bits) });
    }
    if err <= tol {
        let better_hit = match &arch.best_hit {
            None => true,
            Some(prev) => k < prev.k || (k == prev.k && err < prev.err),
        };
        let w = bits_to_rpn(bits);
        if better_hit {
            arch.best_hit = Some(HitRecord { k, ln0, err, word: w.clone() });
        }
        // Always emit if this improves best_hit (strictly shorter K or better error at best K),
        // or if we still have room in the per-target hit cap.
        let allow_emit = (better_hit || arch.hits.len() < 64) && arch.emitted.insert(w.clone());
        if allow_emit {
            let rec = HitRecord { k, ln0, err, word: w.clone() };
            arch.hits.push(rec);
            drop(arch);
            let _g = out_lock.lock().unwrap();
            println!(
                "HIT\t{}\t{}\t{}\t{:.3e}\t{}",
                t.id,
                k,
                if ln0 { 1 } else { 0 },
                err,
                w
            );
            let _ = std::io::stdout().flush();
        }
    }
    err
}

/// Opportunistically check `bits` (value `v`) + its 1-gate closure `{eml(X, S), eml(S, X)}`
/// and fast bit-opcode outputs against ALL targets!
fn probe_all_targets_and_closure(
    bits: &[u8],
    v: C,
    ln0: bool,
    targets: &[Target],
    pool: &SeedPool,
    strict: bool,
    tol: f64,
    archives: &[Mutex<TargetArchive>],
    out_lock: &Mutex<()>,
) {
    let kx = bits.len();
    let x_fin = v.re.is_finite() && v.im.is_finite();
    let can_exp = v.im.is_finite()
        && !v.re.is_nan()
        && !exp_underflows(v)
        && !(v.re.is_finite() && v.re.exp() == f64::INFINITY);
    let exp_x = if can_exp { Some(cexp(v)) } else { None };
    let log_x = if x_fin && !(v.re == 0.0 && v.im == 0.0) {
        let l = clog(v);
        if l.re.is_finite() && l.im.is_finite() { Some(l) } else { None }
    } else {
        None
    };

    for (ti, t) in targets.iter().enumerate() {
        // 0. Direct hit check
        if x_fin && kx <= t.max_k {
            let err = rel_err(v, t);
            if err <= 1e-4 {
                record_candidate(ti, t, bits, v, ln0, tol, archives, out_lock);
            }
        }

        // 1. Right closure: eml(X, S) = t  <=>  ln(S) = exp(X) - t  <=>  S = exp(exp(X) - t)
        if let Some(ex) = exp_x {
            if kx + 2 <= t.max_k && ex.re.is_finite() && ex.im.is_finite() {
                let w = C { re: ex.re - t.re, im: ex.im - t.im };
                if w.re.is_finite() && w.re > -700.0 && w.re < 709.0 && w.im >= -PI - 1e-9 && w.im < PI + 1e-9 {
                    let sq = cexp(w);
                    if sq.re.is_finite() && sq.im.is_finite() {
                        let kr = coarse(sq.re);
                        let ki = coarse(sq.im);
                        for dr in -1..=1 {
                            for di in -1..=1 {
                                if let Some(bucket) = pool.val_buckets.get(&(kr + dr, ki + di)) {
                                    for &idx in bucket {
                                        let s = &pool.closure_seeds[idx as usize];
                                        let total_k = kx + s.bits.len() + 1;
                                        if total_k > t.max_k {
                                            continue;
                                        }
                                        let fl = ln0 || s.ln0 || (s.val.re == 0.0 && s.val.im == 0.0);
                                        if strict && fl {
                                            continue;
                                        }
                                        let out_v = eml(v, s.val);
                                        if out_v.re.is_finite() && out_v.im.is_finite() && rel_err(out_v, t) <= tol {
                                            let mut cand = Vec::with_capacity(total_k);
                                            cand.extend_from_slice(bits);
                                            cand.extend_from_slice(&s.bits);
                                            cand.push(0);
                                            if let Some((verified_v, verified_ln0)) = eval_bits(&cand, strict) {
                                                record_candidate(ti, t, &cand, verified_v, verified_ln0, tol, archives, out_lock);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // 2. Left closure: eml(S, X) = t  <=>  exp(S) = t + ln(X)
        if let Some(lx) = log_x {
            if kx + 2 <= t.max_k {
                let eq = C { re: t.re + lx.re, im: t.im + lx.im };
                if eq.re.is_finite() && eq.im.is_finite() {
                    let kr = coarse(eq.re);
                    let ki = coarse(eq.im);
                    for dr in -1..=1 {
                        for di in -1..=1 {
                            if let Some(bucket) = pool.exp_buckets.get(&(kr + dr, ki + di)) {
                                for &idx in bucket {
                                    let s = &pool.closure_seeds[idx as usize];
                                    let total_k = s.bits.len() + kx + 1;
                                    if total_k > t.max_k {
                                        continue;
                                    }
                                    let fl = s.ln0 || ln0 || (v.re == 0.0 && v.im == 0.0);
                                    if strict && fl {
                                        continue;
                                    }
                                    let out_v = eml(s.val, v);
                                    if out_v.re.is_finite() && out_v.im.is_finite() && rel_err(out_v, t) <= tol {
                                        let mut cand = Vec::with_capacity(total_k);
                                        cand.extend_from_slice(&s.bits);
                                        cand.extend_from_slice(bits);
                                        cand.push(0);
                                        if let Some((verified_v, verified_ln0)) = eval_bits(&cand, strict) {
                                            record_candidate(ti, t, &cand, verified_v, verified_ln0, tol, archives, out_lock);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Island Evolutionary + Simulated Annealing Worker
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct Indiv {
    bits: Vec<u8>,
    err: f64,
    fit: f64,
}

fn init_population(
    t: &Target,
    pool: &SeedPool,
    strict: bool,
    tol: f64,
    pop_size: usize,
    rng: &mut Rng,
) -> Vec<Indiv> {
    let mut pop: Vec<Indiv> = Vec::with_capacity(pop_size);
    // Start with the closest seeds from mutation_seeds plus random combinations
    let mut ranked: Vec<(f64, usize)> = pool
        .mutation_seeds
        .iter()
        .enumerate()
        .filter_map(|(i, s)| {
            if s.bits.len() > t.max_k || (strict && s.ln0) {
                return None;
            }
            if !s.val.re.is_finite() || !s.val.im.is_finite() {
                return None;
            }
            let e = rel_err(s.val, t);
            if e.is_finite() { Some((e, i)) } else { None }
        })
        .collect();
    ranked.sort_by(|a, b| a.0.total_cmp(&b.0));

    let elite_take = (pop_size / 3).min(ranked.len());
    for &(_e, idx) in &ranked[..elite_take] {
        let s = &pool.mutation_seeds[idx];
        let err = rel_err(s.val, t);
        pop.push(Indiv {
            bits: s.bits.clone(),
            err,
            fit: fitness(err, s.bits.len(), tol),
        });
    }

    // Fill the rest with random valid seeds or 1-gate eml(s1, s2) combinations
    let mut tries = 0;
    while pop.len() < pop_size && tries < pop_size * 20 {
        tries += 1;
        let cand_bits = if rng.f64() < 0.4 {
            let s = &pool.mutation_seeds[rng.usize(pool.mutation_seeds.len())];
            if s.bits.len() > t.max_k || (strict && s.ln0) {
                continue;
            }
            s.bits.clone()
        } else {
            let s1 = &pool.mutation_seeds[rng.usize(pool.mutation_seeds.len())];
            let s2 = &pool.mutation_seeds[rng.usize(pool.mutation_seeds.len())];
            if s1.bits.len() + s2.bits.len() + 1 > t.max_k {
                continue;
            }
            let mut b = Vec::with_capacity(s1.bits.len() + s2.bits.len() + 1);
            b.extend_from_slice(&s1.bits);
            b.extend_from_slice(&s2.bits);
            b.push(0);
            b
        };
        if let Some((val, _ln0)) = eval_bits(&cand_bits, strict) {
            if val.re.is_finite() && val.im.is_finite() {
                let err = rel_err(val, t);
                if err.is_finite() {
                    let fit = fitness(err, cand_bits.len(), tol);
                    pop.push(Indiv { bits: cand_bits, err, fit });
                }
            }
        }
    }

    if pop.is_empty() {
        let bits = vec![1u8];
        let val = C { re: 1.0, im: 0.0 };
        let err = rel_err(val, t);
        pop.push(Indiv { bits, err, fit: fitness(err, 1, tol) });
    }
    pop.sort_by(|a, b| a.fit.total_cmp(&b.fit));
    pop
}

// ---------------------------------------------------------------------------
// CLI parsing & Main
// ---------------------------------------------------------------------------

struct Config {
    seconds: f64,
    seed: u64,
    max_k: usize,
    strict: bool,
    pool_k: usize,
    closure_k: usize,
    threads: usize,
    tol: f64,
    target_filter: Option<Vec<String>>,
}

fn parse_args() -> Config {
    let args: Vec<String> = std::env::args().collect();
    let mut cfg = Config {
        seconds: 35.0,
        seed: 42,
        max_k: 65,
        strict: false,
        pool_k: 15,
        closure_k: 19,
        threads: std::thread::available_parallelism().map(|n| n.get()).unwrap_or(8),
        tol: 1e-11,
        target_filter: None,
    };
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--seconds" | "-t" => {
                i += 1;
                cfg.seconds = args[i].parse().expect("invalid --seconds");
            }
            "--seed" | "-s" => {
                i += 1;
                cfg.seed = args[i].parse().expect("invalid --seed");
            }
            "--max-k" | "-k" => {
                i += 1;
                cfg.max_k = args[i].parse().expect("invalid --max-k");
            }
            "--strict" => {
                cfg.strict = true;
            }
            "--pool-k" => {
                i += 1;
                cfg.pool_k = args[i].parse().expect("invalid --pool-k");
            }
            "--closure-k" => {
                i += 1;
                cfg.closure_k = args[i].parse().expect("invalid --closure-k");
            }
            "--threads" | "-j" => {
                i += 1;
                cfg.threads = args[i].parse().expect("invalid --threads");
            }
            "--tol" => {
                i += 1;
                cfg.tol = args[i].parse().expect("invalid --tol");
            }
            "--targets" => {
                i += 1;
                cfg.target_filter = Some(args[i].split(',').map(|s| s.trim().to_string()).collect());
            }
            "--help" | "-h" => {
                eprintln!(
                    "Usage: evolve [--seconds 35] [--seed 42] [--max-k 65] [--strict] [--pool-k 15] [--closure-k 19] [--threads N] [--tol 1e-11] [--targets id1,id2]"
                );
                std::process::exit(0);
            }
            other => {
                eprintln!("Unknown argument: {other}");
                std::process::exit(2);
            }
        }
        i += 1;
    }
    cfg
}

fn main() {
    let cfg = parse_args();
    let started = Instant::now();

    let mut targets = default_targets(cfg.max_k, cfg.strict);
    if let Some(ref flt) = cfg.target_filter {
        targets.retain(|t| flt.iter().any(|f| f == t.id));
    }
    if targets.is_empty() {
        eprintln!("No targets selected.");
        std::process::exit(1);
    }

    let pool = Arc::new(SeedPool::build(cfg.pool_k, cfg.closure_k, cfg.strict));
    println!(
        "EVOLVE start strict={} seconds={:.1} seed={} max_k={} pool_k={} (seeds={}) closure_k={} (closure={}) threads={} targets={} build_t={:.2}s",
        cfg.strict,
        cfg.seconds,
        cfg.seed,
        cfg.max_k,
        cfg.pool_k,
        pool.mutation_seeds.len(),
        cfg.closure_k,
        pool.closure_seeds.len(),
        cfg.threads,
        targets.len(),
        started.elapsed().as_secs_f64()
    );
    std::io::stdout().flush().unwrap();

    let archives: Arc<Vec<Mutex<TargetArchive>>> =
        Arc::new((0..targets.len()).map(|_| Mutex::new(TargetArchive::new())).collect());
    let out_lock = Arc::new(Mutex::new(()));
    let stop = Arc::new(AtomicBool::new(false));
    let total_evals = Arc::new(AtomicU64::new(0));
    let move_counts: Arc<[AtomicU64; 4]> =
        Arc::new([AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)]);

    // Shared stepping-stone elite buffer (programs discovered on any target available for cross-target crossover!)
    let stepping_stones: Arc<Mutex<Vec<Vec<u8>>>> = Arc::new(Mutex::new(
        pool.mutation_seeds
            .iter()
            .filter(|s| s.bits.len() <= cfg.max_k)
            .map(|s| s.bits.clone())
            .collect(),
    ));

    // Initial sweep of seed pool + closure against all targets (catches instant bit-opcode / 1-gate hits!)
    for s in &pool.mutation_seeds {
        probe_all_targets_and_closure(
            &s.bits,
            s.val,
            s.ln0,
            &targets,
            &pool,
            cfg.strict,
            cfg.tol,
            &archives,
            &out_lock,
        );
    }

    let deadline = started + Duration::from_secs_f64(cfg.seconds);
    let nthreads = cfg.threads.max(1);
    let pop_size = 32usize;

    std::thread::scope(|sc| {
        for tid in 0..nthreads {
            let targets = &targets;
            let pool = Arc::clone(&pool);
            let archives = Arc::clone(&archives);
            let out_lock = Arc::clone(&out_lock);
            let stop = Arc::clone(&stop);
            let total_evals = Arc::clone(&total_evals);
            let move_counts = Arc::clone(&move_counts);
            let stepping_stones = Arc::clone(&stepping_stones);

            sc.spawn(move || {
                let mut rng = Rng::new(cfg.seed ^ ((tid as u64).wrapping_mul(0x9e3779b97f4a7c15)));
                // Each thread cycles through targets with staggered offsets so every target gets multi-island coverage
                let mut target_cursor = tid % targets.len();
                let mut local_evals = 0u64;
                let mut local_moves = [0u64; 4];

                while !stop.load(Ordering::Relaxed) {
                    if Instant::now() >= deadline {
                        stop.store(true, Ordering::Relaxed);
                        break;
                    }
                    let ti = target_cursor;
                    target_cursor = (target_cursor + 1) % targets.len();
                    let t = &targets[ti];

                    // Initialize an island population for target `ti`
                    let mut pop = init_population(t, &pool, cfg.strict, cfg.tol, pop_size, &mut rng);

                    // Seed 2 slots from global stepping stones if available
                    if let Ok(stones) = stepping_stones.try_lock() {
                        if !stones.is_empty() {
                            for _ in 0..3 {
                                let sb = &stones[rng.usize(stones.len())];
                                if sb.len() <= t.max_k {
                                    if let Some((val, _ln0)) = eval_bits(sb, cfg.strict) {
                                        if val.re.is_finite() && val.im.is_finite() {
                                            let err = rel_err(val, t);
                                            if err.is_finite() {
                                                let fit = fitness(err, sb.len(), cfg.tol);
                                                let worst = pop.len() - 1;
                                                if fit < pop[worst].fit {
                                                    pop[worst] = Indiv { bits: sb.clone(), err, fit };
                                                    pop.sort_by(|a, b| a.fit.total_cmp(&b.fit));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    // Run one simulated-annealing + evolutionary epoch (1,200 proposals per island visit)
                    let epoch_steps = 1200usize;
                    let mut seen_local: HashSet<u128> = HashSet::with_capacity(512);

                    for step in 0..epoch_steps {
                        if step & 127 == 0 && Instant::now() >= deadline {
                            stop.store(true, Ordering::Relaxed);
                            break;
                        }
                        let progress = (step as f64) / (epoch_steps as f64);
                        let temp = 1.2 * (1.0 - progress).powi(2) + 0.03;

                        // Tournament selection of parent
                        let i1 = rng.usize(pop.len());
                        let i2 = rng.usize(pop.len());
                        let p_idx = if pop[i1].fit <= pop[i2].fit { i1 } else { i2 };
                        let parent = &pop[p_idx];

                        // Choose one of the 4 validity-preserving moves
                        // If parent is already a hit, bias heavily toward Tamari + shrinking to reduce K!
                        let r = rng.f64();
                        let (move_kind, child_opt) = if parent.err <= cfg.tol {
                            if r < 0.35 {
                                (0usize, move_tamari(&parent.bits, &mut rng))
                            } else if r < 0.80 {
                                (3usize, move_shrink(&parent.bits, &pool, cfg.strict, &mut rng))
                            } else if r < 0.90 {
                                (2usize, move_bit_opcode(&parent.bits, &pool, t.max_k, cfg.strict, &mut rng))
                            } else {
                                let q_idx = rng.usize(pop.len());
                                (1usize, move_crossover(&parent.bits, &pop[q_idx].bits, t.max_k, &mut rng))
                            }
                        } else if r < 0.22 {
                            (0usize, move_tamari(&parent.bits, &mut rng))
                        } else if r < 0.44 {
                            let mate_bits = if rng.f64() < 0.25 {
                                stepping_stones
                                    .try_lock()
                                    .ok()
                                    .and_then(|s| if s.is_empty() { None } else { Some(s[rng.usize(s.len())].clone()) })
                            } else {
                                None
                            };
                            let moved = match mate_bits {
                                Some(ref mb) => move_crossover(&parent.bits, mb, t.max_k, &mut rng),
                                None => {
                                    let q_idx = rng.usize(pop.len());
                                    move_crossover(&parent.bits, &pop[q_idx].bits, t.max_k, &mut rng)
                                }
                            };
                            (1usize, moved)
                        } else if r < 0.78 {
                            (2usize, move_bit_opcode(&parent.bits, &pool, t.max_k, cfg.strict, &mut rng))
                        } else {
                            (3usize, move_shrink(&parent.bits, &pool, cfg.strict, &mut rng))
                        };

                        local_moves[move_kind] += 1;
                        let Some(child_bits) = child_opt else {
                            continue;
                        };
                        if child_bits.len() > t.max_k {
                            continue;
                        }
                        local_evals += 1;
                        let Some((val, ln0)) = eval_bits(&child_bits, cfg.strict) else {
                            continue;
                        };

                        // Opportunistic closure probe against ALL targets for novel values
                        let vk = val_key(val);
                        if seen_local.insert(vk) {
                            probe_all_targets_and_closure(
                                &child_bits,
                                val,
                                ln0,
                                targets,
                                &pool,
                                cfg.strict,
                                cfg.tol,
                                &archives,
                                &out_lock,
                            );
                        }

                        if !val.re.is_finite() || !val.im.is_finite() {
                            continue;
                        }
                        let err = rel_err(val, t);
                        if !err.is_finite() {
                            continue;
                        }
                        let fit = fitness(err, child_bits.len(), cfg.tol);

                        // Simulated annealing / elitist replacement against a random slot (excluding slot 0 elite)
                        let replace_idx = if fit < pop[0].fit {
                            0
                        } else {
                            1 + rng.usize(pop.len().saturating_sub(1).max(1))
                        };
                        let delta = fit - pop[replace_idx].fit;
                        let accept = delta <= 0.0 || rng.f64() < (-delta / temp).exp();
                        if accept {
                            let improved_best = err < pop[0].err;
                            pop[replace_idx] = Indiv { bits: child_bits.clone(), err, fit };
                            if replace_idx != 0 && fit < pop[0].fit {
                                pop.swap(0, replace_idx);
                            }
                            if improved_best && err < 1e-3 {
                                record_candidate(ti, t, &child_bits, val, ln0, cfg.tol, &archives, &out_lock);
                                // Share as a cross-target stepping stone
                                if let Ok(mut stones) = stepping_stones.try_lock() {
                                    if stones.len() < 4096 {
                                        stones.push(child_bits);
                                    } else {
                                        let slot = rng.usize(stones.len());
                                        stones[slot] = child_bits;
                                    }
                                }
                            }
                        }
                    }
                }

                total_evals.fetch_add(local_evals, Ordering::Relaxed);
                for m in 0..4 {
                    move_counts[m].fetch_add(local_moves[m], Ordering::Relaxed);
                }
            });
        }
    });

    let elapsed = started.elapsed().as_secs_f64();
    let evals = total_evals.load(Ordering::Relaxed);
    println!(
        "\nEVOLVE done t={:.2}s evals={} ({:.0}/s) moves=[tamari={}, xover={}, opcode={}, shrink={}]",
        elapsed,
        evals,
        (evals as f64) / elapsed.max(1e-6),
        move_counts[0].load(Ordering::Relaxed),
        move_counts[1].load(Ordering::Relaxed),
        move_counts[2].load(Ordering::Relaxed),
        move_counts[3].load(Ordering::Relaxed),
    );
    println!(
        "\n{:<10} {:<8} {:<6} {:<5} {:<11} {}",
        "TARGET", "TYPE", "MAX_K", "BESTK", "REL_ERR", "BEST_WORD"
    );
    println!("{}", "-".repeat(100));
    for (ti, t) in targets.iter().enumerate() {
        let arch = archives[ti].lock().unwrap();
        let kind = if t.is_record {
            format!("rec<{}", t.record_k.unwrap_or(0))
        } else {
            "new".to_string()
        };
        let shown = arch.best_hit.as_ref().or(arch.best_overall.as_ref());
        match shown {
            Some(rec) => {
                let tag = if rec.err <= cfg.tol { " [HIT]" } else { "" };
                println!(
                    "{:<10} {:<8} {:<6} {:<5} {:<11.3e} {} (ln0={}){}",
                    t.id,
                    kind,
                    t.max_k,
                    rec.k,
                    rec.err,
                    rec.word,
                    if rec.ln0 { 1 } else { 0 },
                    tag
                );
            }
            None => {
                println!("{:<10} {:<8} {:<6} {:<5} {:<11} -", t.id, kind, t.max_k, "-", "-");
            }
        }
    }
}
