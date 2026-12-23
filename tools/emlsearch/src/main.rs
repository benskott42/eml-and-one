// Bottom-up EML search. Mirrors lib/eml/complex.ts float semantics (lower cut,
// signed zeros, quarter-turn trig reduction, ulp cancellation snap) and the
// golf.ts pool rules (reject exp overflow/underflow of a finite input, and an
// infinity that ln 0 did not produce).
//
// Value dedup is heuristic: a key is ~11 significant digits per component, and
// each key admits SLOTS representatives. One slot is not enough: the K 17 word
// 1111EE1E1E1EE11EE is -1 + 4.4e-114, float64 cannot tell it from -1, and if it
// holds the only slot every word built on -1 inherits the error (the strict K 31
// -1/2 and K 37 1/3 records are then missed). Hits are CANDIDATES only; verify
// them with verify.py (100 and 700 digits) and the repo's acceptsConstantProgram.
//
// usage: emlsearch <max_leaves> <strict:0|1> <targets.tsv> [store_leaves]
//        emlsearch eval <word>            trace a word gate by gate
// env:   SLOTS (default 1, use 3), CAND_CAP (per target per level, default 64),
//        KEY_SHIFT (dropped mantissa bits, default 16), PROBE=<word> (report
//        whether each subtree's key is in the pool, and its representative).
// The last level is streamed (checked against targets, not stored).
// K 41 (max_leaves 21, store 20, SLOTS=3) takes ~5 min on 16 cores and ~35 GB.
// MITM=1 (with store_leaves = max_leaves): after building the pool, invert the last
// gate. For each stored a and target t, ln_lower(b) = exp(a) - t gives b; b is looked
// up among all stored values, so words up to 2*K(pool)+1 are reached. MITM_KMAX caps
// the length kept, MITM_TOL the float tolerance (default 1e-11). A K 35 pool takes
// about 90 s; that run found -i*pi without ln 0 at K 47.
// Coarse keys collapse |x| <= 1e-12 to bucket 0. A query on that cut also probes the
// first nonzero bit-bucket (and the cut probes bucket 0); other bucket-0 queries stay
// on bucket 0 so the common tiny scan does not grow.
// SPINE=1: best-first backward search from each target along a spine of gates whose
// off-spine sibling has K <= SPINE_SIB_K (default 13). SPINE_DEPTH (default 3) is the
// gate budget, SPINE_KMAX (default 63) the longest word kept, SPINE_TOL (default
// 1e-11) the float check. Goals are VAL (A = V), EXP (exp(A) = W) and EXPEXP
// (exp(exp(A)) = Z), inverted on the lower cut Arg in [-pi, pi), with ln 0 = -inf.
// VAL is looked up in the pool; EXP is looked up in cexp(pool) so a 2*pi*i*k branch
// is not dropped. `emlsearch spine-selftest [0|1]` checks -2, -3 and -i*pi.
use std::cmp::Ordering as CmpOrdering;
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::f64::consts::{LN_2, PI};
use std::hash::{BuildHasherDefault, Hasher};
use std::io::{BufRead, Write};
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::sync::Mutex;

#[derive(Default)]
struct FxHasher(u64);
impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 { self.0 }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &b in bytes {
            h = (h.rotate_left(5) ^ (b as u64)).wrapping_mul(0x517cc1b727220a95);
        }
        self.0 = h;
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95);
    }
    #[inline]
    fn write_i64(&mut self, i: i64) { self.write_u64(i as u64); }
    #[inline]
    fn write_u128(&mut self, i: u128) {
        self.write_u64(i as u64);
        self.write_u64((i >> 64) as u64);
    }
}
type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

#[derive(Clone, Copy)]
struct C { re: f64, im: f64 }

fn js_round(x: f64) -> f64 { (x + 0.5).floor() }
fn is_neg_zero(x: f64) -> bool { x == 0.0 && x.is_sign_negative() }

fn reduced_trig(im: f64) -> C {
    if !im.is_finite() { return C { re: f64::NAN, im: f64::NAN }; }
    let quarter = PI / 2.0;
    let steps = js_round(im / quarter);
    let delta = im - steps * quarter;
    let sine = if delta == 0.0 { 0.0 } else { delta.sin() };
    let cosine = if delta == 0.0 { 1.0 } else { delta.cos() };
    let axis = (steps.rem_euclid(4.0) as i32) & 3;
    match axis { 0 => C { re: cosine, im: sine }, 1 => C { re: -sine, im: cosine }, 2 => C { re: -cosine, im: -sine }, _ => C { re: sine, im: -cosine } }
}
fn cis(im: f64, mag: f64) -> C {
    let t = reduced_trig(im);
    if mag == f64::INFINITY {
        let f = |p: f64| if p == 0.0 { 0.0 } else if p > 0.0 { f64::INFINITY } else { f64::NEG_INFINITY };
        return C { re: f(t.re), im: f(t.im) };
    }
    C { re: mag * t.re, im: mag * t.im }
}
fn signed_zero(p: f64) -> f64 { if p < 0.0 || is_neg_zero(p) { -0.0 } else { 0.0 } }
fn underflow_cis(im: f64) -> C { let t = reduced_trig(im); C { re: signed_zero(t.re), im: signed_zero(t.im) } }
fn cexp(z: C) -> C {
    if z.re == f64::NEG_INFINITY && z.im.is_finite() { return underflow_cis(z.im); }
    if z.re == f64::INFINITY && z.im.is_finite() { return cis(z.im, f64::INFINITY); }
    if !z.re.is_finite() || !z.im.is_finite() { return C { re: f64::NAN, im: f64::NAN }; }
    let m = z.re.exp();
    if m == 0.0 { return underflow_cis(z.im); }
    if m == f64::INFINITY { return cis(z.im, f64::INFINITY); }
    cis(z.im, m)
}
fn log_mag(re: f64, im: f64) -> f64 {
    let (ax, ay) = (re.abs(), im.abs());
    let large = f64::MAX / 4.0;
    if ax > large || ay > large { return (ax / 2.0).hypot(ay / 2.0).ln() + LN_2; }
    ax.hypot(ay).ln()
}
fn clog(z: C) -> C {
    if z.re == 0.0 && z.im == 0.0 {
        if is_neg_zero(z.re) { return C { re: f64::NEG_INFINITY, im: -PI }; }
        return C { re: f64::NEG_INFINITY, im: if is_neg_zero(z.im) { -0.0 } else { 0.0 } };
    }
    let arg = if z.re < 0.0 && z.im == 0.0 { -PI } else { z.im.atan2(z.re) };
    let re = log_mag(z.re, z.im);
    if re.is_nan() || arg.is_nan() { return C { re: f64::NAN, im: f64::NAN }; }
    C { re, im: arg }
}
fn unit_ulp(s: f64) -> f64 { let ax = s.abs(); if !(ax > 0.0) || !ax.is_finite() { 0.0 } else { 2f64.powi(ax.log2().floor() as i32 - 52) } }
fn cancelled(diff: f64, l: f64, r: f64) -> f64 {
    if diff == 0.0 || !diff.is_finite() { return diff; }
    let scale = l.abs().max(r.abs());
    if scale > 0.0 && diff.abs() <= 2.0 * unit_ulp(scale) { 0.0 } else { diff }
}
fn eml(x: C, y: C) -> C {
    let a = cexp(x);
    let b = clog(y);
    let re = cancelled(a.re - b.re, a.re, b.re);
    let im = cancelled(a.im - b.im, a.im, b.im);
    if re.is_nan() || im.is_nan() { C { re: f64::NAN, im: f64::NAN } } else { C { re, im } }
}
fn exp_underflows(a: C) -> bool {
    if !a.re.is_finite() || !a.im.is_finite() { return false; }
    if a.re == 0.0 && a.im == 0.0 { return false; }
    let m = a.re.exp();
    m == 0.0 || m < 2f64.powi(-1022)
}
static SHIFT: AtomicU32 = AtomicU32::new(16);
fn part_key(x: f64) -> u64 {
    let sh = SHIFT.load(Ordering::Relaxed);
    if sh == 0 {
        // Use reserved quiet-NaN tags for special values so bit 63 (the sign bit) is preserved on finite nonzeros.
        if x == 0.0 { return if x.is_sign_negative() { 0x7ff8_0000_0000_0001 } else { 0x7ff8_0000_0000_0002 }; }
        if x == f64::INFINITY { return 0x7ff8_0000_0000_0003; }
        if x == f64::NEG_INFINITY { return 0x7ff8_0000_0000_0004; }
        return x.to_bits();
    }
    if x == 0.0 { return if x.is_sign_negative() { 1 } else { 2 }; }
    if x == f64::INFINITY { return 3; }
    if x == f64::NEG_INFINITY { return 4; }
    let b = x.to_bits();
    let rounded = b.wrapping_add(1u64 << (sh - 1)) >> sh;
    rounded | (1u64 << 63)
}
fn key(v: C) -> u128 { ((part_key(v.re) as u128) << 64) | part_key(v.im) as u128 }

// Bit-bucket of |x|, sign in the sign of the key. 0 (both signs) is 0.
#[inline]
fn coarse_bits(x: f64) -> i64 {
    if x == 0.0 { return 0; }
    if !x.is_finite() { return if x.is_sign_positive() { i64::MAX - 1 } else { i64::MIN + 1 }; }
    let b = (x.abs().to_bits() >> 22) as i64;
    if x.is_sign_negative() { -b } else { b }
}
// |x| <= 1e-12 shares one bucket. That jump is bridged in probes_for, not here.
#[inline]
fn coarse(x: f64) -> i64 {
    if !x.is_finite() { return if x.is_sign_positive() { i64::MAX - 1 } else { i64::MIN + 1 }; }
    if x.abs() <= 1e-12 { return 0; }
    coarse_bits(x)
}
fn tiny_bucket() -> i64 { coarse_bits(1e-12) }

#[derive(Clone, Copy)]
struct Probes { k: [i64; 8], n: u8 }

#[inline]
fn probes_push(p: &mut Probes, x: i64) {
    let n = p.n as usize;
    for i in 0..n { if p.k[i] == x { return; } }
    if n < p.k.len() { p.k[n] = x; p.n += 1; }
}
// Neighbor buckets of a query. Bucket 0 is a sentinel, so a query that lands on the
// 1e-12 cut (its uncollapsed key is the first nonzero tiny bucket, or ±1 of it)
// also probes that tiny bucket, and a query already in that tiny bucket also probes 0.
#[inline]
fn probes_for(x: f64, tiny: i64) -> Probes {
    let mut p = Probes { k: [0; 8], n: 0 };
    let k = coarse(x);
    let on_cut = |raw: i64| (raw.saturating_abs() - tiny).abs() <= 1;
    if k == 0 {
        probes_push(&mut p, 0);
        if x.is_finite() && x != 0.0 {
            let raw = coarse_bits(x);
            if on_cut(raw) {
                for d in -1..=1i64 { probes_push(&mut p, raw.saturating_add(d)); }
            }
        }
    } else {
        for d in -1..=1i64 { probes_push(&mut p, k.saturating_add(d)); }
        if on_cut(k) { probes_push(&mut p, 0); }
    }
    p
}
fn next_larger_mag(x: f64) -> f64 { f64::from_bits(x.to_bits() + 1) }
fn assert_coarse_boundary() {
    let tiny = tiny_bucket();
    assert!(tiny > 1, "tiny bucket {tiny}");
    assert_eq!(coarse(0.0), 0);
    assert_eq!(coarse(-0.0), 0);
    assert_eq!(coarse(1e-15), 0);
    assert_eq!(coarse(-1e-12), 0);
    assert_eq!(coarse(1e-12), 0);
    let up = next_larger_mag(1e-12);
    assert!(up > 1e-12 && coarse(up) == tiny, "up={up} coarse={}", coarse(up));
    assert_eq!(coarse_bits(1e-12), tiny);
    let down_neg = next_larger_mag(-1e-12);
    assert!(down_neg < -1e-12 && coarse(down_neg) == -tiny, "down={down_neg} coarse={}", coarse(down_neg));
    let at = probes_for(1e-12, tiny);
    assert!(at.k[..at.n as usize].contains(&0) && at.k[..at.n as usize].contains(&tiny));
    let above = probes_for(up, tiny);
    assert!(above.k[..above.n as usize].contains(&0) && above.k[..above.n as usize].contains(&tiny));
    let zero = probes_for(0.0, tiny);
    assert!(zero.k[..zero.n as usize].contains(&0) && !zero.k[..zero.n as usize].contains(&tiny));
    let ord = probes_for(1.0, tiny);
    assert!(!ord.k[..ord.n as usize].contains(&0) && !ord.k[..ord.n as usize].contains(&tiny));
}

struct Pool { re: Vec<f64>, im: Vec<f64>, l: Vec<u32>, r: Vec<u32>, ln0: Vec<bool>, level: Vec<usize> }

fn word(p: &Pool, id: u32, out: &mut String) {
    // iterative post-order
    let mut st: Vec<(u32, bool)> = vec![(id, false)];
    while let Some((n, seen)) = st.pop() {
        if p.l[n as usize] == u32::MAX { out.push('1'); continue; }
        if !seen { st.push((n, true)); st.push((p.r[n as usize], false)); st.push((p.l[n as usize], false)); } else { out.push('E'); }
    }
}

struct Target { id: String, re: f64, im: f64, kmax: u32 }

// --- backward spine -------------------------------------------------------
// A state is a goal for the still-unbuilt inner expression.
//   VAL    A = V
//   EXP    exp(A) = W, W finite and nonzero
//   EXPEXP exp(exp(A)) = Z, Z finite and nonzero
// Off-spine siblings are pool words with K <= SPINE_SIB_K. A baked Step is one
// gate outside the inner expression; `pending` is the innermost gate of an inline
// (depth-capped) candidate that was never queued.

const VAL: u8 = 0;
const EXP: u8 = 1;
const EXPEXP: u8 = 2;

struct Sib {
    id: u32, k: u32, re: f64, im: f64, ln0: u8, zero: u8,
    clog_ok: u8, cexp_ok: u8, ee_ok: u8,
    clog_re: f64, clog_im: f64, cexp_re: f64, cexp_im: f64, ee_re: f64, ee_im: f64,
}
struct Step { parent: u32, side: u8, sib: u32 }
#[derive(Clone, Copy)]
struct St { mode: u8, depth: u8, ln0: u8, step: u32, k_acc: u32, re: f64, im: f64 }
#[derive(Clone, Copy)]
struct Pending { side: u8, sib: u32, k: u32, ln0: u8 }
struct HeapItem { k: u32, seq: u32, st: St }
impl PartialEq for HeapItem { fn eq(&self, o: &Self) -> bool { self.k == o.k && self.seq == o.seq } }
impl Eq for HeapItem {}
impl PartialOrd for HeapItem { fn partial_cmp(&self, o: &Self) -> Option<CmpOrdering> { Some(self.cmp(o)) } }
impl Ord for HeapItem {
    fn cmp(&self, o: &Self) -> CmpOrdering { o.k.cmp(&self.k).then(o.seq.cmp(&self.seq)) }
}

fn cmul(a: C, b: C) -> C { C { re: a.re * b.re - a.im * b.im, im: a.re * b.im + a.im * b.re } }
fn cdiv(a: C, b: C) -> C {
    let d = b.re * b.re + b.im * b.im;
    if !(d > 0.0) || !d.is_finite() { return C { re: f64::NAN, im: f64::NAN }; }
    C { re: (a.re * b.re + a.im * b.im) / d, im: (a.im * b.re - a.re * b.im) / d }
}
fn in_lower_cut(im: f64) -> bool { im >= -PI - 1e-8 && im < PI }
fn goal_ok(mode: u8, re: f64, im: f64) -> bool {
    if re.is_nan() || im.is_nan() { return false; }
    if mode == VAL { return true; }
    re.is_finite() && im.is_finite() && !(re == 0.0 && im == 0.0)
}
fn log_branches(re: f64, im: f64) -> Option<[C; 3]> {
    if !re.is_finite() || !im.is_finite() || (re == 0.0 && im == 0.0) { return None; }
    let l = clog(C { re, im });
    if !l.re.is_finite() || !l.im.is_finite() { return None; }
    Some([
        C { re: l.re, im: l.im - 2.0 * PI },
        C { re: l.re, im: l.im },
        C { re: l.re, im: l.im + 2.0 * PI },
    ])
}
fn comp_near(q: f64, p: f64) -> bool {
    if q == p { return true; }
    if !q.is_finite() || !p.is_finite() { return false; }
    let diff = (q - p).abs();
    let scale = q.abs().max(p.abs());
    if scale > 1e-6 { return diff <= 1e-8 * scale.max(1.0); }
    // 1e-18 absolute slack for a residual next to a moderate tiny value.
    // Below 1e-16 that slack would treat every underflow as the same number,
    // so match those by magnitude instead.
    if scale < 1e-16 { return diff <= 1e-4 * scale; }
    diff <= 1e-18 || diff <= 1e-4 * scale
}
fn zero_rad(q: f64) -> f64 {
    let aq = q.abs();
    if !q.is_finite() { return 0.0; }
    let rel = 1e-3 * aq;
    if aq < 1e-16 { rel } else { rel.max(1e-17) }
}
fn near(q: C, p: C) -> bool { comp_near(q.re, p.re) && comp_near(q.im, p.im) }
fn snap_c(v: C) -> C {
    let thr = 1e-13 * v.re.abs().max(v.im.abs());
    let s = |x: f64| if x.abs() <= thr { 0.0 } else { x };
    C { re: s(v.re), im: s(v.im) }
}
fn eval_word(w: &str) -> Option<(C, bool)> {
    let mut st: Vec<(C, bool)> = Vec::new();
    for ch in w.chars() {
        if ch == '1' { st.push((C { re: 1.0, im: 0.0 }, false)); continue; }
        let (y, yl) = st.pop()?;
        let (x, xl) = st.pop()?;
        let v = eml(x, y);
        if v.re.is_nan() || v.im.is_nan() { return None; }
        st.push((v, xl || yl || (y.re == 0.0 && y.im == 0.0)));
    }
    if st.len() != 1 { return None; }
    st.pop()
}
fn apply_gate(pool: &Pool, w: &mut String, side: u8, sib: u32) {
    let mut sw = String::new();
    word(pool, sib, &mut sw);
    if side == 0 { w.push_str(&sw); } else { sw.push_str(w); *w = sw; }
    w.push('E');
}
fn assemble(pool: &Pool, steps: &[Step], step: u32, pending: Option<Pending>, tip: u32) -> String {
    let mut w = String::new();
    word(pool, tip, &mut w);
    if let Some(p) = pending { apply_gate(pool, &mut w, p.side, p.sib); }
    let mut s = step;
    let mut guard = 0;
    while s != u32::MAX {
        let g = &steps[s as usize];
        apply_gate(pool, &mut w, g.side, g.sib);
        s = g.parent;
        guard += 1;
        if guard > 32 { break; }
    }
    w
}

struct Spine<'a> {
    pool: &'a Pool,
    k_of: &'a [u32],
    val_table: &'a [(i64, i64, u32)],
    exp_table: &'a [(i64, i64, u32)],
    // Pool values (or their exp) that fell in coarse bucket (0, 0), sorted by
    // the real component. A probe of that bucket binary-searches a window
    // instead of walking every tiny. The window is wider than `near` allows.
    val_index: &'a FxHashMap<(i64, i64), u32>,
    exp_index: &'a FxHashMap<(i64, i64), u32>,
    val00: &'a [(f64, f64, u32)],
    exp00: &'a [(f64, f64, u32)],
    sibs: &'a [Sib],
    tiny: i64,
    depth_max: u8,
    kmax: u32,
    tol: f64,
    strict: bool,
    cap: usize,
    paths: u8,
    pop_cap: usize,
    heap_cap: usize,
}

fn env_u64(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}
fn env_f64(name: &str, default: f64) -> f64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

impl Spine<'_> {
    fn for_ids(&self, table: &[(i64, i64, u32)], index: &FxHashMap<(i64, i64), u32>, zeros: &[(f64, f64, u32)], q: C, mut f: impl FnMut(u32)) {
        let mut seen = [u32::MAX; 48];
        let mut sn = 0usize;
        fn emit(id: u32, seen: &mut [u32; 48], sn: &mut usize, f: &mut impl FnMut(u32)) {
            if seen[..*sn].contains(&id) { return; }
            if *sn < seen.len() { seen[*sn] = id; *sn += 1; }
            f(id);
        }
        let mut one = |qq: C, seen: &mut [u32; 48], sn: &mut usize| {
            let pr = probes_for(qq.re, self.tiny);
            let pi = probes_for(qq.im, self.tiny);
            for a in 0..pr.n as usize {
                for b in 0..pi.n as usize {
                    let (qr, qi) = (pr.k[a], pi.k[b]);
                    // Both components collapsed into the 1e-12 bucket. Walk a window
                    // wider than `near`, not the whole bucket (tens of thousands).
                    if qr == 0 && qi == 0 {
                        if qq.re.is_finite() && qq.im.is_finite() {
                            let rr = zero_rad(qq.re);
                            let ir = zero_rad(qq.im);
                            let lo = zeros.partition_point(|e| e.0 < qq.re - rr);
                            let hi = zeros.partition_point(|e| e.0 <= qq.re + rr);
                            for e in &zeros[lo..hi] {
                                if (e.1 - qq.im).abs() > ir { continue; }
                                emit(e.2, seen, sn, &mut f);
                            }
                        }
                        continue;
                    }
                    let Some(&start) = index.get(&(qr, qi)) else { continue; };
                    let mut j = start as usize;
                    while j < table.len() && table[j].0 == qr && table[j].1 == qi {
                        let id = table[j].2;
                        j += 1;
                        emit(id, seen, sn, &mut f);
                    }
                }
            }
        };
        one(q, &mut seen, &mut sn);
        let s = snap_c(q);
        if s.re != q.re || s.im != q.im { one(s, &mut seen, &mut sn); }
    }

    fn consider(&self, steps: &[Step], st: St, pending: Option<Pending>, tip: u32, target: &Target, target_kmax: u32, sigs: &mut HashSet<(u32, u32, u32, u8)>, caps: &mut HashMap<usize, usize>, best: &mut Option<(usize, u8, String)>, emitted: &mut usize, mismatch: &mut usize, out: &Mutex<()>) {
        if self.strict && self.pool.ln0[tip as usize] { return; }
        let add = pending.map(|p| p.k).unwrap_or(0);
        let gate_ln0 = st.ln0 == 1 || pending.map(|p| p.ln0 == 1).unwrap_or(false);
        if self.strict && gate_ln0 { return; }
        let k = st.k_acc + add + self.k_of[tip as usize];
        if k == 0 || k > target_kmax { return; }
        let side = pending.map(|p| p.side).unwrap_or(255);
        let sib = pending.map(|p| p.sib).unwrap_or(u32::MAX);
        if !sigs.insert((st.step, sib, tip, side)) { return; }
        let w = assemble(self.pool, steps, st.step, pending, tip);
        if w.len() != k as usize { *mismatch += 1; return; }
        let Some((v, fl)) = eval_word(&w) else { return; };
        if self.strict && fl { return; }
        let tol = self.tol * target.re.abs().max(target.im.abs()).max(1.0);
        if (v.re - target.re).abs() > tol || (v.im - target.im).abs() > tol { return; }
        let n = caps.entry(k as usize).or_insert(0);
        if *n >= self.cap { return; }
        *n += 1;
        *emitted += 1;
        let flb: u8 = if fl { 1 } else { 0 };
        if best.as_ref().map(|b| (k as usize) < b.0).unwrap_or(true) {
            *best = Some((k as usize, flb, w.clone()));
        }
        let _g = out.lock().unwrap();
        println!("CAND\t{}\t{}\t{}\t{}", target.id, k, flb, w);
    }

    fn scan_val(&self, steps: &[Step], st: St, pending: Option<Pending>, re: f64, im: f64, target: &Target, target_kmax: u32, sigs: &mut HashSet<(u32, u32, u32, u8)>, caps: &mut HashMap<usize, usize>, best: &mut Option<(usize, u8, String)>, emitted: &mut usize, mismatch: &mut usize, out: &Mutex<()>) {
        let q = C { re, im };
        self.for_ids(self.val_table, self.val_index, self.val00, q, |id| {
            let p = C { re: self.pool.re[id as usize], im: self.pool.im[id as usize] };
            if near(q, p) { self.consider(steps, st, pending, id, target, target_kmax, sigs, caps, best, emitted, mismatch, out); }
        });
    }
    fn scan_exp(&self, steps: &[Step], st: St, pending: Option<Pending>, re: f64, im: f64, target: &Target, target_kmax: u32, sigs: &mut HashSet<(u32, u32, u32, u8)>, caps: &mut HashMap<usize, usize>, best: &mut Option<(usize, u8, String)>, emitted: &mut usize, mismatch: &mut usize, out: &Mutex<()>) {
        if !re.is_finite() || !im.is_finite() || (re == 0.0 && im == 0.0) { return; }
        let q = C { re, im };
        self.for_ids(self.exp_table, self.exp_index, self.exp00, q, |id| {
            let v = C { re: self.pool.re[id as usize], im: self.pool.im[id as usize] };
            if near(q, cexp(v)) { self.consider(steps, st, pending, id, target, target_kmax, sigs, caps, best, emitted, mismatch, out); }
        });
    }

    fn search_target(&self, target: &Target, out: &Mutex<()>) -> (usize, usize, usize, Option<(usize, u8, String)>) {
        let target_kmax = if target.kmax > 0 { self.kmax.min(target.kmax) } else { self.kmax };
        let mut steps: Vec<Step> = Vec::new();
        let mut heap: BinaryHeap<HeapItem> = BinaryHeap::new();
        let mut seen: FxHashMap<(u8, u64, u64), (u32, u8)> = FxHashMap::default();
        let mut sigs: HashSet<(u32, u32, u32, u8)> = HashSet::new();
        let mut caps: HashMap<usize, usize> = HashMap::new();
        let mut best: Option<(usize, u8, String)> = None;
        let mut seq = 0u32;
        let mut popped = 0usize;
        let mut emitted = 0usize;
        let mut mismatch = 0usize;
        let mut dropped = 0usize;
        let push = |heap: &mut BinaryHeap<HeapItem>, seen: &mut FxHashMap<(u8, u64, u64), (u32, u8)>, seq: &mut u32, dropped: &mut usize, st: St| {
            if !goal_ok(st.mode, st.re, st.im) { return; }
            if st.k_acc + 1 > target_kmax || st.depth > self.depth_max { return; }
            if heap.len() > self.heap_cap { *dropped += 1; return; }
            let key = (st.mode, st.re.to_bits(), st.im.to_bits());
            match seen.get_mut(&key) {
                Some(s) => {
                    if st.k_acc > s.0 { return; }
                    if st.k_acc == s.0 {
                        if s.1 >= self.paths { return; }
                        s.1 += 1;
                    } else { *s = (st.k_acc, 1); }
                }
                None => { seen.insert(key, (st.k_acc, 1)); }
            }
            let s = *seq; *seq = seq.wrapping_add(1);
            heap.push(HeapItem { k: st.k_acc, seq: s, st });
        };
        push(&mut heap, &mut seen, &mut seq, &mut dropped, St { mode: VAL, depth: 0, ln0: 0, step: u32::MAX, k_acc: 0, re: target.re, im: target.im });
        while let Some(item) = heap.pop() {
            let st = item.st;
            if let Some(&(best_k, _)) = seen.get(&(st.mode, st.re.to_bits(), st.im.to_bits())) {
                if st.k_acc > best_k { continue; }
            }
            popped += 1;
            if popped > self.pop_cap { dropped += 1; break; }
            if popped % 100_000 == 0 {
                let _g = out.lock().unwrap();
                println!("SPINE progress {}\tpopped={}\theap={}\temitted={}", target.id, popped, heap.len(), emitted);
                let _ = std::io::stdout().flush();
            }
            match st.mode {
                VAL => self.scan_val(&steps, st, None, st.re, st.im, target, target_kmax, &mut sigs, &mut caps, &mut best, &mut emitted, &mut mismatch, out),
                EXP => self.scan_exp(&steps, st, None, st.re, st.im, target, target_kmax, &mut sigs, &mut caps, &mut best, &mut emitted, &mut mismatch, out),
                _ => {}
            }
            // Zero-cost rewrites. EXPEXP -> EXP(clog Z + 2πik); EXP -> VAL(clog W + 2πik).
            if st.mode == EXP || st.mode == EXPEXP {
                if let Some(brs) = log_branches(st.re, st.im) {
                    let child_mode = if st.mode == EXPEXP { EXP } else { VAL };
                    for b in brs {
                        if st.depth < self.depth_max {
                            let mut c = st;
                            c.mode = child_mode;
                            c.re = b.re;
                            c.im = b.im;
                            push(&mut heap, &mut seen, &mut seq, &mut dropped, c);
                        } else if child_mode == VAL {
                            self.scan_val(&steps, st, None, b.re, b.im, target, target_kmax, &mut sigs, &mut caps, &mut best, &mut emitted, &mut mismatch, out);
                        } else {
                            self.scan_exp(&steps, st, None, b.re, b.im, target, target_kmax, &mut sigs, &mut caps, &mut best, &mut emitted, &mut mismatch, out);
                            if let Some(inner) = log_branches(b.re, b.im) {
                                for ib in inner {
                                    self.scan_val(&steps, st, None, ib.re, ib.im, target, target_kmax, &mut sigs, &mut caps, &mut best, &mut emitted, &mut mismatch, out);
                                }
                            }
                        }
                    }
                }
            }
            if st.mode == EXPEXP || st.depth >= self.depth_max { continue; }
            let inline = st.depth + 1 >= self.depth_max;
            for sib in self.sibs.iter() {
                if st.k_acc + sib.k + 2 > target_kmax { break; }
                // A = eml(C, s): ln is on the sibling.
                let right_ln0 = sib.ln0 == 1 || sib.zero == 1;
                if !(self.strict && right_ln0) {
                    if st.mode == VAL && sib.clog_ok == 1 {
                        let wr = st.re + sib.clog_re;
                        let wi = st.im + sib.clog_im;
                        // s = 0 has clog_ok = 0 (ln 0 = -∞), so it never builds a finite EXP goal.
                        self.spawn(st, sib, 0, EXP, wr, wi, right_ln0, inline, &mut steps, &mut heap, &mut seen, &mut seq, &mut dropped, target, target_kmax, &mut sigs, &mut caps, &mut best, &mut emitted, &mut mismatch, out);
                    } else if st.mode == VAL && sib.zero == 1 {
                        // ln 0 = -∞. exp(C) = V + (-∞) is not a finite nonzero EXP target.
                    }
                    if st.mode == EXP && sib.zero == 0 {
                        let z = cmul(C { re: st.re, im: st.im }, C { re: sib.re, im: sib.im });
                        self.spawn(st, sib, 0, EXPEXP, z.re, z.im, right_ln0, inline, &mut steps, &mut heap, &mut seen, &mut seq, &mut dropped, target, target_kmax, &mut sigs, &mut caps, &mut best, &mut emitted, &mut mismatch, out);
                    }
                }
                // A = eml(s, C): ln is on the spine child. Exact, no log branch on C.
                if self.strict && sib.ln0 == 1 { continue; }
                if st.mode == VAL && sib.cexp_ok == 1 {
                    let ur = sib.cexp_re - st.re;
                    let ui = sib.cexp_im - st.im;
                    if ur.is_finite() && ui.is_finite() && in_lower_cut(ui) {
                        let c = cexp(C { re: ur, im: ui });
                        let child_zero = c.re == 0.0 && c.im == 0.0;
                        let ln0 = sib.ln0 == 1 || child_zero;
                        self.spawn(st, sib, 1, VAL, c.re, c.im, ln0, inline, &mut steps, &mut heap, &mut seen, &mut seq, &mut dropped, target, target_kmax, &mut sigs, &mut caps, &mut best, &mut emitted, &mut mismatch, out);
                    }
                }
                if st.mode == EXP && sib.ee_ok == 1 && !(st.re == 0.0 && st.im == 0.0) {
                    let v = cdiv(C { re: sib.ee_re, im: sib.ee_im }, C { re: st.re, im: st.im });
                    let child_zero = v.re == 0.0 && v.im == 0.0;
                    let ln0 = sib.ln0 == 1 || child_zero;
                    self.spawn(st, sib, 1, VAL, v.re, v.im, ln0, inline, &mut steps, &mut heap, &mut seen, &mut seq, &mut dropped, target, target_kmax, &mut sigs, &mut caps, &mut best, &mut emitted, &mut mismatch, out);
                }
            }
        }
        if mismatch > 0 || dropped > 0 {
            let _g = out.lock().unwrap();
            println!("SPINE target {}\tmismatch={}\tdropped={}\tpopped={}", target.id, mismatch, dropped, popped);
        }
        (popped, emitted, mismatch, best)
    }

    fn spawn(&self, st: St, sib: &Sib, side: u8, mode: u8, re: f64, im: f64, ln0: bool, inline: bool, steps: &mut Vec<Step>, heap: &mut BinaryHeap<HeapItem>, seen: &mut FxHashMap<(u8, u64, u64), (u32, u8)>, seq: &mut u32, dropped: &mut usize, target: &Target, target_kmax: u32, sigs: &mut HashSet<(u32, u32, u32, u8)>, caps: &mut HashMap<usize, usize>, best: &mut Option<(usize, u8, String)>, emitted: &mut usize, mismatch: &mut usize, out: &Mutex<()>) {
        if self.strict && ln0 { return; }
        if !goal_ok(mode, re, im) { return; }
        let pend = Pending { side, sib: sib.id, k: sib.k + 1, ln0: if ln0 { 1 } else { 0 } };
        if inline {
            let child_k = st.k_acc + pend.k;
            if child_k + 1 > target_kmax { return; }
            match mode {
                VAL => self.scan_val(steps, st, Some(pend), re, im, target, target_kmax, sigs, caps, best, emitted, mismatch, out),
                EXP => {
                    self.scan_exp(steps, st, Some(pend), re, im, target, target_kmax, sigs, caps, best, emitted, mismatch, out);
                    if let Some(brs) = log_branches(re, im) {
                        for b in brs { self.scan_val(steps, st, Some(pend), b.re, b.im, target, target_kmax, sigs, caps, best, emitted, mismatch, out); }
                    }
                }
                _ => {
                    if let Some(brs) = log_branches(re, im) {
                        for b in brs {
                            self.scan_exp(steps, st, Some(pend), b.re, b.im, target, target_kmax, sigs, caps, best, emitted, mismatch, out);
                            if let Some(inner) = log_branches(b.re, b.im) {
                                for ib in inner { self.scan_val(steps, st, Some(pend), ib.re, ib.im, target, target_kmax, sigs, caps, best, emitted, mismatch, out); }
                            }
                        }
                    }
                }
            }
            return;
        }
        let child = St {
            mode,
            depth: st.depth + 1,
            ln0: if st.ln0 == 1 || ln0 { 1 } else { 0 },
            step: u32::MAX,
            k_acc: st.k_acc + pend.k,
            re, im,
        };
        if !goal_ok(child.mode, child.re, child.im) || child.k_acc + 1 > target_kmax || child.depth > self.depth_max { return; }
        if heap.len() > self.heap_cap { *dropped += 1; return; }
        let key = (child.mode, child.re.to_bits(), child.im.to_bits());
        match seen.get_mut(&key) {
            Some(s) => {
                if child.k_acc > s.0 { return; }
                if child.k_acc == s.0 {
                    if s.1 >= self.paths { return; }
                    s.1 += 1;
                } else { *s = (child.k_acc, 1); }
            }
            None => { seen.insert(key, (child.k_acc, 1)); }
        }
        let idx = steps.len() as u32;
        steps.push(Step { parent: st.step, side, sib: sib.id });
        let mut baked = child;
        baked.step = idx;
        let s = *seq; *seq = seq.wrapping_add(1);
        heap.push(HeapItem { k: baked.k_acc, seq: s, st: baked });
    }
}

fn run_spine(pool: &Pool, targets: &[Target], strict: bool, threads: usize, started: std::time::Instant) -> Vec<(String, usize, u8, String)> {
    assert_coarse_boundary();
    let tiny = tiny_bucket();
    let depth_max = env_u64("SPINE_DEPTH", 3).min(16) as u8;
    let sib_k = env_u64("SPINE_SIB_K", 13) as u32;
    let kmax = env_u64("SPINE_KMAX", 63) as u32;
    let tol = env_f64("SPINE_TOL", 1e-11);
    let cap = env_u64("SPINE_CAP", 300) as usize;
    let paths = env_u64("SPINE_PATHS", 3).clamp(1, 8) as u8;
    let pop_cap = env_u64("SPINE_POP_CAP", 3_000_000) as usize;
    let heap_cap = env_u64("SPINE_HEAP_CAP", 2_000_000) as usize;
    let n = pool.re.len();
    let mut k_of = vec![0u32; n];
    for leaves in 1..pool.level.len().saturating_sub(1) {
        let k = (2 * leaves - 1) as u32;
        for id in pool.level[leaves]..pool.level[leaves + 1] { k_of[id] = k; }
    }
    let mut val_table: Vec<(i64, i64, u32)> = Vec::new();
    let mut exp_table: Vec<(i64, i64, u32)> = Vec::new();
    for i in 0..n {
        let re = pool.re[i];
        let im = pool.im[i];
        if re.is_nan() || im.is_nan() { continue; }
        val_table.push((coarse(re), coarse(im), i as u32));
        // exp(-∞) = 0 is not an EXP goal (W ≠ 0). Any other finite nonzero exp,
        // including of a non-finite pool value, is indexed.
        if im.is_finite() && !re.is_nan() {
            let e = cexp(C { re, im });
            if e.re.is_finite() && e.im.is_finite() && !(e.re == 0.0 && e.im == 0.0) {
                exp_table.push((coarse(e.re), coarse(e.im), i as u32));
            }
        }
    }
    val_table.sort_unstable();
    exp_table.sort_unstable();
    let mut val00: Vec<(f64, f64, u32)> = Vec::new();
    let mut exp00: Vec<(f64, f64, u32)> = Vec::new();
    for &(kr, ki, id) in &val_table {
        if kr == 0 && ki == 0 {
            let i = id as usize;
            val00.push((pool.re[i], pool.im[i], id));
        }
    }
    for &(kr, ki, id) in &exp_table {
        if kr == 0 && ki == 0 {
            let e = cexp(C { re: pool.re[id as usize], im: pool.im[id as usize] });
            if e.re.is_finite() && e.im.is_finite() { exp00.push((e.re, e.im, id)); }
        }
    }
    fn by_re_im(a: &(f64, f64, u32), b: &(f64, f64, u32)) -> CmpOrdering {
        a.0.total_cmp(&b.0).then(a.1.total_cmp(&b.1)).then(a.2.cmp(&b.2))
    }
    val00.sort_unstable_by(by_re_im);
    exp00.sort_unstable_by(by_re_im);
    let mut sibs: Vec<Sib> = Vec::new();
    for i in 0..n {
        let k = k_of[i];
        if k == 0 || k > sib_k { continue; }
        if strict && pool.ln0[i] { continue; }
        let re = pool.re[i];
        let im = pool.im[i];
        if re.is_nan() || im.is_nan() { continue; }
        let zero = re == 0.0 && im == 0.0;
        let (mut clog_ok, mut clog_re, mut clog_im) = (0u8, 0.0, 0.0);
        if re.is_finite() && im.is_finite() && !zero {
            let c = clog(C { re, im });
            if c.re.is_finite() && c.im.is_finite() { clog_ok = 1; clog_re = c.re; clog_im = c.im; }
        }
        let (mut cexp_ok, mut cexp_re, mut cexp_im) = (0u8, 0.0, 0.0);
        let (mut ee_ok, mut ee_re, mut ee_im) = (0u8, 0.0, 0.0);
        // Finite inputs, and −∞ (ln 0): exp(−∞) = 0, so eml(−∞, C) = −ln C
        // is a real left inverse. +∞ does not yield a finite exp.
        if im.is_finite() && !re.is_nan() {
            let e = cexp(C { re, im });
            if e.re.is_finite() && e.im.is_finite() {
                cexp_ok = 1; cexp_re = e.re; cexp_im = e.im;
                let ee = cexp(e);
                if ee.re.is_finite() && ee.im.is_finite() { ee_ok = 1; ee_re = ee.re; ee_im = ee.im; }
            }
        }
        sibs.push(Sib {
            id: i as u32, k, re, im, ln0: if pool.ln0[i] { 1 } else { 0 }, zero: if zero { 1 } else { 0 },
            clog_ok, cexp_ok, ee_ok, clog_re, clog_im, cexp_re, cexp_im, ee_re, ee_im,
        });
    }
    sibs.sort_by_key(|s| (s.k, s.id));
    fn bucket_index(table: &[(i64, i64, u32)]) -> FxHashMap<(i64, i64), u32> {
        let mut index = FxHashMap::with_capacity_and_hasher(table.len(), Default::default());
        let mut prev = (i64::MIN, i64::MIN);
        for (i, e) in table.iter().enumerate() {
            let key = (e.0, e.1);
            if i == 0 || key != prev {
                prev = key;
                index.insert(key, i as u32);
            }
        }
        index
    }
    let val_index = bucket_index(&val_table);
    let exp_index = bucket_index(&exp_table);
    println!("SPINE siblings={} val={} exp={} bucket00={} depth={} sib_k={} kmax={} tol={} t={:.1}s", sibs.len(), val_table.len(), exp_table.len(), val00.len(), depth_max, sib_k, kmax, tol, started.elapsed().as_secs_f64());
    std::io::stdout().flush().unwrap();
    let spine = Spine { pool, k_of: &k_of, val_table: &val_table, exp_table: &exp_table, val_index: &val_index, exp_index: &exp_index, val00: &val00, exp00: &exp00, sibs: &sibs, tiny, depth_max, kmax, tol, strict, cap, paths, pop_cap, heap_cap };
    let out = Mutex::new(());
    let results: Mutex<Vec<(String, usize, u8, String)>> = Mutex::new(Vec::new());
    let next = AtomicUsize::new(0);
    let nthreads = threads.min(targets.len()).max(1);
    std::thread::scope(|sc| {
        for _ in 0..nthreads {
            let (spine, results, next, out) = (&spine, &results, &next, &out);
            sc.spawn(move || loop {
                let ti = next.fetch_add(1, Ordering::Relaxed);
                if ti >= targets.len() { break; }
                let t0 = std::time::Instant::now();
                let (popped, emitted, _m, best) = spine.search_target(&targets[ti], out);
                let _g = out.lock().unwrap();
                match &best {
                    Some((k, fl, w)) => {
                        println!("SPINE target {}\tbest={}\tln0={}\tpopped={}\temitted={}\tt={:.1}s\t{}", targets[ti].id, k, fl, popped, emitted, t0.elapsed().as_secs_f64(), w);
                        results.lock().unwrap().push((targets[ti].id.clone(), *k, *fl, w.clone()));
                    }
                    None => println!("SPINE target {}\tbest=none\tpopped={}\temitted={}\tt={:.1}s", targets[ti].id, popped, emitted, t0.elapsed().as_secs_f64()),
                }
                let _ = std::io::stdout().flush();
            });
        }
    });
    println!("SPINE done t={:.1}s", started.elapsed().as_secs_f64());
    std::io::stdout().flush().unwrap();
    results.into_inner().unwrap()
}

fn main() {
    let raw: Vec<String> = std::env::args().collect();
    if raw.get(1).map(String::as_str) == Some("eval") {
        let args = raw;
        let mut st: Vec<(C, String)> = Vec::new();
        for ch in args[2].chars() {
            if ch == '1' { st.push((C { re: 1.0, im: 0.0 }, "1".into())); continue; }
            let (y, wy) = st.pop().unwrap(); let (x, wx) = st.pop().unwrap();
            let v = eml(x, y);
            let w = format!("{}{}E", wx, wy);
            println!("{:>40} = {:e} {:e}  under={} ovf={} ln0={}", w, v.re, v.im, exp_underflows(x), x.re.is_finite() && x.re.exp().is_infinite(), y.re == 0.0 && y.im == 0.0);
            st.push((v, w));
        }
        return;
    }
    let selftest = raw.get(1).map(String::as_str) == Some("spine-selftest");
    let (args, selftest_strict): (Vec<String>, Option<String>) = if selftest {
        let strict = raw.get(2).cloned().unwrap_or_else(|| "0".into());
        let default_leaves = if strict == "1" { "14" } else { "12" };
        let leaves = std::env::var("SELFTEST_LEAVES").unwrap_or_else(|_| default_leaves.into());
        let path = std::env::temp_dir().join(format!("emlsearch-spine-selftest-{strict}.tsv"));
        std::fs::write(&path, "-2\t-2\t0\n-3\t-3\t0\n-1ipi\t0\t-3.141592653589793\n").unwrap();
        println!("SELFTEST strict={strict} leaves={leaves}");
        (vec![raw[0].clone(), leaves.clone(), strict.clone(), path.to_string_lossy().into_owned(), leaves], Some(strict))
    } else {
        (raw, None)
    };
    let max_leaves: usize = args[1].parse().unwrap();
    let strict = args[2] == "1";
    let mut targets: Vec<Target> = Vec::new();
    for line in std::io::BufReader::new(std::fs::File::open(&args[3]).unwrap()).lines() {
        let line = line.unwrap();
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() < 3 { continue; }
        let kmax = f.get(3).and_then(|s| s.parse().ok()).unwrap_or(0u32);
        targets.push(Target { id: f[0].to_string(), re: f[1].parse().unwrap(), im: f[2].parse().unwrap(), kmax });
    }
    targets.sort_by(|a, b| a.re.partial_cmp(&b.re).unwrap());
    let max_target_re = targets.iter().map(|t| t.re.abs()).fold(1e4_f64, f64::max) + 1.0;
    let store_leaves: usize = args.get(4).map(|s| s.parse().unwrap()).unwrap_or_else(|| max_leaves.saturating_sub(1));
    if let Ok(v) = std::env::var("KEY_SHIFT") {
        let sh: u32 = v.parse().unwrap();
        assert!(sh <= 52, "KEY_SHIFT must be in 0..=52");
        SHIFT.store(sh, Ordering::Relaxed);
    }
    let per_target_cap: usize = std::env::var("CAND_CAP").map(|v| v.parse().unwrap()).unwrap_or(64);
    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(8);
    const SHARDS: usize = 4096;
    let seen: Vec<Mutex<FxHashMap<u128, u8>>> = (0..SHARDS).map(|_| Mutex::new(FxHashMap::default())).collect();
    let slots: u8 = match std::env::var("SLOTS") {
        Ok(v) => v.parse().unwrap(),
        Err(_) if selftest => 3,
        Err(_) => 1,
    };
    let mut pool = Pool { re: vec![1.0], im: vec![0.0], l: vec![u32::MAX], r: vec![u32::MAX], ln0: vec![false], level: vec![0, 0, 1] };
    seen[(key(C { re: 1.0, im: 0.0 }) % SHARDS as u128) as usize].lock().unwrap().insert(key(C { re: 1.0, im: 0.0 }), 1);
    let cands: Mutex<Vec<(usize, usize, u32, u32, bool)>> = Mutex::new(Vec::new());
    let tcount: Vec<AtomicUsize> = (0..targets.len()).map(|_| AtomicUsize::new(0)).collect();
    let mut probes: Vec<(usize, C, String)> = Vec::new();
    if let Ok(pw) = std::env::var("PROBE") {
        let mut st: Vec<(C, String, usize)> = Vec::new();
        for ch in pw.chars() {
            if ch == '1' { st.push((C { re: 1.0, im: 0.0 }, "1".into(), 1)); continue; }
            let (y, wy, ny) = st.pop().unwrap(); let (x, wx, nx) = st.pop().unwrap();
            let v = eml(x, y); let w = format!("{}{}E", wx, wy);
            probes.push((nx + ny, v, w.clone())); st.push((v, w, nx + ny));
        }
    }
    let mut cum_finite = 1usize;
    println!("LEVEL n=1 K=1 new=1 finite_new=1 cum_finite=1");
    let started = std::time::Instant::now();
    for n in 2..=max_leaves {
        let store = n <= store_leaves;
        // all (i, j) with i + j = n, over left index ranges
        let mut tasks: Vec<(usize, usize, usize)> = Vec::new(); // (left node, j level, ...)
        for i in 1..n {
            let j = n - i;
            for a in pool.level[i]..pool.level[i + 1] { tasks.push((a, j, 0)); }
        }
        let next = AtomicUsize::new(0);
        let chunk = 64usize;
        let results: Vec<Vec<(f64, f64, u32, u32, bool)>> = std::thread::scope(|s| {
            let mut hs = Vec::new();
            for _ in 0..threads {
                let (pool, tasks, next, seen, targets, cands, tcount, slots) = (&pool, &tasks, &next, &seen, &targets, &cands, &tcount, slots);
                hs.push(s.spawn(move || {
                    let mut local: Vec<(f64, f64, u32, u32, bool)> = Vec::new();
                    let mut local_full: FxHashMap<u128, u8> = FxHashMap::default();
                    loop {
                        let st = next.fetch_add(chunk, Ordering::Relaxed);
                        if st >= tasks.len() { break; }
                        for t in &tasks[st..(st + chunk).min(tasks.len())] {
                            let a = t.0;
                            let av = C { re: pool.re[a], im: pool.im[a] };
                            if exp_underflows(av) { continue; }
                            if av.re.is_finite() && av.re.exp() == f64::INFINITY { continue; }
                            for b in pool.level[t.1]..pool.level[t.1 + 1] {
                                let bv = C { re: pool.re[b], im: pool.im[b] };
                                let fl = pool.ln0[a] || pool.ln0[b] || (bv.re == 0.0 && bv.im == 0.0);
                                if strict && fl { continue; }
                                let v = eml(av, bv);
                                if v.re.is_nan() || v.im.is_nan() { continue; }
                                let fin = v.re.is_finite() && v.im.is_finite();
                                if !fin && !fl { continue; }
                                if fin && v.re.abs() <= max_target_re {
                                    // binary search targets by re
                                    let tol = 1e-9 * v.re.abs().max(v.im.abs()).max(1.0);
                                    let lo = targets.partition_point(|x| x.re < v.re - tol);
                                    let mut k = lo;
                                    while k < targets.len() && targets[k].re <= v.re + tol {
                                        if (targets[k].im - v.im).abs() <= tol && tcount[k].fetch_add(1, Ordering::Relaxed) < per_target_cap {
                                            cands.lock().unwrap().push((k, n, a as u32, b as u32, fl));
                                        }
                                        k += 1;
                                    }
                                }
                                if !store { continue; }
                                let kk = key(v);
                                if local_full.get(&kk).copied().unwrap_or(0) >= slots { continue; }
                                let (admit, global_c) = {
                                    let mut g = seen[(kk % SHARDS as u128) as usize].lock().unwrap();
                                    let c = g.entry(kk).or_insert(0);
                                    if *c < slots { *c += 1; (true, *c) } else { (false, *c) }
                                };
                                if global_c >= slots && local_full.len() < 1_048_576 {
                                    local_full.insert(kk, global_c);
                                }
                                if admit { local.push((v.re, v.im, a as u32, b as u32, fl)); }
                            }
                        }
                    }
                    local
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        // reset per-level cap so each level reports its own candidates
        for c in &tcount { c.store(0, Ordering::Relaxed); }
        let mut new = 0usize;
        let mut finite_new = 0usize;
        for r in results { for (re, im, l, rr, fl) in r {
            new += 1; if re.is_finite() && im.is_finite() { finite_new += 1; }
            pool.re.push(re); pool.im.push(im); pool.l.push(l); pool.r.push(rr); pool.ln0.push(fl);
        } }
        cum_finite += finite_new;
        for (pn, pv, pw) in &probes { if *pn == n {
            let kk = key(*pv);
            let present = seen[(kk % SHARDS as u128) as usize].lock().unwrap().contains_key(&kk);
            // find representative with same key
            let mut rep = String::from("-");
            for id in 0..pool.re.len() { if key(C { re: pool.re[id], im: pool.im[id] }) == kk { rep.clear(); word(&pool, id as u32, &mut rep); break; } }
            println!("PROBE n={} {} present={} rep={} val={:e},{:e}", n, pw, present, rep, pv.re, pv.im);
        } }
        pool.level.push(pool.re.len());
        println!("LEVEL n={} K={} new={} finite_new={} cum_finite={} stored={} t={:.1}s", n, 2 * n - 1, new, finite_new, cum_finite, store, started.elapsed().as_secs_f64());
        std::io::stdout().flush().unwrap();
        let mut cs = cands.lock().unwrap();
        for &(k, nn, a, b, fl) in cs.iter() {
            let mut w = String::new();
            word(&pool, a, &mut w); word(&pool, b, &mut w); w.push('E');
            println!("CAND\t{}\t{}\t{}\t{}", targets[k].id, 2 * nn - 1, if fl { 1 } else { 0 }, w);
        }
        cs.clear();
        std::io::stdout().flush().unwrap();
    }
    drop(seen);
    // MITM=1: invert the last gate. eml(a, b) = t  <=>  ln_lower(b) = exp(a) - t, so for
    // each stored a the needed b is exp(exp(a) - t), valid when Im(exp(a) - t) is in
    // [-pi, pi). b is looked up among all stored values by a coarse key (and the
    // adjacent buckets, plus the bucket on the other side of the 1e-12 cut); every
    // hit is re-evaluated and must land within MITM_TOL of t.
    if matches!(std::env::var("MITM").as_deref(), Ok("1")) {
        assert_coarse_boundary();
        let tiny = tiny_bucket();
        let n = pool.re.len();
        let mut table: Vec<(i64, i64, u32)> = (0..n).filter(|&i| pool.re[i].is_finite() && pool.im[i].is_finite())
            .map(|i| (coarse(pool.re[i]), coarse(pool.im[i]), i as u32)).collect();
        table.sort_unstable();
        let mut val00: Vec<(f64, f64, u32)> = Vec::new();
        for &(kr, ki, id) in &table {
            if kr == 0 && ki == 0 {
                let i = id as usize;
                val00.push((pool.re[i], pool.im[i], id));
            }
        }
        val00.sort_unstable_by(|a, b| a.0.total_cmp(&b.0).then(a.1.total_cmp(&b.1)).then(a.2.cmp(&b.2)));
        let mut table_index: FxHashMap<(i64, i64), u32> = FxHashMap::with_capacity_and_hasher(table.len() / 2, Default::default());
        let mut prev_key = (i64::MIN, i64::MIN);
        for (idx, e) in table.iter().enumerate() {
            let k = (e.0, e.1);
            if idx == 0 || k != prev_key {
                prev_key = k;
                table_index.insert(k, idx as u32);
            }
        }
        let mut k_of: Vec<u16> = vec![0; n];
        for leaves in 1..pool.level.len().saturating_sub(1) {
            let kv = (2 * leaves - 1) as u16;
            for i in pool.level[leaves]..pool.level[leaves + 1] { k_of[i] = kv; }
        }
        println!("MITM table {} values ({} buckets, bucket00={}), t={:.1}s", table.len(), table_index.len(), val00.len(), started.elapsed().as_secs_f64());
        std::io::stdout().flush().unwrap();
        let hits: Mutex<Vec<(usize, usize, u32, u32, bool)>> = Mutex::new(Vec::new());
        let next = AtomicUsize::new(0);
        let done_a = AtomicUsize::new(0);
        let kmax: usize = std::env::var("MITM_KMAX").map(|v| v.parse().unwrap()).unwrap_or(99);
        let cap: usize = std::env::var("MITM_CAP").map(|v| v.parse().unwrap()).unwrap_or(300);
        let tolerance: f64 = std::env::var("MITM_TOL").map(|v| v.parse().unwrap()).unwrap_or(1e-11);
        let stride = kmax + 1;
        let hit_counts: Vec<AtomicUsize> = (0..targets.len() * stride).map(|_| AtomicUsize::new(0)).collect();
        let t_kmaxs: Vec<usize> = targets.iter().map(|t| if t.kmax > 0 { kmax.min(t.kmax as usize) } else { kmax }).collect();
        let max_t_kmax = t_kmaxs.iter().copied().max().unwrap_or(kmax);
        let out_mu = Mutex::new(());
        std::thread::scope(|sc| {
            for _ in 0..threads {
                let (pool, table, table_index, val00, k_of, targets, t_kmaxs, hits, hit_counts, next, done_a, out_mu, cap, stride, tolerance, tiny) =
                    (&pool, &table, &table_index, &val00, &k_of, &targets, &t_kmaxs, &hits, &hit_counts, &next, &done_a, &out_mu, cap, stride, tolerance, tiny);
                sc.spawn(move || loop {
                    let st = next.fetch_add(4096, Ordering::Relaxed);
                    if st >= n { break; }
                    let end = (st + 4096).min(n);
                    for a in st..end {
                        let av = C { re: pool.re[a], im: pool.im[a] };
                        if av.re == f64::INFINITY || av.re.is_nan() || !av.im.is_finite() || exp_underflows(av) || (av.re.is_finite() && av.re.exp() == f64::INFINITY) { continue; }
                        if strict && (pool.ln0[a] || !av.re.is_finite()) { continue; }
                        let ka = k_of[a] as usize;
                        if ka + 2 > max_t_kmax { continue; }
                        let ea = cexp(av);
                        for (ti, t) in targets.iter().enumerate() {
                            let tkmax = t_kmaxs[ti];
                            if ka + 2 > tkmax { continue; }
                            let w = C { re: ea.re - t.re, im: ea.im - t.im };
                            if !(w.im >= -PI - 1e-12 && w.im < PI + 1e-12) || !w.re.is_finite() || w.re > 709.0 || w.re < -700.0 { continue; }
                            let bv = cexp(w);
                            let snap = |x: f64, s: f64| if x.abs() <= 1e-13 * s { 0.0 } else { x };
                            let scale = bv.re.abs().max(bv.im.abs());
                            let tries = [bv, C { re: snap(bv.re, scale), im: snap(bv.im, scale) }];
                            let tol = tolerance * t.re.abs().max(t.im.abs()).max(1.0);
                            let check_b = |b: usize| {
                                if strict && pool.ln0[b] { return; }
                                let k = ka + k_of[b] as usize + 1;
                                if k > tkmax { return; }
                                let slot = ti * stride + k;
                                if hit_counts[slot].load(Ordering::Relaxed) >= cap { return; }
                                let lb = clog(C { re: pool.re[b], im: pool.im[b] });
                                let vr = cancelled(ea.re - lb.re, ea.re, lb.re);
                                let vi = cancelled(ea.im - lb.im, ea.im, lb.im);
                                if !((vr - t.re).abs() <= tol && (vi - t.im).abs() <= tol) { return; }
                                // No "best so far" filter: an impostor found early must not
                                // hide a genuine longer word. Keep up to MITM_CAP per (target, k).
                                if hit_counts[slot].fetch_add(1, Ordering::Relaxed) < cap {
                                    hits.lock().unwrap().push((ti, k, a as u32, b as u32, pool.ln0[a] || pool.ln0[b] || (pool.re[b] == 0.0 && pool.im[b] == 0.0)));
                                }
                            };
                            for (ti2, bq) in tries.iter().enumerate() {
                                if ti2 == 1 && bq.re == bv.re && bq.im == bv.im { continue; }
                                let pr = probes_for(bq.re, tiny);
                                let pi = probes_for(bq.im, tiny);
                                for ir in 0..pr.n as usize { for ii in 0..pi.n as usize {
                                    let (qr, qi) = (pr.k[ir], pi.k[ii]);
                                    if qr == 0 && qi == 0 {
                                        if bq.re.is_finite() && bq.im.is_finite() {
                                            let sc00 = bq.re.abs().max(bq.im.abs());
                                            let rad = if sc00 < 1e-16 { 1e-3 * sc00 } else { (1e-3 * sc00).max(1e-17) };
                                            let lo = val00.partition_point(|e| e.0 < bq.re - rad);
                                            let hi = val00.partition_point(|e| e.0 <= bq.re + rad);
                                            for e in &val00[lo..hi] {
                                                if (e.1 - bq.im).abs() > rad { continue; }
                                                check_b(e.2 as usize);
                                            }
                                        }
                                        continue;
                                    }
                                    let Some(&lo) = table_index.get(&(qr, qi)) else { continue; };
                                    let mut j = lo as usize;
                                    while j < table.len() && table[j].0 == qr && table[j].1 == qi {
                                        let b = table[j].2 as usize; j += 1;
                                        check_b(b);
                                    }
                                } }
                            }
                        }
                    }
                    let prev = done_a.fetch_add(end - st, Ordering::Relaxed);
                    let cur = prev + (end - st);
                    if cur / 5_000_000 > prev / 5_000_000 {
                        let _g = out_mu.lock().unwrap();
                        println!("MITM progress {}/{} ({:.1}%) t={:.1}s", cur, n, 100.0 * cur as f64 / n as f64, started.elapsed().as_secs_f64());
                        let _ = std::io::stdout().flush();
                    }
                });
            }
        });
        let mut hs = hits.into_inner().unwrap();
        hs.sort_by_key(|h| (h.0, h.1));
        for &(ti, k, a, b, fl) in hs.iter() {
            let mut w = String::new(); word(&pool, a, &mut w); word(&pool, b, &mut w); w.push('E');
            println!("CAND\t{}\t{}\t{}\t{}", targets[ti].id, k, if fl { 1 } else { 0 }, w);
        }
        println!("MITM done t={:.1}s", started.elapsed().as_secs_f64());
    }
    let spine_on = selftest || matches!(std::env::var("SPINE").as_deref(), Ok("1"));
    if spine_on {
        let bests = run_spine(&pool, &targets, strict, threads, started);
        if let Some(strict_s) = selftest_strict {
            let expect: &[(&str, usize)] = if strict_s == "1" {
                &[("-3", 35), ("-1ipi", 47)]
            } else {
                &[("-2", 25), ("-3", 35), ("-1ipi", 45)]
            };
            let mut ok = true;
            for &(id, kexp) in expect {
                match bests.iter().find(|b| b.0 == id) {
                    Some((_, k, fl, w)) if *k <= kexp => println!("SELFTEST {id} best={k} ln0={fl} expect<={kexp} PASS {w}"),
                    Some((_, k, _, _)) => { println!("SELFTEST {id} best={k} expect<={kexp} FAIL"); ok = false; }
                    None => { println!("SELFTEST {id} best=none expect<={kexp} FAIL"); ok = false; }
                }
            }
            println!("{}", if ok { "SELFTEST ALL PASS" } else { "SELFTEST ALL FAIL" });
            if !ok { std::process::exit(1); }
        }
    }
}
