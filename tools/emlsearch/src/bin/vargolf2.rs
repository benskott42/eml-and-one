// 2-Variable {1, x, y, E} EML circuit searcher (Binary-Operator Golf).
//
// Evaluates every candidate tree simultaneously at 4 fixed complex test pairs (x_i, y_i)
// using the exact lower-cut complex eml semantics from tools/emlsearch/src/main.rs,
// deduplicates by a 128-bit multi-point coarse fingerprint, and runs:
//   1. Bottom-up level enumeration over alphabet {1, x, y, E}
//   2. Multi-point MITM last-gate inversion eml(a(x,y), b(x,y)) = U(x,y) across all base
//      targets AND exact wrapper-inverted sub-targets.
//
// Usage:
//   vargolf2 <max_leaves> <strict:0|1> [store_leaves]
//   vargolf2 eval <word>
//
// Env:
//   SLOTS      (default 2)
//   KEY_SHIFT  (default 20)
//   MITM       (default 1)
//   MITM_KMAX  (default 55)
//   MITM_TOL   (default 1e-9)
//   MITM_CAP   (default 4, per target per K)
//   PTS_MODE   (rhp | wide | nearreal, default rhp)

use std::collections::HashMap;
use std::f64::consts::{E, LN_2, PI};
use std::hash::{BuildHasherDefault, Hasher};
use std::io::Write;
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::sync::Mutex;

const NP: usize = 4;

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

#[inline]
fn c(re: f64, im: f64) -> C { C { re, im } }
#[inline]
fn cadd(a: C, b: C) -> C { c(a.re + b.re, a.im + b.im) }
#[inline]
fn csub(a: C, b: C) -> C { c(a.re - b.re, a.im - b.im) }
#[inline]
fn cneg(a: C) -> C { c(-a.re, -a.im) }
#[inline]
fn cmul(a: C, b: C) -> C { c(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re) }
#[inline]
fn cdiv(a: C, b: C) -> C {
    let d = b.re * b.re + b.im * b.im;
    if !(d > 0.0) || !d.is_finite() { return c(f64::NAN, f64::NAN); }
    c((a.re * b.re + a.im * b.im) / d, (a.im * b.re - a.re * b.im) / d)
}
#[inline]
fn cfinite(z: C) -> bool { z.re.is_finite() && z.im.is_finite() }

#[inline]
fn js_round(x: f64) -> f64 { (x + 0.5).floor() }
#[inline]
fn is_neg_zero(x: f64) -> bool { x == 0.0 && x.is_sign_negative() }

fn reduced_trig(im: f64) -> C {
    if !im.is_finite() { return c(f64::NAN, f64::NAN); }
    let quarter = PI / 2.0;
    let steps = js_round(im / quarter);
    let delta = im - steps * quarter;
    let sine = if delta == 0.0 { 0.0 } else { delta.sin() };
    let cosine = if delta == 0.0 { 1.0 } else { delta.cos() };
    let axis = (steps.rem_euclid(4.0) as i32) & 3;
    match axis {
        0 => c(cosine, sine),
        1 => c(-sine, cosine),
        2 => c(-cosine, -sine),
        _ => c(sine, -cosine),
    }
}
fn cis(im: f64, mag: f64) -> C {
    let t = reduced_trig(im);
    if mag == f64::INFINITY {
        let f = |p: f64| if p == 0.0 { 0.0 } else if p > 0.0 { f64::INFINITY } else { f64::NEG_INFINITY };
        return c(f(t.re), f(t.im));
    }
    c(mag * t.re, mag * t.im)
}
#[inline]
fn signed_zero(p: f64) -> f64 { if p < 0.0 || is_neg_zero(p) { -0.0 } else { 0.0 } }
fn underflow_cis(im: f64) -> C { let t = reduced_trig(im); c(signed_zero(t.re), signed_zero(t.im)) }
fn cexp(z: C) -> C {
    if z.re == f64::NEG_INFINITY && z.im.is_finite() { return underflow_cis(z.im); }
    if z.re == f64::INFINITY && z.im.is_finite() { return cis(z.im, f64::INFINITY); }
    if !z.re.is_finite() || !z.im.is_finite() { return c(f64::NAN, f64::NAN); }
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
        if is_neg_zero(z.re) { return c(f64::NEG_INFINITY, -PI); }
        return c(f64::NEG_INFINITY, if is_neg_zero(z.im) { -0.0 } else { 0.0 });
    }
    let arg = if z.re < 0.0 && z.im == 0.0 { -PI } else { z.im.atan2(z.re) };
    let re = log_mag(z.re, z.im);
    if re.is_nan() || arg.is_nan() { return c(f64::NAN, f64::NAN); }
    c(re, arg)
}
fn csqrt(z: C) -> C { cexp(cmul(c(0.5, 0.0), clog(z))) }
#[inline]
fn unit_ulp(s: f64) -> f64 {
    let ax = s.abs();
    if !(ax > 0.0) || !ax.is_finite() { 0.0 } else { 2f64.powi(ax.log2().floor() as i32 - 52) }
}
#[inline]
fn cancelled(diff: f64, l: f64, r: f64) -> f64 {
    if diff == 0.0 || !diff.is_finite() { return diff; }
    let scale = l.abs().max(r.abs());
    if scale > 0.0 && diff.abs() <= 2.0 * unit_ulp(scale) { 0.0 } else { diff }
}
#[inline]
fn eml(x: C, y: C) -> C {
    let a = cexp(x);
    let b = clog(y);
    let re = cancelled(a.re - b.re, a.re, b.re);
    let im = cancelled(a.im - b.im, a.im, b.im);
    if re.is_nan() || im.is_nan() { c(f64::NAN, f64::NAN) } else { c(re, im) }
}
#[inline]
fn exp_underflows(a: C) -> bool {
    if !a.re.is_finite() || !a.im.is_finite() { return false; }
    if a.re == 0.0 && a.im == 0.0 { return false; }
    let m = a.re.exp();
    m == 0.0 || m < 2f64.powi(-1022)
}
#[inline]
fn exp_bad(a: C) -> bool {
    a.re == f64::INFINITY || a.re.is_nan() || !a.im.is_finite()
        || (a.re.is_finite() && a.re < -24.0)
        || exp_underflows(a)
        || (a.re.is_finite() && a.re.exp() == f64::INFINITY)
}

static SHIFT: AtomicU32 = AtomicU32::new(20);
#[inline]
fn part_key(x: f64) -> u64 {
    let sh = SHIFT.load(Ordering::Relaxed);
    if x == 0.0 { return 1; }
    if x == f64::INFINITY { return 3; }
    if x == f64::NEG_INFINITY { return 4; }
    if sh == 0 { return x.to_bits(); }
    let b = x.to_bits();
    let rounded = b.wrapping_add(1u64 << (sh - 1)) >> sh;
    rounded | (1u64 << 63)
}
#[inline]
fn fp128(vals: &[C; NP]) -> u128 {
    let mut h1: u64 = 0xcbf29ce484222325;
    let mut h2: u64 = 0x84222325cbf29ce4;
    for v in vals {
        let kr = part_key(v.re);
        let ki = part_key(v.im);
        h1 = (h1.rotate_left(7) ^ kr).wrapping_mul(0x517cc1b727220a95);
        h1 = (h1.rotate_left(7) ^ ki).wrapping_mul(0x517cc1b727220a95);
        h2 = (h2.rotate_left(11) ^ ki).wrapping_mul(0x9e3779b97f4a7c15);
        h2 = (h2.rotate_left(11) ^ kr).wrapping_mul(0x9e3779b97f4a7c15);
    }
    ((h1 as u128) << 64) | (h2 as u128)
}

#[inline]
fn coarse_bits(x: f64) -> i64 {
    if x == 0.0 { return 0; }
    if !x.is_finite() { return if x.is_sign_positive() { i64::MAX - 1 } else { i64::MIN + 1 }; }
    let b = (x.abs().to_bits() >> 22) as i64;
    if x.is_sign_negative() { -b } else { b }
}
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

#[derive(Clone, Copy)]
struct NodeMeta {
    l: u32,
    r: u32, // if l == u32::MAX: 0='1', 1='x', 2='y'
    var_mask: u8, // bit 0 = uses x, bit 1 = uses y
    ln0: bool,
}

struct Pool {
    vals: Vec<[C; NP]>,
    meta: Vec<NodeMeta>,
    level: Vec<usize>,
}

fn word(p: &Pool, id: u32, out: &mut String) {
    let mut st: Vec<(u32, bool)> = vec![(id, false)];
    while let Some((n, seen)) = st.pop() {
        let m = p.meta[n as usize];
        if m.l == u32::MAX {
            out.push(match m.r { 0 => '1', 1 => 'x', _ => 'y' });
            continue;
        }
        if !seen {
            st.push((n, true));
            st.push((m.r, false));
            st.push((m.l, false));
        } else {
            out.push('E');
        }
    }
}

fn eval_word_at(w: &str, x: C, y: C) -> Option<(C, bool)> {
    let mut st: Vec<(C, bool)> = Vec::new();
    for ch in w.chars() {
        match ch {
            '1' => st.push((c(1.0, 0.0), false)),
            'x' => st.push((x, false)),
            'y' => st.push((y, false)),
            'E' => {
                let (b, bl) = st.pop()?;
                let (a, al) = st.pop()?;
                if exp_bad(a) { return None; }
                let v = eml(a, b);
                if v.re.is_nan() || v.im.is_nan() { return None; }
                let fl = al || bl || (b.re == 0.0 && b.im == 0.0);
                if !cfinite(v) && !fl { return None; }
                st.push((v, fl));
            }
            _ => return None,
        }
    }
    if st.len() != 1 { return None; }
    st.pop()
}

#[inline]
fn close_c(a: C, b: C, tol: f64) -> bool {
    if !cfinite(a) || !cfinite(b) { return false; }
    let sc = b.re.abs().max(b.im.abs()).max(1.0);
    let t = tol * sc;
    (a.re - b.re).abs() <= t && (a.im - b.im).abs() <= t
}

#[inline]
fn close_vec(a: &[C; NP], b: &[C; NP], tol: f64) -> bool {
    for i in 0..NP {
        if !close_c(a[i], b[i], tol) { return false; }
    }
    true
}

struct BaseTarget {
    name: &'static str,
    f: fn(C, C) -> C,
    kmax: usize,
}

fn base_targets() -> Vec<BaseTarget> {
    vec![
        // Core records.ts / best-known.json binary operators
        BaseTarget { name: "sub", f: csub, kmax: 15 },
        BaseTarget { name: "mul", f: cmul, kmax: 21 },
        BaseTarget { name: "div", f: cdiv, kmax: 21 },
        BaseTarget { name: "add", f: cadd, kmax: 23 },
        BaseTarget { name: "pow", f: |x, y| cexp(cmul(y, clog(x))), kmax: 29 },
        BaseTarget { name: "log_y_x", f: |x, y| cdiv(clog(x), clog(y)), kmax: 33 },
        BaseTarget { name: "avg", f: |x, y| cmul(c(0.5, 0.0), cadd(x, y)), kmax: 63 },
        BaseTarget { name: "hypot", f: |x, y| csqrt(cadd(cmul(x, x), cmul(y, y))), kmax: 65 },
        // Key stepping stones & classic binary operations
        BaseTarget { name: "x2_p_y2", f: |x, y| cadd(cmul(x, x), cmul(y, y)), kmax: 55 },
        BaseTarget { name: "x2_m_y2", f: |x, y| csub(cmul(x, x), cmul(y, y)), kmax: 55 },
        BaseTarget { name: "inv_xpy", f: |x, y| cdiv(c(1.0, 0.0), cadd(x, y)), kmax: 45 },
        BaseTarget { name: "inv_xmy", f: |x, y| cdiv(c(1.0, 0.0), csub(x, y)), kmax: 45 },
        BaseTarget { name: "x_div_xpy", f: |x, y| cdiv(x, cadd(x, y)), kmax: 45 },
        BaseTarget { name: "x_div_xmy", f: |x, y| cdiv(x, csub(x, y)), kmax: 45 },
        BaseTarget { name: "xmy_div_xpy", f: |x, y| cdiv(csub(x, y), cadd(x, y)), kmax: 55 },
        BaseTarget { name: "xpy_div_xmy", f: |x, y| cdiv(cadd(x, y), csub(x, y)), kmax: 55 },
        BaseTarget { name: "logsumexp", f: |x, y| clog(cadd(cexp(x), cexp(y))), kmax: 45 },
        BaseTarget { name: "ex_p_ey", f: |x, y| cadd(cexp(x), cexp(y)), kmax: 39 },
        BaseTarget { name: "ex_m_ey", f: |x, y| csub(cexp(x), cexp(y)), kmax: 35 },
        BaseTarget { name: "exp_xpy", f: |x, y| cexp(cadd(x, y)), kmax: 29 },
        BaseTarget { name: "exp_xmy", f: |x, y| cexp(csub(x, y)), kmax: 25 },
        BaseTarget { name: "ln_xpy", f: |x, y| clog(cadd(x, y)), kmax: 35 },
        BaseTarget { name: "ln_xmy", f: |x, y| clog(csub(x, y)), kmax: 29 },
        BaseTarget { name: "xy_p_1", f: |x, y| cadd(cmul(x, y), c(1.0, 0.0)), kmax: 45 },
        BaseTarget { name: "xy_m_1", f: |x, y| csub(cmul(x, y), c(1.0, 0.0)), kmax: 39 },
        BaseTarget { name: "x_div_y_p1", f: |x, y| cadd(cdiv(x, y), c(1.0, 0.0)), kmax: 45 },
        BaseTarget { name: "x_div_y_m1", f: |x, y| csub(cdiv(x, y), c(1.0, 0.0)), kmax: 39 },
        BaseTarget { name: "two_xpy", f: |x, y| cmul(c(2.0, 0.0), cadd(x, y)), kmax: 45 },
        BaseTarget { name: "geom_mean", f: |x, y| csqrt(cmul(x, y)), kmax: 55 },
        BaseTarget { name: "harm_mean", f: |x, y| cdiv(cmul(c(2.0, 0.0), cmul(x, y)), cadd(x, y)), kmax: 55 },
        BaseTarget { name: "x_root_y", f: |x, y| cexp(cdiv(clog(x), y)), kmax: 45 },
        BaseTarget { name: "xy_div_xpy", f: |x, y| cdiv(cmul(x, y), cadd(x, y)), kmax: 45 },
    ]
}

struct Wrapper {
    label: &'static str,
    prefix: &'static str,
    suffix: &'static str,
    delta: usize,
    ln0: bool,
    invert: fn(C, C, C) -> Option<C>,
}

fn wrappers(strict: bool) -> Vec<Wrapper> {
    let mut w = vec![
        Wrapper { label: "id", prefix: "", suffix: "", delta: 0, ln0: false, invert: |t, _, _| Some(t) },
        Wrapper {
            label: "exp", prefix: "", suffix: "1E", delta: 2, ln0: false,
            invert: |t, _, _| {
                if t.re == 0.0 && t.im == 0.0 { return None; }
                let u = clog(t);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "eMinusLn", prefix: "1", suffix: "E", delta: 2, ln0: false,
            invert: |t, _, _| {
                let d = csub(c(E, 0.0), t);
                if d.im >= -PI && d.im < PI && d.re > -300.0 && d.re < 300.0 {
                    let u = cexp(d);
                    if cfinite(u) { Some(u) } else { None }
                } else { None }
            },
        },
        Wrapper {
            label: "eml_x_U", prefix: "x", suffix: "E", delta: 2, ln0: false,
            invert: |t, x, _| {
                let d = csub(cexp(x), t);
                if d.im >= -PI && d.im < PI && d.re > -300.0 && d.re < 300.0 {
                    let u = cexp(d);
                    if cfinite(u) { Some(u) } else { None }
                } else { None }
            },
        },
        Wrapper {
            label: "eml_y_U", prefix: "y", suffix: "E", delta: 2, ln0: false,
            invert: |t, _, y| {
                let d = csub(cexp(y), t);
                if d.im >= -PI && d.im < PI && d.re > -300.0 && d.re < 300.0 {
                    let u = cexp(d);
                    if cfinite(u) { Some(u) } else { None }
                } else { None }
            },
        },
        Wrapper {
            label: "eml_U_x", prefix: "", suffix: "xE", delta: 2, ln0: false,
            invert: |t, x, _| {
                let s = cadd(t, clog(x));
                if s.re == 0.0 && s.im == 0.0 { return None; }
                let u = clog(s);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "eml_U_y", prefix: "", suffix: "yE", delta: 2, ln0: false,
            invert: |t, _, y| {
                let s = cadd(t, clog(y));
                if s.re == 0.0 && s.im == 0.0 { return None; }
                let u = clog(s);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "expMinus1", prefix: "", suffix: "11EE", delta: 4, ln0: false,
            invert: |t, _, _| {
                let s = cadd(t, c(1.0, 0.0));
                if s.re == 0.0 && s.im == 0.0 { return None; }
                let u = clog(s);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "eMinus", prefix: "1", suffix: "1EE", delta: 4, ln0: false,
            invert: |t, _, _| {
                let u = csub(c(E, 0.0), t);
                if u.im >= -PI && u.im < PI && cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "eeDivU", prefix: "1", suffix: "E1E", delta: 4, ln0: false,
            invert: |t, _, _| {
                let u = cdiv(c(E.exp(), 0.0), t);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "ln", prefix: "11", suffix: "E1EE", delta: 6, ln0: false,
            invert: |t, _, _| {
                if t.im >= -PI && t.im < PI && t.re > -300.0 && t.re < 300.0 {
                    let u = cexp(t);
                    if cfinite(u) { Some(u) } else { None }
                } else { None }
            },
        },
        Wrapper {
            label: "dec", prefix: "11", suffix: "E1EE11EE", delta: 10, ln0: false,
            invert: |t, _, _| {
                let u = cadd(t, c(1.0, 0.0));
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "oneMinus", prefix: "111E1EE", suffix: "1EE", delta: 10, ln0: false,
            invert: |t, _, _| {
                let u = csub(c(1.0, 0.0), t);
                if u.im >= -PI && u.im < PI && cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "xMulU", prefix: "1111xEE1EE", suffix: "E1EE1E", delta: 16, ln0: false,
            invert: |t, x, _| {
                let u = cdiv(t, x);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "yMulU", prefix: "1111yEE1EE", suffix: "E1EE1E", delta: 16, ln0: false,
            invert: |t, _, y| {
                let u = cdiv(t, y);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "xDivU", prefix: "111", suffix: "EE1EE1xE1EE1E", delta: 16, ln0: false,
            invert: |t, x, _| {
                let u = cdiv(x, t);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "uDivX", prefix: "111xEE1EE1", suffix: "E1EE1E", delta: 16, ln0: false,
            invert: |t, x, _| {
                let u = cmul(t, x);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "mobiusSub", prefix: "111E1", suffix: "E1E1EEE1E", delta: 14, ln0: false,
            invert: |t, _, _| {
                let u = cdiv(t, csub(t, c(1.0, 0.0)));
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "mobiusOneMinus", prefix: "11", suffix: "E11E1E1EEE1E", delta: 14, ln0: false,
            invert: |t, _, _| {
                let u = cdiv(t, cadd(c(1.0, 0.0), t));
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "mobiusHalf", prefix: "111E1", suffix: "E11E1E1EE1EEE1E", delta: 20, ln0: false,
            invert: |t, _, _| {
                let u = cdiv(t, csub(cmul(c(2.0, 0.0), t), c(1.0, 0.0)));
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "mobiusNeg", prefix: "11", suffix: "E11E1E1EEE11EE", delta: 16, ln0: false,
            invert: |t, _, _| {
                let u = cdiv(cadd(t, c(1.0, 0.0)), cadd(t, c(2.0, 0.0)));
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "half_strict", prefix: "111111111EEE1EE11EE1EEEE1EE1", suffix: "E1EE1E", delta: 34, ln0: false,
            invert: |t, _, _| {
                let u = cmul(c(2.0, 0.0), t);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "sqrt_strict", prefix: "111111111EEE1EE11EE1EEEE1EE111", suffix: "E1EEE1EE1E1E", delta: 42, ln0: false,
            invert: |t, _, _| {
                let u = cmul(t, t);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "invStrict", prefix: "111", suffix: "EE1EE11E1EE1E", delta: 16, ln0: false,
            invert: |t, _, _| {
                let u = cdiv(c(1.0, 0.0), t);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "negStrict", prefix: "111", suffix: "1EEE1EE11E1EE", delta: 16, ln0: false,
            invert: |t, _, _| {
                let u = cneg(t);
                if u.im >= -PI && u.im < PI && cfinite(u) { Some(u) } else { None }
            },
        },
    ];
    if !strict {
        w.push(Wrapper {
            label: "inv", prefix: "11111E1EEEE", suffix: "E1E", delta: 14, ln0: true,
            invert: |t, _, _| {
                let u = cdiv(c(1.0, 0.0), t);
                if cfinite(u) { Some(u) } else { None }
            },
        });
        w.push(Wrapper {
            label: "neg", prefix: "11111E1EEEE", suffix: "1EE", delta: 14, ln0: true,
            invert: |t, _, _| {
                let u = cneg(t);
                if u.im >= -PI && u.im < PI && cfinite(u) { Some(u) } else { None }
            },
        });
        w.push(Wrapper {
            label: "softplus_ln0", prefix: "11", suffix: "11111E1EEEE11EE1EEE1EE", delta: 24, ln0: true,
            invert: |t, _, _| {
                let s = csub(cexp(t), c(1.0, 0.0));
                if s.re == 0.0 && s.im == 0.0 { return None; }
                let u = clog(s);
                if cfinite(u) { Some(u) } else { None }
            },
        });
    }
    w
}

struct SubTarget {
    base_name: &'static str,
    wrap_label: &'static str,
    prefix: &'static str,
    suffix: &'static str,
    delta: usize,
    wrap_ln0: bool,
    kmax_inner: usize,
    vals: [C; NP],
}

fn test_pairs(mode: &str) -> [(C, C); NP] {
    match mode {
        "wide" => [
            (c(0.73, 0.41), c(0.51, -0.37)),
            (c(-0.62, 0.89), c(1.13, 0.27)),
            (c(1.37, -0.53), c(-0.44, -0.71)),
            (c(-0.31, -0.64), c(-0.83, 0.49)),
        ],
        "nearreal" => [
            (c(0.73, 0.011), c(1.19, -0.013)),
            (c(1.41, -0.007), c(0.61, 0.017)),
            (c(2.17, 0.009), c(1.53, 0.005)),
            (c(-0.57, 0.013), c(0.89, -0.009)),
        ],
        _ => [
            (c(0.73, 0.41), c(1.19, -0.29)),
            (c(1.31, -0.37), c(0.67, 0.47)),
            (c(0.47, -0.59), c(1.43, 0.31)),
            (c(1.63, 0.23), c(0.83, -0.53)),
        ],
    }
}

fn env_usize(name: &str, def: usize) -> usize {
    std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(def)
}
fn env_f64(name: &str, def: f64) -> f64 {
    std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(def)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 3 && args[1] == "eval" {
        let w = &args[2];
        let mode = std::env::var("PTS_MODE").unwrap_or_else(|_| "rhp".to_string());
        let pts = test_pairs(&mode);
        for (i, &(x, y)) in pts.iter().enumerate() {
            match eval_word_at(w, x, y) {
                Some((v, fl)) => println!("p{}: ({:.12}, {:.12}) ln0={}", i, v.re, v.im, fl),
                None => println!("p{}: INVALID", i),
            }
        }
        return;
    }

    let max_leaves: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(8);
    let strict: bool = args.get(2).map(|s| s == "1").unwrap_or(false);
    let store_leaves: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(max_leaves);

    let slots = env_usize("SLOTS", 2);
    SHIFT.store(env_usize("KEY_SHIFT", 20) as u32, Ordering::Relaxed);
    let run_mitm = env_usize("MITM", 1) != 0;
    let mitm_kmax_global = env_usize("MITM_KMAX", 55);
    let mitm_tol = env_f64("MITM_TOL", 1e-9);
    let mitm_cap = env_usize("MITM_CAP", 4);
    let mode = std::env::var("PTS_MODE").unwrap_or_else(|_| "rhp".to_string());

    let pts = test_pairs(&mode);
    let bases = base_targets();
    let wraps = wrappers(strict);

    let mut sub_targets: Vec<SubTarget> = Vec::new();
    for bt in &bases {
        let mut tvals = [c(0.0, 0.0); NP];
        let mut ok_base = true;
        for i in 0..NP {
            let v = (bt.f)(pts[i].0, pts[i].1);
            if !cfinite(v) { ok_base = false; break; }
            tvals[i] = v;
        }
        if !ok_base { continue; }
        let eff_kmax = bt.kmax.min(mitm_kmax_global);
        for wr in &wraps {
            if eff_kmax <= wr.delta + 2 { continue; }
            let mut uvals = [c(0.0, 0.0); NP];
            let mut ok = true;
            for i in 0..NP {
                match (wr.invert)(tvals[i], pts[i].0, pts[i].1) {
                    Some(u) if cfinite(u) => uvals[i] = u,
                    _ => { ok = false; break; }
                }
            }
            if !ok { continue; }
            sub_targets.push(SubTarget {
                base_name: bt.name,
                wrap_label: wr.label,
                prefix: wr.prefix,
                suffix: wr.suffix,
                delta: wr.delta,
                wrap_ln0: wr.ln0,
                kmax_inner: eff_kmax - wr.delta,
                vals: uvals,
            });
        }
    }

    eprintln!(
        "vargolf2: max_leaves={} (K<={}) strict={} store={} mode={} bases={} sub_targets={} mitm_kmax={}",
        max_leaves, 2 * max_leaves - 1, strict, store_leaves, mode, bases.len(), sub_targets.len(), mitm_kmax_global
    );

    let mut pool = Pool {
        vals: Vec::new(),
        meta: Vec::new(),
        level: vec![0; max_leaves + 2],
    };
    let mut seen: FxHashMap<u128, u32> = FxHashMap::default();

    // Level 1: leaves '1', 'x', 'y'
    let v_one = [c(1.0, 0.0); NP];
    let v_x = [pts[0].0, pts[1].0, pts[2].0, pts[3].0];
    let v_y = [pts[0].1, pts[1].1, pts[2].1, pts[3].1];
    for (idx, (vals, mask)) in [(v_one, 0u8), (v_x, 1u8), (v_y, 2u8)].into_iter().enumerate() {
        seen.insert(fp128(&vals), 1);
        pool.vals.push(vals);
        pool.meta.push(NodeMeta { l: u32::MAX, r: idx as u32, var_mask: mask, ln0: false });
    }
    pool.level[1] = 0;
    pool.level[2] = pool.vals.len();

    let nthreads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let t0 = std::time::Instant::now();

    // Direct hits during bottom-up build
    let mut base_vals: Vec<(&'static str, [C; NP], usize)> = Vec::new();
    for bt in &bases {
        let mut tv = [c(0.0, 0.0); NP];
        let mut ok = true;
        for i in 0..NP {
            let v = (bt.f)(pts[i].0, pts[i].1);
            if !cfinite(v) { ok = false; break; }
            tv[i] = v;
        }
        if ok { base_vals.push((bt.name, tv, bt.kmax)); }
    }

    let mut hit_counts: HashMap<(&'static str, usize), usize> = HashMap::new();

    for n in 2..=max_leaves {
        let k = 2 * n - 1;
        let store_this = n <= store_leaves;
        let t_lvl = std::time::Instant::now();
        let mut pairs_todo: Vec<(usize, usize)> = Vec::new();
        for nl in 1..n {
            pairs_todo.push((nl, n - nl));
        }
        let next_idx = AtomicUsize::new(0);
        let pool_ref = &pool;
        let base_ref = &base_vals;

        // Parallel generation of candidate nodes per level
        let chunk_results: Vec<(Vec<([C; NP], NodeMeta, u128)>, Vec<(&'static str, usize, bool, u32, u32)>)> =
            std::thread::scope(|s| {
                let mut handles = Vec::new();
                for _ in 0..nthreads {
                    handles.push(s.spawn(|| {
                        let mut local_nodes: Vec<([C; NP], NodeMeta, u128)> = Vec::new();
                        let mut local_hits: Vec<(&'static str, usize, bool, u32, u32)> = Vec::new();
                        loop {
                            let pi = next_idx.fetch_add(1, Ordering::Relaxed);
                            if pi >= pairs_todo.len() { break; }
                            let (nl, nr) = pairs_todo[pi];
                            let l0 = pool_ref.level[nl];
                            let l1 = pool_ref.level[nl + 1];
                            let r0 = pool_ref.level[nr];
                            let r1 = pool_ref.level[nr + 1];
                            for li in l0..l1 {
                                let lv = &pool_ref.vals[li];
                                let lm = pool_ref.meta[li];
                                // Precompute exp(lv[i]) and check exp_bad once per left operand
                                let mut ex = [c(0.0, 0.0); NP];
                                let mut bad_l = false;
                                for p in 0..NP {
                                    if exp_bad(lv[p]) { bad_l = true; break; }
                                    ex[p] = cexp(lv[p]);
                                    if ex[p].re.is_nan() || ex[p].im.is_nan() { bad_l = true; break; }
                                }
                                if bad_l { continue; }
                                for ri in r0..r1 {
                                    let rv = &pool_ref.vals[ri];
                                    let rm = pool_ref.meta[ri];
                                    let mut out = [c(0.0, 0.0); NP];
                                    let mut ok = true;
                                    let mut used_ln0 = lm.ln0 || rm.ln0;
                                    for p in 0..NP {
                                        let r0z = rv[p].re == 0.0 && rv[p].im == 0.0;
                                        if r0z {
                                            if strict { ok = false; break; }
                                            used_ln0 = true;
                                        }
                                        let lb = clog(rv[p]);
                                        let re = cancelled(ex[p].re - lb.re, ex[p].re, lb.re);
                                        let im = cancelled(ex[p].im - lb.im, ex[p].im, lb.im);
                                        if re.is_nan() || im.is_nan() { ok = false; break; }
                                        let v = c(re, im);
                                        if !cfinite(v) && !r0z { ok = false; break; }
                                        out[p] = v;
                                    }
                                    if !ok { continue; }
                                    let vmask = lm.var_mask | rm.var_mask;
                                    // Check direct hits if uses both x and y
                                    if vmask == 3 && cfinite(out[0]) {
                                        for &(bname, ref bv, bkmax) in base_ref {
                                            if k <= bkmax && close_vec(&out, bv, mitm_tol) {
                                                local_hits.push((bname, k, used_ln0, li as u32, ri as u32));
                                            }
                                        }
                                    }
                                    if store_this {
                                        let fp = fp128(&out);
                                        local_nodes.push((
                                            out,
                                            NodeMeta { l: li as u32, r: ri as u32, var_mask: vmask, ln0: used_ln0 },
                                            fp,
                                        ));
                                    }
                                }
                            }
                        }
                        (local_nodes, local_hits)
                    }));
                }
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            });

        let mut added = 0usize;
        for (nodes, hits) in chunk_results {
            for (bname, hk, hln0, li, ri) in hits {
                let cnt = hit_counts.entry((bname, hk)).or_insert(0);
                if *cnt < mitm_cap {
                    *cnt += 1;
                    let mut w = String::new();
                    word(&pool, li, &mut w);
                    word(&pool, ri, &mut w);
                    w.push('E');
                    println!("HIT\t{}\tdirect\t{}\t{}\t{}", bname, hk, if hln0 { 1 } else { 0 }, w);
                }
            }
            for (vals, meta, fp) in nodes {
                let entry = seen.entry(fp).or_insert(0);
                if (*entry as usize) < slots {
                    *entry += 1;
                    pool.vals.push(vals);
                    pool.meta.push(meta);
                    added += 1;
                }
            }
        }
        pool.level[n + 1] = pool.vals.len();
        eprintln!(
            "level n={} (K={}): +{} nodes (total {}) in {:.2}s",
            n, k, added, pool.vals.len(), t_lvl.elapsed().as_secs_f64()
        );
    }

    drop(seen);
    if !run_mitm {
        eprintln!("done in {:.2}s", t0.elapsed().as_secs_f64());
        return;
    }

    // Build point-0 coarse bucket index for MITM right operand b
    let t_idx = std::time::Instant::now();
    let total = pool.vals.len();
    let mut node_k = vec![0u16; total];
    for n in 1..=store_leaves {
        let k = (2 * n - 1) as u16;
        for i in pool.level[n]..pool.level[n + 1] {
            node_k[i] = k;
        }
    }

    let mut buckets: FxHashMap<(i64, i64), Vec<u32>> = FxHashMap::default();
    let mut val00: Vec<(f64, f64, u32)> = Vec::new();
    for i in 0..total {
        let v0 = pool.vals[i][0];
        if !cfinite(v0) { continue; }
        let br = coarse(v0.re);
        let bi = coarse(v0.im);
        if br == 0 && bi == 0 {
            val00.push((v0.re, v0.im, i as u32));
        } else {
            buckets.entry((br, bi)).or_default().push(i as u32);
        }
    }
    val00.sort_by(|a, b| a.0.total_cmp(&b.0));
    eprintln!(
        "MITM index built: {} buckets, {} val00 in {:.2}s",
        buckets.len(), val00.len(), t_idx.elapsed().as_secs_f64()
    );

    // Precompute exp(a) for all stored pool nodes
    let t_mitm = std::time::Instant::now();
    let tiny = tiny_bucket();
    let next_st = AtomicUsize::new(0);
    let out_lock = Mutex::new(());
    let st_ref = &sub_targets;
    let pool_ref = &pool;
    let nk_ref = &node_k;
    let buck_ref = &buckets;
    let v00_ref = &val00;
    let stdout = std::io::stdout();

    std::thread::scope(|s| {
        let mut handles = Vec::new();
        for _ in 0..nthreads {
            handles.push(s.spawn(|| {
                let mut local_caps: HashMap<(&'static str, usize), usize> = HashMap::new();
                loop {
                    let si = next_st.fetch_add(1, Ordering::Relaxed);
                    if si >= st_ref.len() { break; }
                    let st = &st_ref[si];
                    let mut best_k_for_st = st.kmax_inner + 1;

                    // Enumerate left operand a in pool
                    for ai in 0..total {
                        let ka = nk_ref[ai] as usize;
                        if ka + 2 > st.kmax_inner { continue; }
                        let kb_max = st.kmax_inner - ka - 1;
                        let av = &pool_ref.vals[ai];
                        let am = pool_ref.meta[ai];

                        // Need b(p) = exp(exp(a(p)) - U(p)) with Im(exp(a(p)) - U(p)) in [-pi, pi)
                        let mut b_need = [c(0.0, 0.0); NP];
                        let mut ok = true;
                        for p in 0..NP {
                            if exp_bad(av[p]) { ok = false; break; }
                            let ea = cexp(av[p]);
                            if !cfinite(ea) { ok = false; break; }
                            let d = csub(ea, st.vals[p]);
                            if !cfinite(d) || d.im < -PI - 1e-7 || d.im > PI + 1e-7 || d.re > 300.0 || d.re < -300.0 {
                                ok = false; break;
                            }
                            let bn = cexp(d);
                            if !cfinite(bn) { ok = false; break; }
                            b_need[p] = bn;
                        }
                        if !ok { continue; }

                        let pr = probes_for(b_need[0].re, tiny);
                        let pi_ = probes_for(b_need[0].im, tiny);
                        for ir in 0..(pr.n as usize) {
                            for ii in 0..(pi_.n as usize) {
                                let br = pr.k[ir];
                                let bi = pi_.k[ii];
                                if br == 0 && bi == 0 {
                                    let tol0 = mitm_tol * b_need[0].re.abs().max(b_need[0].im.abs()).max(1.0);
                                    let lo = v00_ref.partition_point(|e| e.0 < b_need[0].re - tol0);
                                    for &(re, im, bi_id) in &v00_ref[lo..] {
                                        if re > b_need[0].re + tol0 { break; }
                                        if (im - b_need[0].im).abs() > tol0 { continue; }
                                        let kb = nk_ref[bi_id as usize] as usize;
                                        if kb > kb_max { continue; }
                                        let bm = pool_ref.meta[bi_id as usize];
                                        if (am.var_mask | bm.var_mask) != 3 && st.prefix.find('x').is_none() && st.prefix.find('y').is_none() && st.suffix.find('x').is_none() && st.suffix.find('y').is_none() {
                                            continue;
                                        }
                                        if !close_vec(&pool_ref.vals[bi_id as usize], &b_need, mitm_tol) { continue; }
                                        let k_tot = ka + kb + 1 + st.delta;
                                        if ka + kb + 1 > best_k_for_st + 2 { continue; }
                                        let cnt = local_caps.entry((st.base_name, k_tot)).or_insert(0);
                                        if *cnt >= mitm_cap { continue; }
                                        *cnt += 1;
                                        best_k_for_st = best_k_for_st.min(ka + kb + 1);
                                        let mut w = String::with_capacity(k_tot);
                                        w.push_str(st.prefix);
                                        word(pool_ref, ai as u32, &mut w);
                                        word(pool_ref, bi_id, &mut w);
                                        w.push('E');
                                        w.push_str(st.suffix);
                                        let used_ln0 = am.ln0 || bm.ln0 || st.wrap_ln0;
                                        let _g = out_lock.lock().unwrap();
                                        let mut h = stdout.lock();
                                        let _ = writeln!(h, "HIT\t{}\t{}\t{}\t{}\t{}", st.base_name, st.wrap_label, k_tot, if used_ln0 { 1 } else { 0 }, w);
                                    }
                                } else if let Some(list) = buck_ref.get(&(br, bi)) {
                                    for &bi_id in list {
                                        let kb = nk_ref[bi_id as usize] as usize;
                                        if kb > kb_max { continue; }
                                        let bm = pool_ref.meta[bi_id as usize];
                                        if (am.var_mask | bm.var_mask) != 3 && st.prefix.find('x').is_none() && st.prefix.find('y').is_none() && st.suffix.find('x').is_none() && st.suffix.find('y').is_none() {
                                            continue;
                                        }
                                        if !close_vec(&pool_ref.vals[bi_id as usize], &b_need, mitm_tol) { continue; }
                                        let k_tot = ka + kb + 1 + st.delta;
                                        if ka + kb + 1 > best_k_for_st + 2 { continue; }
                                        let cnt = local_caps.entry((st.base_name, k_tot)).or_insert(0);
                                        if *cnt >= mitm_cap { continue; }
                                        *cnt += 1;
                                        best_k_for_st = best_k_for_st.min(ka + kb + 1);
                                        let mut w = String::with_capacity(k_tot);
                                        w.push_str(st.prefix);
                                        word(pool_ref, ai as u32, &mut w);
                                        word(pool_ref, bi_id, &mut w);
                                        w.push('E');
                                        w.push_str(st.suffix);
                                        let used_ln0 = am.ln0 || bm.ln0 || st.wrap_ln0;
                                        let _g = out_lock.lock().unwrap();
                                        let mut h = stdout.lock();
                                        let _ = writeln!(h, "HIT\t{}\t{}\t{}\t{}\t{}", st.base_name, st.wrap_label, k_tot, if used_ln0 { 1 } else { 0 }, w);
                                    }
                                }
                            }
                        }
                    }
                }
            }));
        }
        for h in handles { h.join().unwrap(); }
    });

    eprintln!(
        "MITM finished in {:.2}s (total {:.2}s)",
        t_mitm.elapsed().as_secs_f64(), t0.elapsed().as_secs_f64()
    );
}
