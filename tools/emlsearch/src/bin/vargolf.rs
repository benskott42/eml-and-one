// 1-Variable {1, x, E} EML circuit searcher (Variable-Circuit Golf).
//
// Evaluates every candidate tree simultaneously at 4 fixed complex test points
// using the exact lower-cut complex eml semantics from tools/emlsearch/src/main.rs,
// deduplicates by a 128-bit multi-point coarse fingerprint, and runs:
//   1. Bottom-up level enumeration over alphabet {1, x, E}
//   2. Multi-point MITM last-gate inversion eml(a(x), b(x)) = U(x) across all base
//      targets AND exact wrapper-inverted sub-targets (1-gate peels, arithmetic ops,
//      and projective Mobius bit-opcodes).
//
// Usage:
//   vargolf <max_leaves> <strict:0|1> [store_leaves]
//   vargolf eval <word>
//
// Env:
//   SLOTS        (default 2)
//   KEY_SHIFT    (default 20)
//   MITM         (default 1)
//   MITM_KMAX    (default 65)
//   MITM_TOL     (default 1e-9)
//   MITM_CAP     (default 4, per target per K)
//   PTS_MODE     (rhp | wide, default rhp)
//   DUMP_OPCODES (0 | 1, default 0)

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

// Exact lower-cut complex eml semantics mirroring tools/emlsearch/src/main.rs.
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
    // Reject finite a.re < -24.0 so exp(a) (~3.8e-11) cannot spoof 0 (fake -inf impostor) in f64.
    a.re == f64::INFINITY || a.re.is_nan() || !a.im.is_finite()
        || (a.re.is_finite() && a.re < -24.0)
        || exp_underflows(a)
        || (a.re.is_finite() && a.re.exp() == f64::INFINITY)
}

// Multi-point coarse fingerprint for dedup.
static SHIFT: AtomicU32 = AtomicU32::new(20);
#[inline]
fn part_key(x: f64) -> u64 {
    let sh = SHIFT.load(Ordering::Relaxed);
    if x == 0.0 { return 1; } // collapse +0 and -0 in dedup so signed-zero noise doesn't bloat pool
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

// Coarse lookup buckets for MITM on point 0.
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
    r: u32,
    x_uses: u8,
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
            out.push(if m.r == 0 { '1' } else { 'x' });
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

fn eval_word_at(w: &str, x: C) -> Option<(C, bool)> {
    let mut st: Vec<(C, bool)> = Vec::new();
    for ch in w.chars() {
        match ch {
            '1' => st.push((c(1.0, 0.0), false)),
            'x' => st.push((x, false)),
            'E' => {
                let (y, yl) = st.pop()?;
                let (a, al) = st.pop()?;
                if exp_bad(a) { return None; }
                let v = eml(a, y);
                if v.re.is_nan() || v.im.is_nan() { return None; }
                let fl = al || yl || (y.re == 0.0 && y.im == 0.0);
                if !cfinite(v) && !fl { return None; }
                st.push((v, fl));
            }
            _ => return None,
        }
    }
    if st.len() != 1 { return None; }
    st.pop()
}

fn eval_word_pts(w: &str, pts: &[C]) -> Option<(Vec<C>, bool)> {
    let mut out = Vec::with_capacity(pts.len());
    let mut any_ln0 = false;
    for &p in pts {
        let (v, fl) = eval_word_at(w, p)?;
        if !cfinite(v) { return None; }
        any_ln0 |= fl;
        out.push(v);
    }
    Some((out, any_ln0))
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

// Elementary reference evaluators for target unary functions.
fn csqrt(z: C) -> C { cexp(cmul(c(0.5, 0.0), clog(z))) }
fn csinh(z: C) -> C { cmul(c(0.5, 0.0), csub(cexp(z), cexp(cneg(z)))) }
fn ccosh(z: C) -> C { cmul(c(0.5, 0.0), cadd(cexp(z), cexp(cneg(z)))) }
fn ctanh(z: C) -> C {
    let e2 = cexp(cmul(c(2.0, 0.0), z));
    cdiv(csub(e2, c(1.0, 0.0)), cadd(e2, c(1.0, 0.0)))
}
fn csin(z: C) -> C {
    let iz = c(-z.im, z.re);
    cdiv(csub(cexp(iz), cexp(cneg(iz))), c(0.0, 2.0))
}
fn ccos(z: C) -> C {
    let iz = c(-z.im, z.re);
    cmul(c(0.5, 0.0), cadd(cexp(iz), cexp(cneg(iz))))
}
fn catanh(z: C) -> C {
    cmul(c(0.5, 0.0), clog(cdiv(cadd(c(1.0, 0.0), z), csub(c(1.0, 0.0), z))))
}
fn casinh(z: C) -> C {
    clog(cadd(z, csqrt(cadd(cmul(z, z), c(1.0, 0.0)))))
}
fn catan(z: C) -> C {
    let iz = c(-z.im, z.re);
    cmul(c(0.0, -0.5), clog(cdiv(cadd(c(1.0, 0.0), iz), csub(c(1.0, 0.0), iz))))
}

struct BaseTarget {
    name: &'static str,
    f: fn(C) -> C,
    kmax: usize,
}

fn base_targets() -> Vec<BaseTarget> {
    vec![
        // Core targets requested in brief
        BaseTarget { name: "sigma", f: |x| cdiv(c(1.0, 0.0), cadd(c(1.0, 0.0), cexp(cneg(x)))), kmax: 45 },
        BaseTarget { name: "tanh", f: ctanh, kmax: 75 },
        BaseTarget { name: "softplus", f: |x| clog(cadd(c(1.0, 0.0), cexp(x))), kmax: 45 },
        BaseTarget { name: "sinh", f: csinh, kmax: 75 },
        BaseTarget { name: "cosh", f: ccosh, kmax: 75 },
        BaseTarget { name: "half", f: |x| cmul(c(0.5, 0.0), x), kmax: 37 },
        BaseTarget { name: "sqrt", f: csqrt, kmax: 45 },
        BaseTarget { name: "two_x", f: |x| cmul(c(2.0, 0.0), x), kmax: 25 },
        BaseTarget { name: "sqr", f: |x| cmul(x, x), kmax: 21 },
        BaseTarget { name: "cube", f: |x| cmul(cmul(x, x), x), kmax: 45 },
        BaseTarget { name: "inv", f: |x| cdiv(c(1.0, 0.0), x), kmax: 21 },
        BaseTarget { name: "neg", f: cneg, kmax: 21 },
        BaseTarget { name: "inc", f: |x| cadd(x, c(1.0, 0.0)), kmax: 23 },
        BaseTarget { name: "dec", f: |x| csub(x, c(1.0, 0.0)), kmax: 15 },
        BaseTarget { name: "exp_neg", f: |x| cexp(cneg(x)), kmax: 25 },
        BaseTarget { name: "ln1p", f: |x| clog(cadd(c(1.0, 0.0), x)), kmax: 35 },
        BaseTarget { name: "inv1p", f: |x| cdiv(c(1.0, 0.0), cadd(c(1.0, 0.0), x)), kmax: 45 },
        BaseTarget { name: "x_div_1px", f: |x| cdiv(x, cadd(c(1.0, 0.0), x)), kmax: 45 },
        BaseTarget { name: "inv1px2", f: |x| cdiv(c(1.0, 0.0), cadd(c(1.0, 0.0), cmul(x, x))), kmax: 65 },
        BaseTarget { name: "sin", f: csin, kmax: 75 },
        BaseTarget { name: "cos", f: ccos, kmax: 75 },
        // Stepping stones & bonus unary operators
        BaseTarget { name: "exp_2x", f: |x| cexp(cmul(c(2.0, 0.0), x)), kmax: 35 },
        BaseTarget { name: "exp_neg2x", f: |x| cexp(cmul(c(-2.0, 0.0), x)), kmax: 45 },
        BaseTarget { name: "exp_p1", f: |x| cadd(cexp(x), c(1.0, 0.0)), kmax: 35 },
        BaseTarget { name: "exp_neg_p1", f: |x| cadd(cexp(cneg(x)), c(1.0, 0.0)), kmax: 45 },
        BaseTarget { name: "exp_2x_m1", f: |x| csub(cexp(cmul(c(2.0, 0.0), x)), c(1.0, 0.0)), kmax: 35 },
        BaseTarget { name: "exp_2x_p1", f: |x| cadd(cexp(cmul(c(2.0, 0.0), x)), c(1.0, 0.0)), kmax: 45 },
        BaseTarget { name: "two_sinh", f: |x| csub(cexp(x), cexp(cneg(x))), kmax: 55 },
        BaseTarget { name: "two_cosh", f: |x| cadd(cexp(x), cexp(cneg(x))), kmax: 55 },
        BaseTarget { name: "one_m_x", f: |x| csub(c(1.0, 0.0), x), kmax: 35 },
        BaseTarget { name: "one_p_x2", f: |x| cadd(c(1.0, 0.0), cmul(x, x)), kmax: 45 },
        BaseTarget { name: "one_m_x2", f: |x| csub(c(1.0, 0.0), cmul(x, x)), kmax: 45 },
        BaseTarget { name: "x2_m_1", f: |x| csub(cmul(x, x), c(1.0, 0.0)), kmax: 35 },
        BaseTarget { name: "neg_x2", f: |x| cneg(cmul(x, x)), kmax: 35 },
        BaseTarget { name: "inv_x2", f: |x| cdiv(c(1.0, 0.0), cmul(x, x)), kmax: 35 },
        BaseTarget { name: "ln_sqrt", f: |x| cmul(c(0.5, 0.0), clog(x)), kmax: 45 },
        BaseTarget { name: "neg_half_x", f: |x| cmul(c(-0.5, 0.0), x), kmax: 45 },
        BaseTarget { name: "three_x", f: |x| cmul(c(3.0, 0.0), x), kmax: 45 },
        BaseTarget { name: "x_div_3", f: |x| cdiv(x, c(3.0, 0.0)), kmax: 55 },
        BaseTarget { name: "sigma_neg", f: |x| cdiv(c(1.0, 0.0), cadd(c(1.0, 0.0), cexp(x))), kmax: 45 },
        BaseTarget { name: "swish", f: |x| cdiv(x, cadd(c(1.0, 0.0), cexp(cneg(x)))), kmax: 65 },
        BaseTarget { name: "logit", f: |x| clog(cdiv(x, csub(c(1.0, 0.0), x))), kmax: 35 },
        BaseTarget { name: "ln_1mx", f: |x| clog(csub(c(1.0, 0.0), x)), kmax: 35 },
        BaseTarget { name: "inv_1mx", f: |x| cdiv(c(1.0, 0.0), csub(c(1.0, 0.0), x)), kmax: 35 },
        BaseTarget { name: "x_div_1mx", f: |x| cdiv(x, csub(c(1.0, 0.0), x)), kmax: 25 },
        BaseTarget { name: "x_div_xm1", f: |x| cdiv(x, csub(x, c(1.0, 0.0))), kmax: 25 },
        BaseTarget { name: "inv_xm1", f: |x| cdiv(c(1.0, 0.0), csub(x, c(1.0, 0.0))), kmax: 25 },
        BaseTarget { name: "sech", f: |x| cdiv(c(1.0, 0.0), ccosh(x)), kmax: 65 },
        BaseTarget { name: "coth", f: |x| cdiv(c(1.0, 0.0), ctanh(x)), kmax: 65 },
        BaseTarget { name: "atanh", f: catanh, kmax: 65 },
        BaseTarget { name: "asinh", f: casinh, kmax: 65 },
        BaseTarget { name: "atan", f: catan, kmax: 65 },
        BaseTarget { name: "exp_neg_x2", f: |x| cexp(cneg(cmul(x, x))), kmax: 45 },
        BaseTarget { name: "x_exp_x", f: |x| cmul(x, cexp(x)), kmax: 35 },
        BaseTarget { name: "x_exp_negx", f: |x| cmul(x, cexp(cneg(x))), kmax: 45 },
        BaseTarget { name: "x_pow_x", f: |x| cexp(cmul(x, clog(x))), kmax: 45 },
        BaseTarget { name: "two_pow_x", f: |x| cexp(cmul(c(LN_2, 0.0), x)), kmax: 55 },
        BaseTarget { name: "neg_exp_x", f: |x| cneg(cexp(x)), kmax: 25 },
        BaseTarget { name: "neg_exp_2x", f: |x| cneg(cexp(cmul(c(2.0, 0.0), x))), kmax: 45 },
        BaseTarget { name: "half_ln1p", f: |x| cmul(c(0.5, 0.0), clog(cadd(c(1.0, 0.0), x))), kmax: 55 },
        BaseTarget { name: "inv_sqrt", f: |x| cdiv(c(1.0, 0.0), csqrt(x)), kmax: 55 },
        BaseTarget { name: "x_sqrt", f: |x| cmul(x, csqrt(x)), kmax: 55 },
        BaseTarget { name: "tanh_half", f: |x| ctanh(cmul(c(0.5, 0.0), x)), kmax: 55 },
        BaseTarget { name: "xm1_div_xp1", f: |x| cdiv(csub(x, c(1.0, 0.0)), cadd(x, c(1.0, 0.0))), kmax: 45 },
        BaseTarget { name: "xp1_div_1mx", f: |x| cdiv(cadd(c(1.0, 0.0), x), csub(c(1.0, 0.0), x)), kmax: 45 },
        BaseTarget { name: "two_x_m1", f: |x| csub(cmul(c(2.0, 0.0), x), c(1.0, 0.0)), kmax: 35 },
    ]
}

struct Wrapper {
    label: &'static str,
    prefix: &'static str,
    suffix: &'static str,
    delta: usize,
    ln0: bool,
    // Given target value T(x) and input x, compute U(x) such that W(U(x)) = T(x).
    invert: fn(C, C) -> Option<C>,
}

fn wrappers(strict: bool) -> Vec<Wrapper> {
    let mut w = vec![
        Wrapper { label: "id", prefix: "", suffix: "", delta: 0, ln0: false, invert: |t, _| Some(t) },
        Wrapper {
            label: "exp", prefix: "", suffix: "1E", delta: 2, ln0: false,
            invert: |t, _| {
                if t.re == 0.0 && t.im == 0.0 { return None; }
                let u = clog(t);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "eMinusLn", prefix: "1", suffix: "E", delta: 2, ln0: false,
            invert: |t, _| {
                let d = csub(c(E, 0.0), t);
                if d.im >= -PI && d.im < PI && d.re > -300.0 && d.re < 300.0 {
                    let u = cexp(d);
                    if cfinite(u) { Some(u) } else { None }
                } else { None }
            },
        },
        Wrapper {
            label: "eml_x_U", prefix: "x", suffix: "E", delta: 2, ln0: false,
            invert: |t, x| {
                let d = csub(cexp(x), t);
                if d.im >= -PI && d.im < PI && d.re > -300.0 && d.re < 300.0 {
                    let u = cexp(d);
                    if cfinite(u) { Some(u) } else { None }
                } else { None }
            },
        },
        Wrapper {
            label: "eml_U_x", prefix: "", suffix: "xE", delta: 2, ln0: false,
            invert: |t, x| {
                let s = cadd(t, clog(x));
                if s.re == 0.0 && s.im == 0.0 { return None; }
                let u = clog(s);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "expMinus1", prefix: "", suffix: "11EE", delta: 4, ln0: false,
            invert: |t, _| {
                let s = cadd(t, c(1.0, 0.0));
                if s.re == 0.0 && s.im == 0.0 { return None; }
                let u = clog(s);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "eMinus", prefix: "1", suffix: "1EE", delta: 4, ln0: false,
            invert: |t, _| {
                let u = csub(c(E, 0.0), t);
                if u.im >= -PI && u.im < PI && cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "eeDivU", prefix: "1", suffix: "E1E", delta: 4, ln0: false,
            invert: |t, _| {
                let u = cdiv(c(E.exp(), 0.0), t);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "expXMinusU", prefix: "x", suffix: "1EE", delta: 4, ln0: false,
            invert: |t, x| {
                let u = csub(cexp(x), t);
                if u.im >= -PI && u.im < PI && cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "expUMinusX", prefix: "", suffix: "x1EE", delta: 4, ln0: false,
            invert: |t, x| {
                let s = cadd(t, x);
                if s.re == 0.0 && s.im == 0.0 { return None; }
                let u = clog(s);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "expExp", prefix: "", suffix: "1E1E", delta: 4, ln0: false,
            invert: |t, _| {
                if t.re == 0.0 && t.im == 0.0 { return None; }
                let l1 = clog(t);
                if !cfinite(l1) || (l1.re == 0.0 && l1.im == 0.0) { return None; }
                let u = clog(l1);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "ln", prefix: "11", suffix: "E1EE", delta: 6, ln0: false,
            invert: |t, _| {
                if t.im >= -PI && t.im < PI && t.re > -300.0 && t.re < 300.0 {
                    let u = cexp(t);
                    if cfinite(u) { Some(u) } else { None }
                } else { None }
            },
        },
        Wrapper {
            label: "eMinusExp", prefix: "1", suffix: "1E1EE", delta: 6, ln0: false,
            invert: |t, _| {
                let d = csub(c(E, 0.0), t);
                if d.re == 0.0 && d.im == 0.0 { return None; }
                let u = clog(d);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "exp_eMinus", prefix: "1", suffix: "1EE1E", delta: 6, ln0: false,
            invert: |t, _| {
                if t.re == 0.0 && t.im == 0.0 { return None; }
                let u = csub(c(E, 0.0), clog(t));
                if u.im >= -PI && u.im < PI && cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "oneMinusLnU", prefix: "111E1EE", suffix: "E", delta: 8, ln0: false,
            invert: |t, _| {
                let d = csub(c(1.0, 0.0), t);
                if d.im >= -PI && d.im < PI && d.re > -300.0 && d.re < 300.0 {
                    let u = cexp(d);
                    if cfinite(u) { Some(u) } else { None }
                } else { None }
            },
        },
        Wrapper {
            label: "oneMinusU", prefix: "111E1EE", suffix: "1EE", delta: 10, ln0: false,
            invert: |t, _| {
                let u = csub(c(1.0, 0.0), t);
                if u.im >= -PI && u.im < PI && cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "eDivU", prefix: "111E1EE", suffix: "E1E", delta: 10, ln0: false,
            invert: |t, _| {
                let u = cdiv(c(E, 0.0), t);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "xMinusLnU", prefix: "11xE1EE", suffix: "E", delta: 8, ln0: false,
            invert: |t, x| {
                let d = csub(x, t);
                if d.im >= -PI && d.im < PI && d.re > -300.0 && d.re < 300.0 {
                    let u = cexp(d);
                    if cfinite(u) { Some(u) } else { None }
                } else { None }
            },
        },
        Wrapper {
            label: "expX_div_U", prefix: "11xE1EE", suffix: "E1E", delta: 10, ln0: false,
            invert: |t, x| {
                let u = cdiv(cexp(x), t);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "dec", prefix: "11", suffix: "E1EE11EE", delta: 10, ln0: false,
            invert: |t, _| {
                let u = cadd(t, c(1.0, 0.0));
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "sub_x_U", prefix: "11xE1EE", suffix: "1EE", delta: 10, ln0: false,
            invert: |t, x| {
                let u = csub(x, t);
                if u.im >= -PI && u.im < PI && cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "sub_U_x", prefix: "11", suffix: "E1EEx1EE", delta: 10, ln0: false,
            invert: |t, x| {
                let u = cadd(t, x);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        // Newly mined Delta=14/16/20 projective Mobius & strict opcodes!
        Wrapper {
            label: "mobiusSub", prefix: "111E1", suffix: "E1E1EEE1E", delta: 14, ln0: false,
            invert: |t, _| {
                let u = cdiv(t, csub(t, c(1.0, 0.0)));
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "mobiusOneMinus", prefix: "11", suffix: "E11E1E1EEE1E", delta: 14, ln0: false,
            invert: |t, _| {
                let u = cdiv(t, cadd(t, c(1.0, 0.0)));
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "invSub1", prefix: "111E1", suffix: "E1E1EEE11EE", delta: 16, ln0: false,
            invert: |t, _| {
                let u = cadd(c(1.0, 0.0), cdiv(c(1.0, 0.0), t));
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "mobiusNeg", prefix: "11", suffix: "E11E1E1EEE11EE", delta: 16, ln0: false,
            invert: |t, _| {
                let u = cdiv(cadd(t, c(1.0, 0.0)), cadd(t, c(2.0, 0.0)));
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "negStrict", prefix: "111", suffix: "1EEE1EE11E1EE", delta: 16, ln0: false,
            invert: |t, _| Some(cneg(t)),
        },
        Wrapper {
            label: "invStrict", prefix: "111", suffix: "EE1EE11E1EE1E", delta: 16, ln0: false,
            invert: |t, _| {
                let u = cdiv(c(1.0, 0.0), t);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "mul_x", prefix: "1111xEE1EE", suffix: "E1EE1E", delta: 16, ln0: false,
            invert: |t, x| {
                let u = cdiv(t, x);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "div_x", prefix: "111xEE1EE1", suffix: "E1EE1E", delta: 16, ln0: false,
            invert: |t, x| {
                let u = cmul(t, x);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "inc", prefix: "111111EEE1EE", suffix: "1EE1EE", delta: 18, ln0: false,
            invert: |t, _| Some(csub(t, c(1.0, 0.0))),
        },
        Wrapper {
            label: "mobiusHalf", prefix: "111E1", suffix: "E11E1E1EE1EEE1E", delta: 20, ln0: false,
            invert: |t, _| {
                let u = cdiv(t, csub(cmul(c(2.0, 0.0), t), c(1.0, 0.0)));
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "expP1Strict", prefix: "", suffix: "11111EEE1EE11E1EE1EE", delta: 20, ln0: false,
            invert: |t, _| {
                let d = csub(t, c(1.0, 0.0));
                if d.re == 0.0 && d.im == 0.0 { return None; }
                let u = clog(d);
                if cfinite(u) { Some(u) } else { None }
            },
        },
        Wrapper {
            label: "halfU", prefix: "111111111EEE1EE11EE1EEEE1EE1", suffix: "E1EE1E", delta: 34, ln0: false,
            invert: |t, _| Some(cmul(c(2.0, 0.0), t)),
        },
    ];
    if !strict {
        w.push(Wrapper {
            label: "expP1Ln0", prefix: "", suffix: "11111E1EEEE11EE1EE", delta: 18, ln0: true,
            invert: |t, _| {
                let d = csub(t, c(1.0, 0.0));
                if d.re == 0.0 && d.im == 0.0 { return None; }
                let u = clog(d);
                if cfinite(u) { Some(u) } else { None }
            },
        });
        w.push(Wrapper {
            label: "negLn", prefix: "11111E1EEEE", suffix: "E", delta: 12, ln0: true,
            invert: |t, _| {
                let nt = cneg(t);
                if nt.im >= -PI && nt.im < PI && nt.re > -300.0 && nt.re < 300.0 {
                    let u = cexp(nt);
                    if cfinite(u) { Some(u) } else { None }
                } else { None }
            },
        });
        w.push(Wrapper {
            label: "negLn0", prefix: "11111E1EEEE", suffix: "1EE", delta: 14, ln0: true,
            invert: |t, _| Some(cneg(t)),
        });
        w.push(Wrapper {
            label: "invLn0", prefix: "11111E1EEEE", suffix: "E1E", delta: 14, ln0: true,
            invert: |t, _| {
                let u = cdiv(c(1.0, 0.0), t);
                if cfinite(u) { Some(u) } else { None }
            },
        });
    }
    w
}

struct MitmTarget {
    base_idx: usize,
    wrap_idx: usize,
    vals: [C; NP],
    kmax_inner: usize,
}

fn env_u64(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}
fn env_f64(name: &str, default: f64) -> f64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn get_pts() -> ([C; NP], [C; 2]) {
    let mode = std::env::var("PTS_MODE").unwrap_or_else(|_| "rhp".into());
    let wide = [c(0.37, 0.19), c(-0.43, 0.61), c(1.23, -0.41), c(0.81, 0.27)];
    let rhp = [c(0.29, 0.11), c(0.43, -0.13), c(0.61, 0.17), c(0.79, -0.09)];
    let nearreal = [c(0.67, 0.0003), c(0.83, -0.0004), c(1.17, 0.0005), c(1.39, -0.0002)];
    match mode.as_str() {
        "wide" => (wide, [c(0.29, 0.11), c(0.79, -0.09)]),
        "nearreal" => (nearreal, [c(0.29, 0.11), c(-0.43, 0.61)]),
        _ => (rhp, [c(-0.43, 0.61), c(1.23, -0.41)]),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).map(String::as_str) == Some("eval") {
        let w = &args[2];
        let (pts, extra) = get_pts();
        for (i, &p) in pts.iter().chain(extra.iter()).enumerate() {
            match eval_word_at(w, p) {
                Some((v, fl)) => println!("p{i} ({:+.3}{:+.3}i) => {:+.12e} {:+.12e}i  ln0={}", p.re, p.im, v.re, v.im, fl as u8),
                None => println!("p{i} ({:+.3}{:+.3}i) => INVALID", p.re, p.im),
            }
        }
        return;
    }
    if args.len() < 3 {
        eprintln!("usage: vargolf <max_leaves> <strict:0|1> [store_leaves]");
        eprintln!("       vargolf eval <word>");
        std::process::exit(2);
    }

    let max_leaves: usize = args[1].parse().expect("max_leaves");
    let strict = args[2] == "1";
    let store_leaves: usize = args.get(3).map(|s| s.parse().expect("store_leaves")).unwrap_or(max_leaves);
    let slots = env_u64("SLOTS", 2).clamp(1, 16) as u8;
    let key_shift = env_u64("KEY_SHIFT", 20) as u32;
    assert!(key_shift <= 52, "KEY_SHIFT must be in 0..=52");
    SHIFT.store(key_shift, Ordering::Relaxed);
    let run_mitm = env_u64("MITM", 1) == 1;
    let mitm_kmax = env_u64("MITM_KMAX", 75) as usize;
    let mitm_tol = env_f64("MITM_TOL", 1e-11);
    let mitm_cap = env_u64("MITM_CAP", 6) as usize;
    let dump_opcodes = env_u64("DUMP_OPCODES", 0) == 1;
    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(8);

    let (pts, extra_pts) = get_pts();
    let bases_all = base_targets();
    let only_core = env_u64("ONLY_CORE", 0) == 1;
    let core_set: &[&str] = &[
        "sigma", "tanh", "softplus", "sinh", "cosh",
        "half", "sqrt", "two_x", "sqr", "cube", "inv", "neg", "inc", "dec",
        "exp_neg", "ln1p", "inv1p", "x_div_1px", "inv1px2", "sin", "cos",
        "tanh_half", "xm1_div_xp1", "xp1_div_1mx", "two_sinh", "two_cosh",
        "exp_2x_p1", "exp_neg2x", "one_p_x2", "ln_sqrt", "swish", "atanh", "sech",
    ];
    let bases: Vec<BaseTarget> = if only_core {
        bases_all.into_iter().filter(|t| core_set.contains(&t.name)).collect()
    } else {
        bases_all
    };
    let base_vals: Vec<[C; NP]> = bases.iter().map(|t| {
        let mut arr = [c(0.0, 0.0); NP];
        for i in 0..NP { arr[i] = (t.f)(pts[i]); }
        arr
    }).collect();
    let base_extra: Vec<[C; 2]> = bases.iter().map(|t| [(t.f)(extra_pts[0]), (t.f)(extra_pts[1])]).collect();

    println!(
        "VARGOLF max_leaves={} store_leaves={} strict={} slots={} shift={} threads={} targets={}",
        max_leaves, store_leaves, strict as u8, slots, key_shift, threads, bases.len()
    );
    std::io::stdout().flush().unwrap();

    // Initialize pool at n = 1 with two leaves: '1' (id 0) and 'x' (id 1).
    const SHARDS: usize = 4096;
    let seen: Vec<Mutex<FxHashMap<u128, u8>>> = (0..SHARDS).map(|_| Mutex::new(FxHashMap::default())).collect();
    let mut pool = Pool {
        vals: Vec::new(),
        meta: Vec::new(),
        level: vec![0, 0],
    };
    let one_vals = [c(1.0, 0.0); NP];
    let x_vals = pts;
    for (vals, r_tag, xu) in [(one_vals, 0u32, 0u8), (x_vals, 1u32, 1u8)] {
        let fp = fp128(&vals);
        seen[(fp % SHARDS as u128) as usize].lock().unwrap().insert(fp, 1);
        pool.vals.push(vals);
        pool.meta.push(NodeMeta { l: u32::MAX, r: r_tag, x_uses: xu, ln0: false });
    }
    pool.level.push(pool.vals.len());
    println!("LEVEL n=1 K=1 new=2 total=2");

    // Track best K found per base target: (k, ln0, strip_ok, x_uses, word).
    let best_found: Mutex<Vec<Option<(usize, u8, u8, usize, String)>>> = Mutex::new(vec![None; bases.len()]);
    // Dynamic atomic upper bound (best_k + 2 so strict ties/K+2 remain searchable).
    let best_k_dyn: Vec<AtomicUsize> = bases.iter().map(|t| AtomicUsize::new(t.kmax.min(mitm_kmax))).collect();
    let out_mu = Mutex::new(());

    let report_hit = |ti: usize, k: usize, w: &str, src: &str, out_mu: &Mutex<()>, best_found: &Mutex<Vec<Option<(usize, u8, u8, usize, String)>>>| {
        let Some((vs, fl)) = eval_word_pts(w, &pts) else { return; };
        if strict && fl { return; }
        let arr = [vs[0], vs[1], vs[2], vs[3]];
        if !close_vec(&arr, &base_vals[ti], mitm_tol) { return; }
        let strip_ok = match eval_word_pts(w, &extra_pts) {
            Some((ev, _)) => close_c(ev[0], base_extra[ti][0], 1e-8) && close_c(ev[1], base_extra[ti][1], 1e-8),
            None => false,
        };
        let flb = fl as u8;
        let sb = strip_ok as u8;
        let xu = w.bytes().filter(|&b| b == b'x').count();
        let mut bf = best_found.lock().unwrap();
        let is_new_best = match &bf[ti] {
            None => true,
            Some((bk, bfl, bsb, bxu, _)) => {
                (k, flb, 1 - sb, xu) < (*bk, *bfl, 1 - *bsb, *bxu)
            }
        };
        if is_new_best {
            bf[ti] = Some((k, flb, sb, xu, w.to_string()));
        }
        // Tighten dynamic MITM ceiling once a strict hit is found (or ln0 hit + 2 margin).
        let new_cap = if flb == 0 { k } else { k + 2 };
        best_k_dyn[ti].fetch_min(new_cap, Ordering::Relaxed);
        drop(bf);
        let _g = out_mu.lock().unwrap();
        println!("HIT\t{}\t{}\t{}\t{}\t{}\t{}", bases[ti].name, k, flb, sb, src, w);
        let _ = std::io::stdout().flush();
    };

    // Sort base targets by p0.re for fast binary search during bottom-up enumeration.
    let mut base_by_re: Vec<(f64, usize)> = base_vals.iter().enumerate().map(|(i, v)| (v[0].re, i)).collect();
    base_by_re.sort_by(|a, b| a.0.total_cmp(&b.0));

    let started = std::time::Instant::now();
    for n in 2..=max_leaves {
        let store = n <= store_leaves;
        let mut tasks: Vec<(usize, usize)> = Vec::new();
        for i in 1..n {
            let j = n - i;
            for a in pool.level[i]..pool.level[i + 1] {
                tasks.push((a, j));
            }
        }
        let next = AtomicUsize::new(0);
        let chunk = 64usize;
        let dir_counts: Vec<AtomicUsize> = (0..bases.len()).map(|_| AtomicUsize::new(0)).collect();
        let dir_hits: Mutex<Vec<(usize, u32, u32)>> = Mutex::new(Vec::new());

        let results: Vec<Vec<([C; NP], NodeMeta)>> = std::thread::scope(|s| {
            let mut hs = Vec::new();
            for _ in 0..threads {
                let (pool, tasks, next, seen, base_by_re, base_vals, dir_counts, dir_hits) =
                    (&pool, &tasks, &next, &seen, &base_by_re, &base_vals, &dir_counts, &dir_hits);
                hs.push(s.spawn(move || {
                    let mut local: Vec<([C; NP], NodeMeta)> = Vec::new();
                    let mut local_full: FxHashMap<u128, u8> = FxHashMap::default();
                    loop {
                        let st = next.fetch_add(chunk, Ordering::Relaxed);
                        if st >= tasks.len() { break; }
                        for &(a, j_lev) in &tasks[st..(st + chunk).min(tasks.len())] {
                            let avs = pool.vals[a];
                            let am = pool.meta[a];
                            if exp_bad(avs[0]) || exp_bad(avs[1]) || exp_bad(avs[2]) || exp_bad(avs[3]) { continue; }
                            let ea = [cexp(avs[0]), cexp(avs[1]), cexp(avs[2]), cexp(avs[3])];
                            for b in pool.level[j_lev]..pool.level[j_lev + 1] {
                                let bm = pool.meta[b];
                                let bvs = pool.vals[b];
                                let mut fl = am.ln0 || bm.ln0;
                                let mut out = [c(0.0, 0.0); NP];
                                let mut ok = true;
                                let mut all_fin = true;
                                for p in 0..NP {
                                    let bv = bvs[p];
                                    if bv.re == 0.0 && bv.im == 0.0 {
                                        fl = true;
                                        if strict { ok = false; break; }
                                    }
                                    let lb = clog(bv);
                                    let re = cancelled(ea[p].re - lb.re, ea[p].re, lb.re);
                                    let im = cancelled(ea[p].im - lb.im, ea[p].im, lb.im);
                                    if re.is_nan() || im.is_nan() { ok = false; break; }
                                    let fin = re.is_finite() && im.is_finite();
                                    if !fin && !fl { ok = false; break; }
                                    all_fin &= fin;
                                    out[p] = c(re, im);
                                }
                                if !ok { continue; }
                                if strict && fl { continue; }

                                // Check against base targets using p0.re binary search.
                                if all_fin && (am.x_uses > 0 || bm.x_uses > 0) {
                                    let v0 = out[0];
                                    let tol = 1e-8 * v0.re.abs().max(v0.im.abs()).max(1.0);
                                    let lo = base_by_re.partition_point(|e| e.0 < v0.re - tol);
                                    let mut idx = lo;
                                    while idx < base_by_re.len() && base_by_re[idx].0 <= v0.re + tol {
                                        let ti = base_by_re[idx].1;
                                        if close_vec(&out, &base_vals[ti], 1e-8) {
                                            if dir_counts[ti].fetch_add(1, Ordering::Relaxed) < mitm_cap {
                                                dir_hits.lock().unwrap().push((ti, a as u32, b as u32));
                                            }
                                        }
                                        idx += 1;
                                    }
                                }

                                if !store { continue; }
                                let fp = fp128(&out);
                                if local_full.get(&fp).copied().unwrap_or(0) >= slots { continue; }
                                let (admit, gc) = {
                                    let mut g = seen[(fp % SHARDS as u128) as usize].lock().unwrap();
                                    let cnt = g.entry(fp).or_insert(0);
                                    if *cnt < slots { *cnt += 1; (true, *cnt) } else { (false, *cnt) }
                                };
                                if gc >= slots && local_full.len() < 524_288 {
                                    local_full.insert(fp, gc);
                                }
                                if admit {
                                    let xu = am.x_uses.saturating_add(bm.x_uses);
                                    local.push((out, NodeMeta { l: a as u32, r: b as u32, x_uses: xu, ln0: fl }));
                                }
                            }
                        }
                    }
                    local
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });

        let mut new_cnt = 0usize;
        let mut new_var = 0usize;
        for r in results {
            for (v, m) in r {
                new_cnt += 1;
                if m.x_uses > 0 { new_var += 1; }
                pool.vals.push(v);
                pool.meta.push(m);
            }
        }
        pool.level.push(pool.vals.len());
        println!(
            "LEVEL n={} K={} new={} var_new={} total={} stored={} t={:.1}s",
            n, 2 * n - 1, new_cnt, new_var, pool.vals.len(), store, started.elapsed().as_secs_f64()
        );
        std::io::stdout().flush().unwrap();

        let k_cur = 2 * n - 1;
        for (ti, a, b) in dir_hits.into_inner().unwrap() {
            let mut w = String::new();
            word(&pool, a, &mut w);
            word(&pool, b, &mut w);
            w.push('E');
            report_hit(ti, k_cur, &w, "direct", &out_mu, &best_found);
        }
    }
    drop(seen);

    // Optional: dump short 1-use-of-x opcodes matching simple Mobius/rational forms.
    if dump_opcodes {
        let mut count = 0usize;
        for id in 0..pool.vals.len() {
            if pool.meta[id].x_uses != 1 { continue; }
            let vs = pool.vals[id];
            if !vs.iter().all(|&z| cfinite(z)) { continue; }
            // Check Mobius (ax+b)/(cx+d) with small integer coeffs? Just check if cross-ratio is preserved!
            // Cross-ratio of 4 points (z0,z1;z2,z3) = (z0-z2)(z1-z3)/((z0-z3)(z1-z2))
            let cr = |p: &[C; NP]| -> C {
                cdiv(cmul(csub(p[0], p[2]), csub(p[1], p[3])), cmul(csub(p[0], p[3]), csub(p[1], p[2])))
            };
            let cr_x = cr(&pts);
            let cr_v = cr(&vs);
            if close_c(cr_v, cr_x, 1e-8) {
                let mut w = String::new();
                word(&pool, id as u32, &mut w);
                if w.len() <= 21 {
                    println!("MOBIUS_OPCODE\tK={}\tln0={}\t{}", w.len(), pool.meta[id].ln0 as u8, w);
                    count += 1;
                }
            }
        }
        println!("MOBIUS_OPCODES total={}", count);
    }

    if !run_mitm { return; }

    // Build MITM lookup table indexed by coarse(b[0].re), coarse(b[0].im).
    let tiny = tiny_bucket();
    let n_pool = pool.vals.len();
    let mut k_of = vec![0u16; n_pool];
    for leaves in 1..pool.level.len().saturating_sub(1) {
        let kv = (2 * leaves - 1) as u16;
        for i in pool.level[leaves]..pool.level[leaves + 1] { k_of[i] = kv; }
    }
    let mut table: Vec<(i64, i64, u32)> = Vec::with_capacity(n_pool);
    for i in 0..n_pool {
        let v0 = pool.vals[i][0];
        if cfinite(v0) && cfinite(pool.vals[i][1]) && cfinite(pool.vals[i][2]) && cfinite(pool.vals[i][3]) {
            table.push((coarse(v0.re), coarse(v0.im), i as u32));
        }
    }
    table.sort_unstable();
    let mut val00: Vec<(f64, f64, u32)> = Vec::new();
    for &(kr, ki, id) in &table {
        if kr == 0 && ki == 0 {
            let v0 = pool.vals[id as usize][0];
            val00.push((v0.re, v0.im, id));
        }
    }
    val00.sort_unstable_by(|a, b| a.0.total_cmp(&b.0).then(a.1.total_cmp(&b.1)).then(a.2.cmp(&b.2)));
    let mut table_index: FxHashMap<(i64, i64), u32> = FxHashMap::with_capacity_and_hasher(table.len() / 2, Default::default());
    let mut prev_k = (i64::MIN, i64::MIN);
    for (idx, e) in table.iter().enumerate() {
        let k = (e.0, e.1);
        if idx == 0 || k != prev_k {
            prev_k = k;
            table_index.insert(k, idx as u32);
        }
    }

    // Build expanded MITM target list: base targets x wrappers.
    let wraps = wrappers(strict);
    let mut mitm_targets: Vec<MitmTarget> = Vec::new();
    for (bi, bt) in bases.iter().enumerate() {
        let tkmax = bt.kmax.min(mitm_kmax);
        for (wi, wr) in wraps.iter().enumerate() {
            if strict && wr.ln0 { continue; }
            if wr.delta + 3 > tkmax { continue; }
            let mut uvals = [c(0.0, 0.0); NP];
            let mut ok = true;
            for p in 0..NP {
                match (wr.invert)(base_vals[bi][p], pts[p]) {
                    Some(u) if cfinite(u) => uvals[p] = u,
                    _ => { ok = false; break; }
                }
            }
            if ok {
                mitm_targets.push(MitmTarget {
                    base_idx: bi,
                    wrap_idx: wi,
                    vals: uvals,
                    kmax_inner: tkmax - wr.delta,
                });
            }
        }
    }
    println!(
        "MITM table={} buckets={} bucket00={} mitm_targets={} ({} base x {} wrappers) t={:.1}s",
        table.len(), table_index.len(), val00.len(), mitm_targets.len(), bases.len(), wraps.len(),
        started.elapsed().as_secs_f64()
    );
    std::io::stdout().flush().unwrap();

    // Also check if any wrapper-inverted target U ALREADY lives directly in the pool!
    for (mti, mt) in mitm_targets.iter().enumerate() {
        if mt.wrap_idx == 0 { continue; }
        let u0 = mt.vals[0];
        let pr = probes_for(u0.re, tiny);
        let pi = probes_for(u0.im, tiny);
        let mut found_for_mt = 0usize;
        for ir in 0..pr.n as usize {
            for ii in 0..pi.n as usize {
                let (qr, qi) = (pr.k[ir], pi.k[ii]);
                if qr == 0 && qi == 0 { continue; }
                let Some(&lo) = table_index.get(&(qr, qi)) else { continue; };
                let mut j = lo as usize;
                while j < table.len() && table[j].0 == qr && table[j].1 == qi {
                    let b = table[j].2 as usize;
                    j += 1;
                    if strict && pool.meta[b].ln0 { continue; }
                    let kb = k_of[b] as usize;
                    if kb > mt.kmax_inner { continue; }
                    if close_vec(&pool.vals[b], &mt.vals, 1e-8) && found_for_mt < mitm_cap {
                        found_for_mt += 1;
                        let wr = &wraps[mt.wrap_idx];
                        let mut w = String::from(wr.prefix);
                        word(&pool, b as u32, &mut w);
                        w.push_str(wr.suffix);
                        let src = format!("wrap:{}", wr.label);
                        report_hit(mt.base_idx, kb + wr.delta, &w, &src, &out_mu, &best_found);
                    }
                }
            }
        }
        let _ = mti;
    }

    // Multi-threaded MITM scan: eml(a, b) = U for all pool entries a and all mitm_targets U.
    let stride = mitm_kmax + 1;
    let hit_counts: Vec<AtomicUsize> = (0..bases.len() * stride).map(|_| AtomicUsize::new(0)).collect();
    let max_inner_k = mitm_targets.iter().map(|t| t.kmax_inner).max().unwrap_or(0);
    let next = AtomicUsize::new(0);
    let done_a = AtomicUsize::new(0);

    std::thread::scope(|sc| {
        for _ in 0..threads {
            let (pool, table, table_index, val00, k_of, mitm_targets, wraps, hit_counts, best_k_dyn, next, done_a, out_mu, best_found) =
                (&pool, &table, &table_index, &val00, &k_of, &mitm_targets, &wraps, &hit_counts, &best_k_dyn, &next, &done_a, &out_mu, &best_found);
            sc.spawn(move || loop {
                let st = next.fetch_add(2048, Ordering::Relaxed);
                if st >= n_pool { break; }
                let end = (st + 2048).min(n_pool);
                for a in st..end {
                    let am = pool.meta[a];
                    if strict && am.ln0 { continue; }
                    let ka = k_of[a] as usize;
                    if ka + 2 > max_inner_k { continue; }
                    let avs = pool.vals[a];
                    if exp_bad(avs[0]) || exp_bad(avs[1]) || exp_bad(avs[2]) || exp_bad(avs[3]) { continue; }
                    let ea = [cexp(avs[0]), cexp(avs[1]), cexp(avs[2]), cexp(avs[3])];

                    for mt in mitm_targets.iter() {
                        let wr = &wraps[mt.wrap_idx];
                        let dyn_cap = best_k_dyn[mt.base_idx].load(Ordering::Relaxed);
                        if ka + 2 + wr.delta > dyn_cap || ka + 2 > mt.kmax_inner { continue; }
                        // Quick rejection on all 4 points before any hash lookup!
                        let w0 = csub(ea[0], mt.vals[0]);
                        if !(w0.im >= -PI - 1e-10 && w0.im < PI + 1e-10) || !w0.re.is_finite() || w0.re > 300.0 || w0.re < -300.0 { continue; }
                        let w1 = csub(ea[1], mt.vals[1]);
                        if !(w1.im >= -PI - 1e-10 && w1.im < PI + 1e-10) || !w1.re.is_finite() || w1.re > 300.0 || w1.re < -300.0 { continue; }
                        let w2 = csub(ea[2], mt.vals[2]);
                        if !(w2.im >= -PI - 1e-10 && w2.im < PI + 1e-10) || !w2.re.is_finite() || w2.re > 300.0 || w2.re < -300.0 { continue; }
                        let w3 = csub(ea[3], mt.vals[3]);
                        if !(w3.im >= -PI - 1e-10 && w3.im < PI + 1e-10) || !w3.re.is_finite() || w3.re > 300.0 || w3.re < -300.0 { continue; }

                        let bq0 = cexp(w0);
                        if !cfinite(bq0) { continue; }
                        let check_b = |b: usize| {
                            let bm = pool.meta[b];
                            if strict && bm.ln0 { return; }
                            let k_inner = ka + k_of[b] as usize + 1;
                            if k_inner > mt.kmax_inner { return; }
                            let k_tot = k_inner + wr.delta;
                            if k_tot > dyn_cap || k_tot > mitm_kmax { return; }
                            let slot = mt.base_idx * stride + k_tot;
                            if hit_counts[slot].load(Ordering::Relaxed) >= mitm_cap { return; }

                            let bvs = pool.vals[b];
                            if !close_c(bvs[0], bq0, 1e-6) { return; }
                            // Check exact eml(a[p], b[p]) == mt.vals[p] on all 4 points!
                            for p in 0..NP {
                                let lb = clog(bvs[p]);
                                let vr = cancelled(ea[p].re - lb.re, ea[p].re, lb.re);
                                let vi = cancelled(ea[p].im - lb.im, ea[p].im, lb.im);
                                if !close_c(c(vr, vi), mt.vals[p], mitm_tol) { return; }
                            }
                            if hit_counts[slot].fetch_add(1, Ordering::Relaxed) < mitm_cap {
                                let mut full = String::from(wr.prefix);
                                word(pool, a as u32, &mut full);
                                word(pool, b as u32, &mut full);
                                full.push('E');
                                full.push_str(wr.suffix);
                                let src = format!("mitm:{}", wr.label);
                                report_hit(mt.base_idx, k_tot, &full, &src, out_mu, best_found);
                            }
                        };

                        let pr = probes_for(bq0.re, tiny);
                        let pi = probes_for(bq0.im, tiny);
                        for ir in 0..pr.n as usize {
                            for ii in 0..pi.n as usize {
                                let (qr, qi) = (pr.k[ir], pi.k[ii]);
                                if qr == 0 && qi == 0 {
                                    let sc00 = bq0.re.abs().max(bq0.im.abs());
                                    let rad = if sc00 < 1e-16 { 1e-3 * sc00 } else { (1e-3 * sc00).max(1e-17) };
                                    let lo = val00.partition_point(|e| e.0 < bq0.re - rad);
                                    let hi = val00.partition_point(|e| e.0 <= bq0.re + rad);
                                    for e in &val00[lo..hi] {
                                        if (e.1 - bq0.im).abs() > rad { continue; }
                                        check_b(e.2 as usize);
                                    }
                                    continue;
                                }
                                let Some(&lo) = table_index.get(&(qr, qi)) else { continue; };
                                let mut j = lo as usize;
                                while j < table.len() && table[j].0 == qr && table[j].1 == qi {
                                    let b = table[j].2 as usize;
                                    j += 1;
                                    check_b(b);
                                }
                            }
                        }
                    }
                }
                let prev = done_a.fetch_add(end - st, Ordering::Relaxed);
                let cur = prev + (end - st);
                if cur / 2_000_000 > prev / 2_000_000 {
                    let _g = out_mu.lock().unwrap();
                    println!(
                        "MITM progress {}/{} ({:.1}%) t={:.1}s",
                        cur, n_pool, 100.0 * cur as f64 / n_pool as f64, started.elapsed().as_secs_f64()
                    );
                    let _ = std::io::stdout().flush();
                }
            });
        }
    });

    println!("\n=== SUMMARY (t={:.1}s) ===", started.elapsed().as_secs_f64());
    let bf = best_found.into_inner().unwrap();
    for (i, bt) in bases.iter().enumerate() {
        match &bf[i] {
            Some((k, fl, sb, xu, w)) => println!("BEST\t{:14}\tK={:<3}\tln0={}\tstrip={}\tx={}\t{}", bt.name, k, fl, sb, xu, w),
            None => println!("BEST\t{:14}\tNONE", bt.name),
        }
    }
}
