/**
 * Shortest known words, against the literature.
 *
 * The paper's numbers are Table 4 of Andrzej Odrzywołek, "All elementary functions from a
 * single operator", arXiv 2603.21852v2: the EML compiler's RPN length, and the direct
 * exhaustive search. A search entry in parentheses there is the length without the extended
 * reals (±∞); "> n" means the search timed out with no word up to length n. The other
 * figures are construction costs printed by eml-eval (github.com/pveierland/eml-eval, quoted
 * in the Hacker News discussion of the paper) and exp-minus-log (pypi.org/project/exp-minus-log).
 * Our words are the stored words in best-known.json, each with a Lean proof (check 112).
 */

export type PaperEntry = {
  /** EML compiler RPN length. */
  compiler: number;
  /** Direct search length, or the length the search reached when it timed out. */
  search: number;
  /** The search timed out: no word up to `search`. */
  timedOut?: boolean;
  /** Direct search without ±∞, when the paper gives one. */
  searchNoInf?: number;
};

export type ConstantRecord = {
  label: string;
  /** Stored word ids: the shortest one first. */
  ours: string[];
  /** A shortest word without ln 0 that is not a stored id (written out). */
  oursNoLn0Word?: string;
  paper: PaperEntry;
  elsewhere?: string;
};

export const CONSTANT_RECORDS: ConstantRecord[] = [
  { label: "0", ours: ["0"], paper: { compiler: 7, search: 7, searchNoInf: 7 } },
  { label: "−1", ours: ["-1"], oursNoLn0Word: "11111EEE1EE11E1EE", paper: { compiler: 17, search: 15, searchNoInf: 17 }, elsewhere: "17 (eml-eval)" },
  { label: "2", ours: ["2"], paper: { compiler: 27, search: 19, searchNoInf: 19 }, elsewhere: "27 (eml-eval)" },
  { label: "−2", ours: ["-2"], paper: { compiler: 43, search: 27, searchNoInf: 27 }, elsewhere: "43 (eml-eval)" },
  { label: "1/2", ours: ["1/2", "1/2-strict"], paper: { compiler: 91, search: 29, searchNoInf: 35 } },
  { label: "−1/2", ours: ["-1/2", "-1/2-strict"], paper: { compiler: 107, search: 31, searchNoInf: 37 } },
  { label: "2/3", ours: ["2/3"], paper: { compiler: 143, search: 39, searchNoInf: 39 } },
  { label: "−2/3", ours: ["-2/3", "-2/3-strict"], paper: { compiler: 159, search: 45, searchNoInf: 47 } },
  { label: "√2", ours: ["sqrt2"], paper: { compiler: 165, search: 47, timedOut: true }, elsewhere: "85 (eml-eval)" },
  { label: "i", ours: ["i", "i-strict"], paper: { compiler: 131, search: 55, timedOut: true }, elsewhere: "75 (eml-eval)" },
  { label: "e", ours: ["e"], paper: { compiler: 3, search: 3 } },
  { label: "π", ours: ["pi", "pi-strict"], paper: { compiler: 193, search: 53, timedOut: true }, elsewhere: "153 (eml-eval), 233 (exp-minus-log)" },
];

export type OperatorRecord = {
  label: string;
  /** The expression the compiler builds for variables (the key, or what you type). */
  source: string;
  /** The Lean theorem about that circuit. */
  proof: string;
  /** A shorter word and where it is exact. */
  short?: { word: string; when: string };
  paper: PaperEntry;
};

export const OPERATOR_RECORDS: OperatorRecord[] = [
  { label: "x − y", source: "x-y", proof: "Eml.AppSub.appSub_correct", short: { word: "11xE1EEy1EE", when: "−π ≤ Im y < π" }, paper: { compiler: 83, search: 11, searchNoInf: 11 } },
  { label: "x + y", source: "x+y", proof: "Eml.AppOps.add_correct", short: { word: "1111y1EEE1EEx1EE1EE", when: "−π < Im(x + y) ≤ π, y ≠ e + 2πik" }, paper: { compiler: 27, search: 19, searchNoInf: 19 } },
  { label: "x × y", source: "x*y", proof: "Eml.AppOps.mul_correct", paper: { compiler: 41, search: 17, searchNoInf: 17 } },
  { label: "x / y", source: "x/y", proof: "Eml.AppOps.div_correct", paper: { compiler: 105, search: 17, searchNoInf: 17 } },
  { label: "xʸ", source: "x^y", proof: "Eml.AppOps.pow_correct", paper: { compiler: 49, search: 25 } },
  { label: "log_y x", source: "log(y,x)", proof: "Eml.AppOps.logBase_correct", paper: { compiler: 117, search: 29 } },
  { label: "(x + y)/2", source: "avg(x,y)", proof: "Eml.AppOps.avg_correct", short: { word: "111111111EEE1EE11EE1EEEE1EE11111y1EEE1EEx1EE1EEE1EE1E", when: "as x + y above, no ln 0 (beats K 63)" }, paper: { compiler: 287, search: 27, timedOut: true } },
  { label: "hypot(x, y)", source: "hypot(x,y)", proof: "Eml.AppOps.hypot_real_correct", short: { word: "111111111EEE1EE11EE1EEEE1EE11111111111yEE1EEyE1EE1E1EEE1EE1111xEE1EExE1EE1E1EE1EEE1EEE1EE1E1E", when: "−π < Im(x² + y²) ≤ π, no ln 0" }, paper: { compiler: 921, search: 93, timedOut: true } },
  { label: "σ(x)", source: "sigma(x)", proof: "Eml.AppOps.sigma_correct", short: { word: "11xE1EEx11111E1EEEE11EE1EEE1E", when: "x ≠ 0, 1 + e^(−x) ≠ 0, through ln 0 (compiler K 33 strict)" }, paper: { compiler: 503, search: 29 } },
  { label: "sinh x", source: "sinh(x)", proof: "Eml.AppOps.sinh_correct", short: { word: "111111111EEE1EE11EE1EEEE1EE1x11111E1EEEEx1EE1E1EEE1EE1E", when: "x ≠ i·kπ, through ln 0 (strict K 57)" }, paper: { compiler: 2369, search: 55 } },
  { label: "cosh x", source: "cosh(x)", proof: "Eml.AppOps.cosh_correct", short: { word: "111111111EEE1EE11EE1EEEE1EE1x111x1EEE1EE1x11EEE1EE11EE1EEE1EE1E", when: "cosh x ≠ 0, no ln 0" }, paper: { compiler: 2579, search: 63 } },
  { label: "tanh x", source: "tanh(x)", proof: "Eml.AppOps.tanh_correct", short: { word: "111x111x1EEE1EE1x11EEE1EE11EE1EEEE1EE1x11111E1EEEEx1EE1E1EEE1EE1E", when: "|Im x| < π/2, x ≠ 0, through ln 0 (strict K 67)" }, paper: { compiler: 831, search: 65 } },
  { label: "x³", source: "x^3", proof: "Eml.AppOps.cube_correct", short: { word: "111111xEE1EExEE1EExE1EE1E", when: "x ≠ 0, e − ln x ≠ 0, e − 2 ln x ≠ 0, no ln 0" }, paper: { compiler: 53, search: 25 } },
  { label: "−x", source: "-x", proof: "Eml.AppOps.neg_correct", short: { word: "11111E1EEEEx1EE", when: "−π ≤ Im x < π, through ln 0" }, paper: { compiler: 57, search: 15 } },
  { label: "1/x", source: "1/x", proof: "Eml.AppOps.inv_correct", short: { word: "11111E1EEEExE1E", when: "x ≠ 0, through ln 0" }, paper: { compiler: 65, search: 15 } },
  { label: "x − 1", source: "x-1", proof: "Eml.AppOps.subOne_correct", short: { word: "11xE1EE11EE", when: "every x (exact; a float carries a tiny imaginary part for x < 0)" }, paper: { compiler: 43, search: 11 } },
  { label: "x + 1", source: "x+1", proof: "Eml.AppOps.addOne_correct", short: { word: "111111EEE1EEx1EE1EE", when: "−π < Im x ≤ π" }, paper: { compiler: 27, search: 19 } },
  { label: "2x", source: "2*x", proof: "Eml.AppOps.twoMul_correct", short: { word: "1111x1EEE1EEx1EE1EE", when: "−π/2 < Im x ≤ π/2, x ≠ e + 2πik" }, paper: { compiler: 131, search: 19 } },
  { label: "x/2", source: "x/2", proof: "Eml.AppOps.divTwo_correct", paper: { compiler: 131, search: 27 } },
  { label: "√x", source: "sqrt(x)", proof: "Eml.AppOps.sqrt_correct", paper: { compiler: 139, search: 43 } },
  { label: "x²", source: "x^2", proof: "Eml.AppOps.sq_correct", short: { word: "1111xEE1EExE1EE1E", when: "every finite complex x (up to the sign of zero)" }, paper: { compiler: 75, search: 17 } },
  { label: "eˣ", source: "exp(x)", proof: "Eml.AppOps.exp_correct", paper: { compiler: 3, search: 3 } },
  { label: "ln x", source: "ln(x)", proof: "Eml.AppOps.ln_correct", paper: { compiler: 7, search: 7 } },
];

/** The paper's search entry as printed: "27", "29 (35)", "> 47". */
export function paperSearchText(p: PaperEntry): string {
  if (p.timedOut) return `> ${p.search}`;
  return p.searchNoInf !== undefined && p.searchNoInf !== p.search ? `${p.search} (${p.searchNoInf})` : String(p.search);
}

const LEAN_FILE: Record<string, string> = {
  AppSub: "AppSub.lean",
  AppOps: "AppOps.lean",
  AppMore: "AppMore.lean",
  AppAsin: "AppAsin.lean",
  AppMinMax: "AppMinMax.lean",
};

/** GitHub link to the Lean file that holds `theorem` (Eml.<Module>.<name>). */
export function leanFileUrl(theorem: string): string {
  const leanModule = theorem.split(".")[1] ?? "";
  const file = LEAN_FILE[leanModule] ?? "";
  return `https://github.com/benskott42/eml-and-one/blob/main/formal/lean/Eml/${file}`;
}

type C = { re: number; im: number };

/**
 * A word's float value with the log inside eml on the lower cut (this calculator) or the
 * principal branch (the paper), ln 0 = −∞ and exp(−∞) = 0 in both. Only a word that crosses the
 * negative real axis exactly can differ; the imaginary-unit words give the conjugate.
 */
export function wordValue(word: string, principal: boolean): C | null {
  const exp = (z: C): C => {
    if (z.re === -Infinity) return { re: 0, im: 0 };
    const m = Math.exp(z.re);
    return z.im === 0 ? { re: m, im: 0 } : { re: m * Math.cos(z.im), im: m * Math.sin(z.im) };
  };
  const log = (z: C): C => {
    if (z.re === 0 && z.im === 0) return { re: -Infinity, im: 0 };
    let arg = Math.atan2(z.im === 0 ? 0 : z.im, z.re);
    if (!principal && arg === Math.PI) arg = -Math.PI;
    return { re: Math.log(Math.hypot(z.re, z.im)), im: arg };
  };
  const stack: C[] = [];
  for (const ch of word) {
    if (ch === "1") stack.push({ re: 1, im: 0 });
    else if (ch === "E") {
      const b = stack.pop();
      const a = stack.pop();
      if (!a || !b) return null;
      const e = exp(a);
      const l = log(b);
      stack.push({ re: e.re - l.re, im: e.im - l.im });
    } else return null;
  }
  return stack.length === 1 ? (stack[0] ?? null) : null;
}

/** Whether a closed word has the same value on the principal branch as on this calculator's lower cut. */
export function sameOnPrincipalBranch(word: string): boolean {
  const lower = wordValue(word, false);
  const principal = wordValue(word, true);
  if (!lower || !principal) return false;
  const close = (x: number, y: number) => x === y || Math.abs(x - y) <= 1e-9 * Math.max(1, Math.abs(x));
  return close(lower.re, principal.re) && close(lower.im, principal.im);
}
