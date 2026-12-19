/**
 * What is proved about each operator key's circuit, and the shortest known word for the
 * same operation with the inputs where that shorter word is exact.
 *
 * `proof` names the Lean theorem (formal/lean/Eml/App*.lean) about the exact circuit the key
 * presses for variables; check 117 compares each key's circuit with the word that theorem is
 * about. `short` is a shorter word that is exact only on part of ℂ (or needs ln 0 = −∞), as in
 * Table 4 of Odrzywołek, arXiv 2603.21852, whose direct search found most of them.
 */
export type OpNote = {
  /** The Lean theorem about this key's circuit, or null when it is not proved yet. */
  proof: string | null;
  /** The inputs that theorem covers, in a few words. */
  proves: string;
  /** A shorter word and where it is exact, when one is known. */
  short?: { word: string; when: string };
};

export const OP_NOTES: Readonly<Record<string, OpNote>> = {
  add: {
    proof: "Eml.AppOps.add_correct",
    proves: "exact for all complex x, y",
    short: { word: "1111y1EEE1EEx1EE1EE", when: "−π < Im(x + y) ≤ π and y ≠ e + 2πik" },
  },
  sub: {
    proof: "Eml.AppSub.appSub_correct",
    proves: "exact for all complex x, y",
    short: { word: "11xE1EEy1EE", when: "−π ≤ Im y < π" },
  },
  mul: { proof: "Eml.AppOps.mul_correct", proves: "exact for all complex x, y (up to the sign of zero)" },
  div: { proof: "Eml.AppOps.div_correct", proves: "exact for y ≠ 0 (up to the sign of zero)" },
  pow: { proof: "Eml.AppOps.pow_correct", proves: "the principal x^y for x ≠ 0" },
  log: { proof: "Eml.AppOps.logBase_correct", proves: "log y / log x for x, y ≠ 0, x ≠ 1" },
  avg: {
    proof: "Eml.AppOps.avg_correct",
    proves: "exact for all complex x, y",
    short: { word: "11111111y1EEE1EEx1EE1EEEE1EE111E11111E1EEEE11E1E1EE1EEE1EE1EE1E", when: "−π < Im(x + y) ≤ π and y ≠ e + 2πik" },
  },
  hypot: { proof: "Eml.AppOps.hypot_correct", proves: "the principal √(x² + y²) for all complex x, y" },
  exp: { proof: "Eml.AppOps.exp_correct", proves: "exact for all complex x" },
  ln: { proof: "Eml.AppOps.ln_correct", proves: "the principal ln x for x ≠ 0, and −∞ at 0" },
  sqrt: { proof: "Eml.AppOps.sqrt_correct", proves: "the principal √x for all complex x" },
  sqr: { proof: "Eml.AppOps.mul_correct", proves: "x · x for all complex x, up to the sign of zero (the mul word with x in both places)" },
  inv: {
    proof: "Eml.AppOps.inv_correct",
    proves: "exact for x ≠ 0",
    short: { word: "11111E1EEEExE1E", when: "x ≠ 0, through ln 0 = −∞" },
  },
  minus: {
    proof: "Eml.AppOps.neg_correct",
    proves: "exact for all complex x (up to the sign of zero)",
    short: { word: "11111E1EEEEx1EE", when: "−π ≤ Im x < π, through ln 0 = −∞" },
  },
  sin: { proof: "Eml.AppOps.sin_correct", proves: "Complex.sin for all complex x, up to the sign of zero" },
  cos: { proof: "Eml.AppOps.cos_correct", proves: "Complex.cos for all complex x" },
  tan: { proof: "Eml.AppOps.tan_correct", proves: "Complex.tan where cos x ≠ 0" },
  sinh: { proof: "Eml.sinh_correct'", proves: "Complex.sinh for all complex x" },
  cosh: { proof: "Eml.cosh_correct'", proves: "Complex.cosh for all complex x" },
  tanh: { proof: "Eml.AppOps.tanh_correct", proves: "Complex.tanh where e^(2x) + 1 ≠ 0" },
  arctan: { proof: "Eml.AppOps.arctan_correct", proves: "−i·Log(√(1 + ix)/√(1 − ix)) for x ≠ ±i, with no signed zero. On the imaginary-axis cuts the calculator follows C99 Annex G, which can be the other side" },
  sigma: { proof: "Eml.AppOps.sigma_correct", proves: "1/(1 + e^(−x)) where that is finite" },
  arcsin: { proof: "Eml.AppAsin.asin_correct", proves: "−i·Log(i·x + √(1 − x)·√(1 + x)), with no signed zero, which inverts sin, and Real.arcsin on [−1, 1]. For real x > 1 the calculator takes C99 Annex G's +0 side instead (asin 2 = 1.5708 + 1.3170i)" },
  arccos: { proof: "Eml.AppAsin.acos_correct", proves: "π/2 minus that arcsin formula, with no signed zero, which inverts cos, and Real.arccos on [−1, 1]. For real x > 1 the calculator takes C99 Annex G's +0 side instead (acos 2 = −1.3170i)" },
  arsinh: { proof: "Eml.AppAsin.asinh_correct", proves: "Log(x + √(1 − ix)·√(1 + ix)), with no signed zero, which inverts sinh, and Real.arsinh on reals. On the imaginary-axis cuts the calculator follows C99 Annex G, which can be the other side" },
};

/** One line for a key's tooltip: what Lean proves about its circuit, and the shortest known word. */
export function opNoteText(id: string): string | null {
  const note = OP_NOTES[id];
  if (!note) return null;
  const proof = note.proof ? `Lean: ${note.proves}.` : "Its proof in Lean is not done yet.";
  const short = note.short ? ` Shortest known: K ${note.short.word.length} when ${note.short.when}.` : "";
  return `${proof}${short}`;
}
