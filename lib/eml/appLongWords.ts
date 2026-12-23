/**
 * Words too long to keep in `APP_WORDS` (lib/eml/export.ts): the compiler's arcsin, arccos and
 * arsinh circuits for a variable (14 871, 104 475 and 22 517 tokens), and min, max for reals
 * (4 433, 4 447). formal/lean/Eml/AppAsin.lean and AppMinMax.lean build each one from proved
 * words (`Tok.subst`) and prove what it computes. The length and a cyrb53 hash (lib/eml/hash.ts)
 * pin each word: check 115 fails if the compiler's word changes, and the Lean bridge has Lean
 * compare the list it builds with the compiler's word, token for token.
 */
export const APP_LONG_WORDS: Readonly<Record<string, { source: string; length: number; hash: string; lean: string }>> = {
  asin: { source: "asin(x)", length: 14871, hash: "#1rky5o311andqt", lean: "Eml.AppAsin.asinToks" },
  acos: { source: "acos(x)", length: 104473, hash: "#fq4w4c1bwz1fm", lean: "Eml.AppAsin.acosToks" },
  asinh: { source: "asinh(x)", length: 22517, hash: "#1j83t5yug5rpd", lean: "Eml.AppAsin.asinhToks" },
  min: { source: "min(x,y)", length: 4433, hash: "#m2qbi0z5t3ms", lean: "Eml.AppMinMax.minToks" },
  max: { source: "max(x,y)", length: 4447, hash: "#1u0xd61mu8oyh", lean: "Eml.AppMinMax.maxToks" },
};
