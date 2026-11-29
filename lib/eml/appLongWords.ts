/**
 * Words too long to keep in `APP_WORDS` (lib/eml/export.ts): the compiler's arcsin, arccos and
 * arsinh circuits for a variable (24 503, 319 227 and 38 197 tokens), and min, max for reals
 * (16 681, 16 771). formal/lean/Eml/AppAsin.lean and AppMinMax.lean build each one from proved
 * words (`Tok.subst`) and prove what it computes. The length and a cyrb53 hash (lib/eml/hash.ts)
 * pin each word: check 115 fails if the compiler's word changes, and the Lean bridge has Lean
 * compare the list it builds with the compiler's word, token for token.
 */
export const APP_LONG_WORDS: Readonly<Record<string, { source: string; length: number; hash: string; lean: string }>> = {
  asin: { source: "asin(x)", length: 24503, hash: "#11fo86f1xs1fe1", lean: "Eml.AppAsin.asinToks" },
  acos: { source: "acos(x)", length: 319227, hash: "#9r9o2j1bwxha1", lean: "Eml.AppAsin.acosToks" },
  asinh: { source: "asinh(x)", length: 38197, hash: "#1unnj6j1e9erem", lean: "Eml.AppAsin.asinhToks" },
  min: { source: "min(x,y)", length: 16681, hash: "#1f19uslf1y3jb", lean: "Eml.AppMinMax.minToks" },
  max: { source: "max(x,y)", length: 16771, hash: "#1jrxyz2jp7hg3", lean: "Eml.AppMinMax.maxToks" },
};
