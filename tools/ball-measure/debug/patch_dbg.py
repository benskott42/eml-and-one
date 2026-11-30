p = 'lib/eml/ball-engine.ts'
s = open(p, encoding='utf8').read()
a = "      // The rectangle meets the negative real axis, where Arg jumps from π to −π."
s = s.replace(a, a + "\n      console.error('STRADDLE', y.re.v.toSignificantDigits(8).toString(), y.re.r.toString(), y.re.exact, y.im.v.toSignificantDigits(5).toString(), y.im.r.toString(), y.im.exact, y.im.q ? 'q' : '', 'key', y.key);")
open(p, 'w', encoding='utf8').write(s)
