p = 'lib/eml/ball-engine.ts'
s = open(p, encoding='utf8').read()
dbg = '''        {
          const dbg = (x: Ball[] | undefined) => x?.map((q) => `${q.re.exact ? "X" : ""}${q.re.q ? "q" + q.re.q.n + "/" + q.re.q.d : q.re.v.toSignificantDigits(5).toString() + "±" + q.re.r.toSignificantDigits(1).toString()}, ${q.im.exact ? "X" : ""}${q.im.q ? "q" + q.im.q.n + "/" + q.im.q.d : q.im.v.toSignificantDigits(5).toString() + "±" + q.im.r.toSignificantDigits(1).toString()}`).join(" | ");
          const loose = (q: Ball) => !q.im.exact && q.im.q === undefined && q.im.v.abs().lte(q.im.r);
          const ins = WHERE;
          if (OUT.some(loose) && !ins.some((c) => c.some(loose))) console.error("IM0 at", n.id, "kind", KIND, ins.map(dbg).join(" ; "), " ->", dbg(OUT));
        }
'''
a = "        const res = gate(a, b);\n"
s = s.replace(a, a + dbg.replace("WHERE", "[a, b]").replace("OUT", "res").replace("KIND", '"gate"'), 1)
a = "        if (direct && direct.length > 0 && direct.length <= MAX_BRANCHES) {\n"
s = s.replace(a, a + dbg.replace("WHERE", "[xs ?? [], ys ?? []]").replace("OUT", "direct").replace("KIND", "op.op"), 1)
open(p, 'w', encoding='utf8').write(s)
