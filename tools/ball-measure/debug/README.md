# Ball engine debug recipes

Temporary instrumentation for tracing why the ball engine refuses a circuit. Each patch edits `lib/eml/ball-engine.ts` in place. Back the file up first, and restore it afterwards. Never commit a patched engine.

```sh
cp lib/eml/ball-engine.ts /tmp/ball-engine.bak
python tools/ball-measure/debug/patch_dbg2.py      # or patch_dbg.py
npx tsx tools/ball-measure/debug/enclose.mts "asin(tanh(0.5))" 2>&1 | grep -m6 "IM0\|STRADDLE"
cp /tmp/ball-engine.bak lib/eml/ball-engine.ts
```

- `patch_dbg2.py` prints `IM0` at the first gate or recognized operation word whose result has an imaginary part that is a ball containing 0 when none of its inputs has one. That is where an exact 0 was lost.
- `patch_dbg.py` prints `STRADDLE` each time a log takes both banks of the cut (the rectangle meets the negative real axis).
- `enclose.mts` prints the raw enclosure at 120 and 240 digits.
- `BALL_DEBUG=1` (no patch needed) prints the stack of any enclosure failure.

The undecided-class trace in `docs/design/ball-measure.md` (`asin(tanh(0.5))`, nodes 255 and 263) was made this way.
