#!/usr/bin/env sh
# Today's engine and the flagged ball engine (lib/eml/ball-report.ts), every corpus, parallel shards.
# Then: python tools/ball-measure/scoreboard.py $1/*.json
OUT=${1:-ball-engine-out}
shift 2>/dev/null
# Extra flags (for example --no-today) pass through to measure.ts.
X="$@"
mkdir -p "$OUT"
cd "$(dirname "$0")/../.."
npx tsx tools/ball-measure/measure.ts --corpus open --ball engine $X --json "$OUT/open.json" &
for k in 0 1 2; do npx tsx tools/ball-measure/measure.ts --corpus golden --ball engine $X --shard $k/3 --json "$OUT/golden-$k.json" & done
for seed in 1 2 3 4; do
  for k in 0 1 2; do npx tsx tools/ball-measure/measure.ts --corpus fuzz --ball engine $X --seeds $seed --count 750 --shard $k/3 --json "$OUT/fuzz-s$seed-$k.json" & done
done
wait
