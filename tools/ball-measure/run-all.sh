#!/usr/bin/env sh
# Runs every corpus in parallel shards and writes JSON to $1 (default: ./ball-measure-out).
# --ball as-is is the enclosure compare.py reads (candidate balls). The engine scoreboard is run-engine.sh.
# Then: python tools/ball-measure/compare.py $1/*.json
OUT=${1:-ball-measure-out}
mkdir -p "$OUT"
cd "$(dirname "$0")/../.."
npx tsx tools/ball-measure/measure.ts --corpus open --ball as-is --json "$OUT/open.json" &
for k in 0 1; do npx tsx tools/ball-measure/measure.ts --corpus golden --ball as-is --shard $k/2 --json "$OUT/golden-$k.json" & done
for seed in 1 2 3 4; do
  for k in 0 1 2; do npx tsx tools/ball-measure/measure.ts --corpus fuzz --ball as-is --seeds $seed --count 750 --shard $k/3 --json "$OUT/fuzz-s$seed-$k.json" & done
done
wait
