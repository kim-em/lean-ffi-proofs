#!/bin/bash
# usage: run.sh File.lean  -- runs lake env lean under memory cap, timing
f=$1
cd /var/tmp/intake-speed/bridge
td=$(mktemp -d -p /var/tmp)
LAKE_ARTIFACT_CACHE=false TMPDIR=$td LEAN_NUM_THREADS=16 nice systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 /usr/bin/time -v lake lean scratch/$f > scratch/$f.out 2>&1
echo "$td" > scratch/$f.tmpdir
grep -E "Elapsed|Maximum resident|User time" scratch/$f.out
