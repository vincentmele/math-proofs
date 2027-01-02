#!/bin/bash
# Regenerate every log. Run from a copy of this folder.
# The heavy parts ran under a wrapper that limited memory to 3 GB (8 threads).
set -e
H=""
L=${LOGDIR:-logs}
mkdir -p "$L"
/usr/local/go/bin/go version > "$L/version.txt"
/usr/local/go/bin/go build -o rt271 .
sha256sum *.go run.sh go.mod > "$L/sha256.txt"
./rt271 selftest            > "$L/selftest.log" 2>&1
./rt271 named               > "$L/named.log" 2>&1
./rt271 families 1000       > "$L/families.log" 2>&1
./rt271 random 200000 1000 20000 > "$L/random.log" 2>&1
HEAVY_MEM_GB=3 HEAVY_THREADS=8 $H ./rt271 census 2 200 1600        > "$L/census-a.log" 2>&1
HEAVY_MEM_GB=3 HEAVY_THREADS=8 $H ./rt271 census 201 1000 400      > "$L/census-b.log" 2>&1
HEAVY_MEM_GB=3 HEAVY_THREADS=8 $H ./rt271 census 2 1000 3000 onlyTrue > "$L/census-true.log" 2>&1
HEAVY_MEM_GB=3 HEAVY_THREADS=8 $H ./rt271 least 100 25000          > "$L/least.log" 2>&1
HEAVY_MEM_GB=3 HEAVY_THREADS=1 $H ./rt271 kill 2 200 300 30        > "$L/kill-a.log" 2>&1
HEAVY_MEM_GB=3 HEAVY_THREADS=1 $H ./rt271 killlist 1000 30 33 45 65 99 117 > "$L/kill-b.log" 2>&1
grep -h 'PASSED\|FAILED\|failures\|MISMATCH\|mismatches' "$L"/*.log
