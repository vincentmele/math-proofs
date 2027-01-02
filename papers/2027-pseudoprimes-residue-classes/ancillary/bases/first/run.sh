#!/bin/bash
# Reproduce every log in logs/ (run from a copy of this folder).
set -u
/usr/local/go/bin/go build -o x271 . || exit 1
H=""   # the heavy parts ran under a wrapper that limited memory to 3 GB
mkdir -p logs
./x271 -part selftest > logs/selftest.log 2>&1
$H ./x271 -part census -bases 2-60 -mmax 400 > logs/census-a.log 2>&1
$H ./x271 -part census -bases 2-100 -mmax 1000 > logs/census-b.log 2>&1
$H ./x271 -part census -bases 6,10,11,15,19,22,23,26,34,35 -mmax 3200 > logs/census-c.log 2>&1
$H ./x271 -part census -bases 101-200 -mmax 600 > logs/census-d.log 2>&1
$H ./x271 -part census -bases 2,4,8,9,16,17,25,32,36,41,49,64,68,73,81,89,97,98,100 -mmax 3000 > logs/census-true.log 2>&1
$H ./x271 -part census -bases 113,121,128,137,144,164,169,193,196 -mmax 1500 > logs/census-true2.log 2>&1
$H ./x271 -part random -amax 1000 -mmax 20000 > logs/random.log 2>&1
$H ./x271 -part families -amax 1000 -qmax 2000000 > logs/families.log 2>&1
$H ./x271 -part kill -bases 2-100 -mmax 300 -tmax 30 > logs/kill.log 2>&1
$H ./x271 -part kill -bases 101-200 -mmax 300 -tmax 30 > logs/kill-b.log 2>&1
$H ./x271 -part kill -bases 33,65,99,117 -mmax 1000 -tmax 30 > logs/kill-c.log 2>&1
$H ./x271 -part killfam -bases 2-200 -tmax 30 -qmax 2000000 > logs/killfam.log 2>&1
$H ./x271 -part minmod -bases 2-100 -mmax 25000 > logs/minmod.log 2>&1
# the paper's Remark 4.5 table, recomputed (compare with the printed rows)
(for spec in 2:300 3:300 5:200 6:200 7:300 10:150 11:150 13:150 15:150 18:200 21:200 29:150 45:150; do a=${spec%:*}; M=${spec#*:}; ./x271 -part census -bases $a -mmax $M -threads 1 | grep -E "^  $a \|" | awk -F'|' -v M=$M '{printf "a=%s M=%s even classes=%s (i)-(iii)=%s failing=%s\n",$1,M,$3,$4,$6}'; done) > logs/table269.log
for c in "45 72 180" "3 26 104" "33 74 814" "117 8 52" "18 54 144" "6 38 304" "11 794 3176" "27 218 872"; do set -- $c; ./x271 -part one -amax $1 -r $2 -mmax $3 -tmax 36 | grep -v PASSED; done > logs/examples.log
# the census counts of stable/second/ of classes with (i)-(iii) killed below Theorem A's level (= failing classes)
(for spec in 3:300 5:300 7:300 13:300 18:300 21:300 29:200 45:200 2:300 6:200 10:200 11:200 15:200 12:300 20:300; do a=${spec%:*}; M=${spec#*:}; ./x271 -part census -bases $a -mmax $M -threads 1 | grep -E "^  $a \|" | awk -F'|' -v M=$M '{printf "a=%s m<=%s failing=%s\n",$1,M,$6}'; done) > logs/rt270cmp.log
for f in logs/*.log; do echo "$f: $(tail -1 $f)"; done
