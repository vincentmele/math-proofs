#!/bin/bash
# Every log is produced by the binary x270 built from this directory (go build -o x270 .).
set -u
L=logs
./x270 -part selftest > $L/selftest.log 2>&1
./x270 -part iiicross -a 2,3,5,7,12,13,19,20,24,27,33,44,117 -m 240 > $L/iiicross.log 2>&1
./x270 -part starcross -a 2,3,5,7,12,13,18,20,24,27,33,44,117 -m 160 > $L/starcross.log 2>&1
./x270 -part table > $L/table.log 2>&1
./x270 -part named > $L/named.log 2>&1
./x270 -part remH > $L/remH.log 2>&1
./x270 -part recipe -a 2,3,5,7,12,13,18,20,21,27,33,45,117 -m 120 > $L/recipe.log 2>&1
# census A: the bases and ranges of the first program (stable/first/), no coarsening shortcut
./x270 -part census -a 2,3,5,7,13,18,21 -m 300 -noshort -cap 60000 > $L/censusA1.log 2>&1
./x270 -part census -a 6,10,11,15,29,45 -m 200 -noshort -cap 600000 > $L/censusA2.log 2>&1
# census B: bases the first program did not test, no shortcut
./x270 -part census -a 4,9,12,17,19,20,24,27,28 -m 300 -noshort -cap 60000 > $L/censusB.log 2>&1
# census C: larger bases (shortcut of Lemma 1), and the two classes of section 4.1
./x270 -part census -a 33 -m 850 -cap 100000 > $L/censusC1.log 2>&1
./x270 -part census -a 44,52,63,65,99,117 -m 200 -cap 4000000 > $L/censusC2.log 2>&1
./x270 -part census -a 175 -m 150 -cap 11000000 > $L/censusC3.log 2>&1
# census D: larger bases, small m, no shortcut
./x270 -part census -a 33,44,52,117 -m 80 -noshort -cap 4000000 > $L/censusD.log 2>&1
./x270 -part random -m 5000 > $L/random.log 2>&1
for f in $L/*.log; do echo "$(basename $f): $(tail -1 $f)"; done
