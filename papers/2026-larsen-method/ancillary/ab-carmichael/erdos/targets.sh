#!/bin/bash
# Erdős-construction search in the sparse classes, then the PARI check. Arg: build dir with erdos binary.
E=$1/erdos; W=$(cd "$(dirname "$0")" && pwd); OUT=$2; mkdir -p $OUT
S1=5,7,11,13,17,19,23,29; S2=7,11,13,17,19,23,29,31; S3=11,13,17,19,23,29,31,37
run() { # name a b g0 parity S class-residue class-modulus
  echo "== $1: (a,b) = ($2,$3), g0 = $4, parity $5, S = $6, stated class $7 mod $8"
  $E -a $2 -b $3 -g0 $4 -parity $5 -S $6 -max 3 > $OUT/$1.txt 2> $OUT/$1.err; grep solutions $OUT/$1.err
  { printf 'INF="%s";\nA=%s;\nB=%s;\nCR=%s;\nCM=%s;\n' $OUT/$1.txt $2 $3 $7 $8; cat $W/verify_big.gp; } > $OUT/$1.gp
  gp -q $OUT/$1.gp < /dev/null
}
run carm11     1  1 1 1 $S1 11 12      # Carmichael numbers = 11 mod 12 (positive control: exist below 2^64)
run carm3mod36 1  1 3 0 $S1 3 36      # Carmichael numbers = 3 mod 36
run lc1        -1 -1 1 -1 $S1 1 12    # Lucas-Carmichael numbers = 1 mod 12 (positive control: two below 1e10)
run a208728_1  1 -1 1 0 $S1 1 12      # (1,-1) = 1 mod 12: none below 1e10
run p1_3_1     1  3 1 0 $S1 1 12      # (1,3) = 1 mod 12: none below 1e10
run p1_m3_11   1 -3 1 1 $S1 11 12      # (1,-3) = 11 mod 12: none below 1e10
run pm1_3_1    -1 3 1 -1 $S1 1 12     # (-1,3) = 1 mod 12: none below 1e10
run p1_5_3     1  5 3 0 $S2 3 36      # (1,5) = 3 mod 36: none below 1e10
run p1_9_11    1  9 1 1 $S1 11 12      # (1,9) = 11 mod 12: one below 1e10
run p1_m9_1    1 -9 1 0 $S1 1 12      # (1,-9) = 1 mod 12: none below 1e10
run p1_15_1    1 15 1 0 $S2 1 12      # (1,15) = 1 mod 12: none below 1e10
run pm1_m9_1   -1 -9 1 -1 $S1 1 12    # (-1,-9) = 1 mod 12: none below 1e10
run pm1_45_1   -1 45 1 -1 $S2 1 12    # (-1,45): b = 9 mod 12, forced 1 mod 12; not sparse (control of the method)
run p1_35_11   1 35 1 1 $S3 11 12      # (1,35) = 11 mod 12 ... b = 11 mod 12 (N4,N3 class is 1 mod 12; 11 is not N4): control
run p1_35_1    1 35 1 0 $S3 1 12      # (1,35) = 1 mod 12: none below 1e10
