#!/bin/bash
# Run construct.gp for all 60 pairs, m <= MMAX, in 4 parallel gp processes. Args: MMAX OUTDIR [extra gp line]
MMAX=$1; OUT=$2; EXTRA=$3
W=$(cd "$(dirname "$0")" && pwd)
mkdir -p $OUT
G1="[[1,1],[-1,1],[1,-1],[-1,-1],[1,3],[-1,3],[1,-3],[-1,-3],[1,5],[-1,5],[1,-5],[-1,-5],[1,7],[-1,7],[1,-7]]"
G2="[[-1,-7],[1,9],[-1,9],[1,-9],[-1,-9],[1,11],[-1,11],[1,-11],[-1,-11],[1,13],[-1,13],[1,-13],[-1,-13],[1,15],[-1,15]]"
G3="[[1,-15],[-1,-15],[1,17],[-1,17],[1,-17],[-1,-17],[1,19],[-1,19],[1,-19],[-1,-19],[1,21],[-1,21],[1,-21],[-1,-21],[1,25]]"
G4="[[-1,25],[1,-25],[-1,-25],[1,27],[-1,27],[1,-27],[-1,-27],[1,35],[-1,35],[1,-35],[-1,-35],[1,45],[-1,45],[1,-45],[-1,-45]]"
i=0
RUNGROUPS=${RUNGROUPS:-1234}
for G in "$G1" "$G2" "$G3" "$G4"; do
  i=$((i+1))
  case $RUNGROUPS in *$i*) ;; *) continue;; esac
  rm -f $OUT/w$i.gp
  { printf 'PAIRS=%s;\nMMAX=%s;\nOUTF="%s/w%d.gp";\n%s\n' "$G" "$MMAX" "$OUT" $i "$EXTRA"; cat $W/construct.gp; printf 'run();\n'; } > $OUT/run$i.gp
  ( gp -q $OUT/run$i.gp < /dev/null > $OUT/run$i.log 2>&1 ) &
done
wait
cat $OUT/run?.log | grep classes
