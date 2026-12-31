#!/bin/bash
# Build the PARI data files for census-check.gp from the Go census outputs. Args: census dir, MC (100 or 300).
# Writes, in DIR/c$MC/: lists.gp, w100data.gp (the witnesses, despite the name), go100.gp (the Go counts), and
# copies wcheck.gp and census-check.gp (with MC prepended).
C=$1; MC=$2; W=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p $C/c$MC && cd $C/c$MC
awk '{s=$0; i=index(s,"["); j=index(s,"]"); inner=substr(s,i+1,j-i-1); gsub(/ /,",",inner);
  printf "%s[%s,%s,%s,%s,%s,%d,[%s]]", (NR>1?",":"W=["), $1,$2,$3,$4,$5, ($6=="odd"), inner} END{print "];"}' \
  $C/w$MC.txt > w100data.gp
awk 'NR>2{printf "%s[%s,%s,%s,%s,%s,%s,%s]", (NR>3?",":"GO=["), $1,$2,$4,$5,$6,$8,$9} END{print "];"}' \
  $C/census$MC.txt > go100.gp
{ printf 'LISTS=['; first=1; for f in $W/abcsieve/list1e10/ab_*.txt; do ab=${f##*/ab_}; ab=${ab%.txt}; a=${ab%_*}; b=${ab#*_};
  [ $first = 1 ] || printf ','; first=0; printf '[%s,%s,[' $a $b; cut -d' ' -f1 $f | paste -sd, | tr -d '\n'; printf ']]'; done;
  printf '];\n'; } > lists.gp
cp $W/compat/wcheck.gp .
{ echo "MC=$MC;"; cat $W/compat/census-check.gp; } > census-check.gp
