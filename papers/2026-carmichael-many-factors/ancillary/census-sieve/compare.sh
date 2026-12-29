#!/bin/sh
# Compare the second program's counts (small.log, mid.log, big.log) with the first program's logs.
# Run from census-sieve/ of the ancillary folder: sh compare.sh > compare.log
P=../census-divisors
echo "# second program vs the first program's logs (run1.log, run2.log, brute.log); key = (bits, B)"
echo "# columns compared: z Dall Deven N M M0 (M, M0 to the printed 0.1)"
awk 'FNR==1{f++}
/^[0-9]/{k=$1" "$2
 if(f<=2){pz[k]=$3;pd[k]=$4;pe[k]=$5;pn[k]=$6;pm[k]=$7;pm0[k]=$9}
 else if(f==3){bn[k]=$5}
 else { if(k in pz){ok=(pz[k]==$3&&pd[k]==$4&&pe[k]==$5&&pn[k]==$6&&pm[k]==$7&&pm0[k]==$9); print k, "first-program-log", (ok?"AGREE":"DIFFER"), "N="$6}
        else if(k in bn){print k, "brute.log N="bn[k], (bn[k]==$6?"AGREE":"DIFFER"), "N="$6}
        else print k, "NOT IN ANY LOG OF THE FIRST PROGRAM", "N="$6, "Deven="$5, "N/M="$8, "N/M0="$10, "logN/logY="$11}}' \
 $P/run1.log $P/run2.log $P/brute.log small.log mid.log big.log
