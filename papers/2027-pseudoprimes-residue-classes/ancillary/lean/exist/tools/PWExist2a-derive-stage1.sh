#!/bin/bash
# Stage 2a: the stage-1 modules that PWExist2a.lean imports (scratch oleans, not committed).
# PWExistOdd.lean is compiled as it is.  PWExistR1.lean repeats the statement body of PWExistStatement.lean
# (its lines 3-102), which PWExistOdd.lean also declares, so the two cannot be imported together.  The derived
# module `PWExistR1` is PWExistR1.lean with those lines removed and the line `import PWExistOdd` added; every proof
# line is unchanged.  Usage: PWExist2a-derive-stage1.sh <scratch dir>   (writes <scratch>/PWExistR1.lean)
set -e
HERE="$(cd "$(dirname "$0")/.." && pwd)"   # exist/
OUT="$1"
K=$(grep -n '^import Mathlib$' "$HERE/PWExistStatement.lean" | cut -d: -f1)
# the removed block (line 3 is blank) is the statement body, byte for byte
diff <(sed -n '4,102p' "$HERE/PWExistR1.lean") <(tail -n +$((K+2)) "$HERE/PWExistStatement.lean") > /dev/null \
  || { echo "statement copy in PWExistR1.lean differs from PWExistStatement.lean"; exit 1; }
{ sed -n '1,2p' "$HERE/PWExistR1.lean"; echo 'import PWExistOdd'; sed -n '103,$p' "$HERE/PWExistR1.lean"; } > "$OUT/PWExistR1.lean"
echo "derived $OUT/PWExistR1.lean"
