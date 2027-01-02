#!/bin/bash
# Stage 4: assembles PWExist4.lean = imports + the statement body of PWExist4Statement.lean (byte for byte) + PWExist4Proofs.lean.
set -e
cd "$(dirname "$0")/.."   # exist/
K=$(grep -n '^import Mathlib$' PWExist4Statement.lean | cut -d: -f1)
OUT=PWExist4.lean
{
  echo 'import Mathlib'
  echo 'import PWExist3'
  tail -n +$((K+1)) PWExist4Statement.lean
  cat PWExist4Proofs.lean
} > $OUT
echo "wrote $OUT ($(wc -l < $OUT) lines)"
