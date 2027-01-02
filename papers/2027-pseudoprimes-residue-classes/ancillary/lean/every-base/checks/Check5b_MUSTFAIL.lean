import PWChebMain

open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => liftTermElabM do
  let some ia := (← getEnv).find? a.getId | throwError m!"unknown constant {a.getId}"
  let some ib := (← getEnv).find? b.getId | throwError m!"unknown constant {b.getId}"
  if ia.levelParams.length != ib.levelParams.length then throwError m!"SAME_TYPE_FAILED: universe parameters differ"
  let us ← ia.levelParams.mapM fun _ => mkFreshLevelMVar
  let ta := ia.type.instantiateLevelParams ia.levelParams us
  let tb := ib.type.instantiateLevelParams ib.levelParams us
  if ← isDefEq ta tb then logInfo m!"SAME_TYPE {a.getId} {b.getId}"
  else throwError m!"SAME_TYPE_FAILED {a.getId} {b.getId}"

-- must-fail control: two different theorems are not the same type (expected: 1 error)
#same_type PomeranceWagstaffBases.power_residue_primes PomeranceWagstaffBases.kummer_cyclotomic_automorphism
