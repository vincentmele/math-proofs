/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_local_sum`, Prove2Me theorem 826f8d59-4624-556c-97e0-e668c07ffb1b
  https://prove2.me/theorems/826f8d59-4624-556c-97e0-e668c07ffb1b
Statement by vincentmele, published 2026-12-30 04:18 UTC.
Proof used: accepted submission 95ef7e00-697a-4874-80b0-8ca97ca8adef by vincentmele,
  submitted 2026-12-30 04:32 UTC, accepted 2026-12-30 04:33 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_local_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:18 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_local_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_local_sum

namespace LarsenShiftedCarmichael

open Classical in
theorem p246n_local_sum (ℓ s : ℕ) (hℓ : ℓ.Prime) (hs : 0 < s) (a b : ℕ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ≠ 1 ∧ χ ^ s = 1),
        χ (a : ZMod ℓ) * (starRingEnd ℂ) (χ (b : ZMod ℓ)) =
      (Nat.card {z : ZMod ℓ // z ^ s = (a : ZMod ℓ) * (b : ZMod ℓ) ^ (s - 1)} : ℂ) - 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_local_sum

end LarsenShiftedCarmichael
