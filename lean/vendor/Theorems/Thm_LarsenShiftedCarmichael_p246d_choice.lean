/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246d_choice`, Prove2Me theorem acd4b078-9407-5b3b-a3f2-a2c1af94c1de
  https://prove2.me/theorems/acd4b078-9407-5b3b-a3f2-a2c1af94c1de
Statement by vincentmele, published 2026-12-30 01:42 UTC.
Proof used: accepted submission 60875538-ea3d-4fea-9043-71db2f264727 by vincentmele,
  submitted 2026-12-30 01:46 UTC, accepted 2026-12-30 01:48 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246d_choice.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 01:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246d_choice`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246d_choice

namespace LarsenShiftedCarmichael

open Classical in
theorem p246d_choice {ι κ : Type} (C : Finset ι) (J : ℕ) (hJ : J ≤ C.card) (s : Finset κ) (K : κ → Finset ι)
    (hK : ∀ k ∈ s, ((C ∩ K k).card : ℝ) ≤ (C.card : ℝ) / 4) :
    (((C.powersetCard J).filter fun T => ∃ k ∈ s, (J : ℝ) / 2 < ((T ∩ K k).card : ℝ)).card : ℝ) ≤
      (s.card : ℝ) * Real.exp (-(J : ℝ) / 16) * ((C.powersetCard J).card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246d_choice

end LarsenShiftedCarmichael
