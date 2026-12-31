/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_zero_sum_piece`, Prove2Me theorem a4165def-3fbd-57c0-aa00-aebf2f6fa1ee
  https://prove2.me/theorems/a4165def-3fbd-57c0-aa00-aebf2f6fa1ee
Statement by vincentmele, published 2026-12-30 03:00 UTC.
Proof used: accepted submission 91b67acc-9a30-4e10-8c61-0cf63a760da4 by vincentmele,
  submitted 2026-12-30 03:00 UTC, accepted 2026-12-30 03:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_zero_sum_piece.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 03:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_zero_sum_piece`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_zero_sum_piece

namespace LarsenShiftedCarmichael

theorem p246z_zero_sum_piece {Γ : Type} [CommGroup Γ] (D : ℕ)
    (hzs : ∀ n : ℕ, D ≤ n → ∀ s : Fin n → Γ, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1)
    (g : ℕ → Γ) (J a : ℕ) (hJ : a + D ≤ J) (C : Finset ℕ) :
    ∃ Bf : Finset ℕ → Finset ℕ, ∀ T ∈ C.powersetCard J,
      Bf T ⊆ T ∧ a ≤ (Bf T).card ∧ (Bf T).card < a + D ∧ ∏ p ∈ Bf T, g p = 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_zero_sum_piece

end LarsenShiftedCarmichael
