/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246e_agp_count`, Prove2Me theorem 7de9d008-6934-5ec7-bf4f-c18eed995706
  https://prove2.me/theorems/7de9d008-6934-5ec7-bf4f-c18eed995706
Statement by vincentmele, published 2026-12-29 18:55 UTC.
Proof used: accepted submission 708880ae-cfd2-435f-ba79-e04b1d18e9d0 by vincentmele,
  submitted 2026-12-29 18:56 UTC, accepted 2026-12-29 18:57 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246e_agp_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:55 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246e_agp_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246e_agp_count

namespace LarsenShiftedCarmichael

open Classical in
theorem p246e_agp_count {A : Type} [CommGroup A] (D : ℕ)
    (hzs : ∀ (n : ℕ), D ≤ n → ∀ s : Fin n → A, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1) :
    ∀ (n : ℕ), 2 * D ≤ n → ∀ s : Fin n → A,
      (2 : ℝ) ^ n / (n : ℝ) ^ (D + 1) ≤
        ((((Finset.univ : Finset (Fin n)).powerset.filter fun I => ∏ i ∈ I, s i = 1).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246e_agp_count

end LarsenShiftedCarmichael
