/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_pair`, Prove2Me theorem aa481e79-b39d-504f-ad26-19e47289905b
  https://prove2.me/theorems/aa481e79-b39d-504f-ad26-19e47289905b
Statement by vincentmele, published 2026-12-30 04:46 UTC.
Proof used: accepted submission 1c515105-8029-41aa-a51d-c46195ed7fbe by vincentmele,
  submitted 2026-12-30 04:48 UTC, accepted 2026-12-30 04:49 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_pair.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:46 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_pair`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_pair

namespace LarsenShiftedCarmichael

theorem p246f_pair (K₁ K₂ : Finset ℕ) (E₁ : ℕ → Finset ℕ) (E₂ : ℕ → Finset ℕ) (e₁ e₂ : ℝ)
    (hE₁ : ∀ k₁ ∈ K₁, ((E₁ k₁ ∩ K₂).card : ℝ) ≤ e₁) (hE₂ : ∀ k₂ ∈ K₂, ((E₂ k₂ ∩ K₁).card : ℝ) ≤ e₂)
    (hbig : (K₁.card : ℝ) * e₁ + (K₂.card : ℝ) * e₂ < (K₁.card : ℝ) * K₂.card) :
    ∃ k₁ ∈ K₁, ∃ k₂ ∈ K₂, k₂ ∉ E₁ k₁ ∧ k₁ ∉ E₂ k₂ := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_pair

end LarsenShiftedCarmichael
