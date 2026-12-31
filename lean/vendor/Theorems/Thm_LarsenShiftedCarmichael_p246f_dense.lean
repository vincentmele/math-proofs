/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_dense`, Prove2Me theorem f7e753a7-6fc8-5cd1-bd9f-3aed4d044b1d
  https://prove2.me/theorems/f7e753a7-6fc8-5cd1-bd9f-3aed4d044b1d
Statement by vincentmele, published 2026-12-30 04:43 UTC.
Proof used: accepted submission c30b7546-4365-445e-9216-f4295bd833de by vincentmele,
  submitted 2026-12-30 04:50 UTC, accepted 2026-12-30 04:53 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_dense.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_dense`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_dense

namespace LarsenShiftedCarmichael

theorem p246f_dense (θ θ' ι : ℝ) (hθ : 0 < θ) (hθθ' : θ < θ') (hθ'1 : θ' ≤ 1) (hι : 0 < ι) (hι1 : ι ≤ 1 / 1000)
    (H : ℕ) (hH : 1 ≤ H) (y₁ : ℝ) (hy₁ : 2 ≤ y₁) (Jf Pf : ℝ → ℕ) (Nf : ℝ → ℝ)
    (hb : ∀ y, y₁ ≤ y → y ≤ (Jf y : ℝ) ∧ 2 ≤ Pf y ∧ Real.log (Pf y) ≤ 7 * y ^ θ' * Real.log y ∧
      Real.log (Jf y) ≤ 400 * y ^ θ * Real.log y ∧ y ^ θ' * Real.log y / 100 ≤ Real.log (Nf y) ∧
      Real.log (Nf y) ≤ y) :
    ∀ η : ℝ, 0 < η → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∃ y : ℝ, y₁ ≤ y ∧ ∃ J' : ℕ, Jf y ^ 2 ≤ J' ∧
      (J' : ℝ) ≤ Nf y ^ ι ∧ 1 < (Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ)) ∧ (Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ)) ≤ X ∧
      Real.log X ≤ (1 + η) * Real.log ((Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_dense

end LarsenShiftedCarmichael
