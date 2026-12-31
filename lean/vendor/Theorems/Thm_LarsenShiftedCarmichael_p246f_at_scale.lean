/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_at_scale`, Prove2Me theorem 8188572a-6965-5441-a3a8-d65480d767c1
  https://prove2.me/theorems/8188572a-6965-5441-a3a8-d65480d767c1
Statement by vincentmele, published 2026-12-30 04:43 UTC.
Proof used: accepted submission 5f432c4d-6cf9-4e5d-9c38-9dc358ac4352 by vincentmele,
  submitted 2026-12-30 05:41 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_at_scale.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_at_scale`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_at_scale

namespace LarsenShiftedCarmichael

theorem p246f_at_scale (a b : ℤ) (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hm : 0 < m) (hmo : Odd m) (hms : Squarefree m) (hbm : Int.gcd b m = 1) (hE : ¬ InE (b * m))
    (hq₀ : 0 < q₀) (hq₀e : Even q₀) (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2)
    (hℓ₀ : 0 < ℓ₀) (hpar : a = -1 → Even ℓ₀)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) :
    ∃ (H : ℕ) (y₁ : ℝ) (Jf Pf : ℝ → ℕ) (Nf : ℝ → ℝ), 1 ≤ H ∧ 2 ≤ y₁ ∧
      (∀ y, y₁ ≤ y → y ≤ (Jf y : ℝ) ∧ 2 ≤ Pf y ∧
        Real.log (Pf y) ≤ 7 * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y ∧
        Real.log (Jf y) ≤ 400 * y ^ (1 / 6 - 2 * ι) * Real.log y ∧
        y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y / 100 ≤ Real.log (Nf y) ∧ Real.log (Nf y) ≤ y) ∧
      ∀ η : ℝ, 0 < η → ∃ y₂ : ℝ, ∀ y, y₂ ≤ y → y₁ ≤ y → ∀ J' : ℕ, Jf y ^ 2 ≤ J' → (J' : ℝ) ≤ Nf y ^ ι →
        ((Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ))) ^ ((1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) * ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) - η) <
          (seedCount a b m q₀ a₀ ℓ₀ ((Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ))) : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_at_scale

end LarsenShiftedCarmichael
