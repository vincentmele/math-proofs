/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_qnum`, Prove2Me theorem 6396f3db-dfd9-5de7-b778-8da03537fe0d
  https://prove2.me/theorems/6396f3db-dfd9-5de7-b778-8da03537fe0d
Statement by vincentmele, published 2026-12-30 00:52 UTC.
Proof used: accepted submission b56f81bd-6370-43ea-ba33-e4799f254232 by vincentmele,
  submitted 2026-12-30 01:05 UTC, accepted 2026-12-30 01:07 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_qnum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:52 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_qnum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_qnum

namespace LarsenShiftedCarmichael

theorem p246r_qnum (ι ρ C y : ℝ) (κ : ℕ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 18 - 3 * ι) (hC : 0 < C) (hy1 : 1 ≤ y) (hL : 2 ≤ Real.log y)
    (H2 : y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ)
    (ℓ : ℕ) (hℓ2 : 2 ≤ ℓ) (hℓ6 : ℓ ≤ 6) (Q₀ : Finset ℕ)
    (hQ₀ : ∀ q ∈ Q₀, q.Prime ∧ y / Real.log y ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧ Odd ((q - 1) / 2) ∧
      Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card = ℓ ∧
      ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ))
    (hcard : C * y / Real.log y ^ 3 ≤ (Q₀.card : ℝ)) :
    ∃ π₃ : ℝ, 0 ≤ π₃ ∧ π₃ ≤ 1 ∧
      π₃ * ∑ q ∈ Q₀, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ) =
        y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ) ∧
      π₃ * (y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) ≤ y ^ ρ * Real.log y ^ 3 / (40 * C * Real.log y ^ κ) ∧
      π₃ ≤ y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ) ∧
      ∀ F ⊆ Q₀, 0 ≤ π₃ * ∑ q ∈ F, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ) ∧
        π₃ * ∑ q ∈ F, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ) ≤
          y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ) ∧
        2 * (F.card : ℝ) * (y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ)) ≤
          3 * Real.log y ^ 4 * Q₀.card *
            (π₃ * ∑ q ∈ F, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_qnum

end LarsenShiftedCarmichael
