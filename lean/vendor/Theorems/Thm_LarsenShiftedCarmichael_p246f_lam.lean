/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_lam`, Prove2Me theorem 3a7ca00d-83c8-5379-87ef-a234dc3b8bad
  https://prove2.me/theorems/3a7ca00d-83c8-5379-87ef-a234dc3b8bad
Statement by vincentmele, published 2026-12-30 04:58 UTC.
Proof used: accepted submission 3fadaf80-c8ec-4965-9e5e-51c76b5bab3d by vincentmele,
  submitted 2026-12-30 05:14 UTC, accepted 2026-12-30 05:15 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_lam.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:58 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_lam`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_lam

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_lam (y ι ρ : ℝ) (hy : 16 ≤ y) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hρ : 0 < ρ)
    (Q₁ Q₂ : Finset ℕ) (hdisj : Disjoint Q₁ Q₂)
    (hQ : ∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ (q : ℝ) ≤ y ∧ Odd ((q - 1) / 2) ∧ Squarefree ((q - 1) / 2) ∧
      1 ≤ ((q - 1) / 2).primeFactors.card ∧ ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ))
    (hcard : y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ 21 ≤ (Q₁.card : ℝ))
    (hcardU : (Q₁.card : ℝ) + Q₂.card ≤ y ^ (1 / 6 - 2 * ι + ρ) / Real.log y ^ 20)
    (hU : (((Q₁ ∪ Q₂).biUnion fun q => ((q - 1) / 2).primeFactors).card : ℝ) ≤ 30 * y ^ (1 / 6 - 2 * ι))
    (hmult : ∀ p : ℕ, p.Prime → (((Q₁ ∪ Q₂).filter fun q => p ∣ (q - 1) / 2).card : ℝ) ≤ y ^ ρ) :
    ¬ 4 ∣ carLam (∏ q ∈ Q₁ ∪ Q₂, q) ∧ 2 ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) ∧
      y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log (carLam (∏ q ∈ Q₁ ∪ Q₂, q)) ∧
      Real.log (carLam (∏ q ∈ Q₁ ∪ Q₂, q)) ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y ∧
      Real.log ((∏ q ∈ Q₁ ∪ Q₂, q : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + ρ) ∧
      ((Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors.card : ℝ) ≤ 31 * y ^ (1 / 6 - 2 * ι) ∧
      ∀ r ∈ (Nat.totient (∏ q ∈ Q₁ ∪ Q₂, q)).primeFactors, r ≠ 2 → y ^ ((1 : ℝ) / 6 - ι) ≤ (r : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_lam

end LarsenShiftedCarmichael
