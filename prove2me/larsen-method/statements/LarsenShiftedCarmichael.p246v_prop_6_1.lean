import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246v_prop_6_1 (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (δ : ℝ) (hδ : 4 * ι < δ)
    (hδ' : δ ≤ 1 / 5 - ι) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (A : ℕ) (hA : 7 ≤ A)
    (c : ℝ) (hc : 0 < c) (s : ℕ → ℕ)
    (hs : ∀ X : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log X))) (Real.sqrt X) X (s X)
        (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log X)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (ℓ N w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ → t = y ^ w → x = t ^ (1 / (δ - 4 * ι)) →
      ℓ ≤ 6 → Squarefree N →
      (∀ p ∈ N.primeFactors, y / (2 ^ ℓ * Real.log y ^ 10) ≤ (p : ℝ) ∧ (p : ℝ) ≤ y) →
      2 * w < N.primeFactors.card →
      (Nat.gcd (s ⌊t * x⌋₊) N : ℝ) < (s ⌊t * x⌋₊ : ℝ) / Real.log x ^ (2 * A) →
      ((((Nat.divisors N).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
          ¬ (∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q <
            x / Real.log x ^ A)).card : ℝ) ≤
        ε * (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
