import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246u_s5 (a : ℤ) (ha : a = 1 ∨ a = -1) (q₀ : ℕ) (hq₀ : 0 < q₀) (hq₀e : Even q₀) (a₀ : ℤ)
    (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2) (ι δ : ℝ) (hι : 0 < ι)
    (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ c η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ (R₁ R₂ : ℝ) (RL D : Finset ℕ),
      Real.log x / Real.log (Real.log x) ^ 3 ≤ R₁ → R₂ ≤ Real.log x * Real.log (Real.log x) ^ 3 →
      (∀ r ∈ RL, r.Prime ∧ r ≠ 2 ∧ (r : ℝ) ≤ x ^ (ι / 2)) → ∑ r ∈ RL, (1 : ℝ) / ((r : ℝ) - 1) ≤ η₀ →
      (∀ d ∈ D, Odd d ∧ (d : ℝ) ≤ x ^ (δ - 4 * ι) ∧ d ≤ 2 * Nat.totient d ∧ Nat.Coprime d q₀) →
      (∀ d ∈ D, ∀ d' ∈ D, ∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ)) ≤ 3) →
      Real.log x ≤ D.card →
      ((D.filter fun d : ℕ => ¬ (∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q),
          apError ((d : ℝ) * x) q < x / Real.log x ^ 10)).card : ℝ) ≤ D.card / 2 →
      ∃ dstar : ℕ, Nat.Coprime dstar q₀ ∧
        c * x / (Real.log x * Real.log (Real.log x)) ≤
          (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
            ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧
            (∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 →
              (∀ r : ℕ, r.Prime → R₁ ≤ (r : ℝ) → (r : ℝ) ≤ R₂ → ¬ r ∣ ℓ - 1) ∧ ¬ 2 ^ T ∣ ℓ - 1 ∧
                ∀ r ∈ RL, ¬ r ∣ ℓ - 1) ∧
            (D.card : ℝ) / (Real.log x * Real.log (Real.log x)) ≤
              ((D.filter fun d => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ)).card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
