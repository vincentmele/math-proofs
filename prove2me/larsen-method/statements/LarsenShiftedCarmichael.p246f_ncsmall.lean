import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_ncsmall (ι c C : ℝ) (hι : 0 < ι) (hc : 0 < c) :
    ∀ ε > 0, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ P K : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x ^ C) → x ^ c ≤ (P.card : ℝ) →
      (∀ k ∈ K, 0 < k ∧ (k : ℝ) ≤ x ∧ Even k ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → x ^ ι < ℓ) →
      ((K.filter fun k => ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ (r : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 ∧
          ∃ χ : DirichletCharacter ℂ k, χ ≠ 1 ∧ χ ^ r = 1 ∧ ∃ z : ℂ,
            Real.log x * ((P.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ) < P.card).card : ℝ) ≤
        ε * x / Real.log x ^ 2 := by
  sorry

end LarsenShiftedCarmichael
