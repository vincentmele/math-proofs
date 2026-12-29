import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_fl_sift (A : Multiset ℤ) (ω : ℕ → ℝ) (X y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 0 < ω p ∧ ω p < p) :
    ((A.filter (fun a : ℤ => ∀ p ∈ Q, ¬ (p : ℤ) ∣ a)).card : ℝ) ≤
      X / (∑ l ∈ (∏ p ∈ Q, p).divisors,
            if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, ω p / ((p : ℝ) - ω p) else 0) +
        ∑ d ∈ (∏ p ∈ Q, p).divisors,
          if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d| else 0 := by
  sorry

end L2MinusVanishing
