import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_sift_bound (x y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (hx : 0 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
      x / (∑ l ∈ (∏ p ∈ Q, p).divisors,
            if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0) +
        ∑ d ∈ (∏ p ∈ Q, p).divisors, if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card else 0 := by
  sorry

end L2MinusVanishing
