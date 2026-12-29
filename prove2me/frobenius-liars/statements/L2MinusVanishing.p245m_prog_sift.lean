import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245m_prog_sift (Y : ℝ) (q b : ℕ) (hq : 1 ≤ q) (y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ ¬ p ∣ q) (hY : 0 ≤ Y) :
    (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
      (Y / q) / (∑ l ∈ (∏ p ∈ Q, p).divisors,
            if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0) +
        2 * ∑ d ∈ (∏ p ∈ Q, p).divisors, if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card else 0 := by
  sorry

end L2MinusVanishing
