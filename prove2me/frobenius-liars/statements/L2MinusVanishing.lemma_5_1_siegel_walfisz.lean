import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem lemma_5_1_siegel_walfisz (q : ℕ) (hq : 1 ≤ q) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ, Nat.Coprime a q →
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n ≡ a [MOD q]), (ArithmeticFunction.vonMangoldt n : ℝ) -
          x / (Nat.totient q : ℝ)| ≤ C * x * Real.log x ^ (-A) := by
  sorry

end L2MinusVanishing
