import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem lemma_4_5_siegel_walfisz_pi (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ (q : ℕ) (x : ℝ) (a : ℤ), 1 ≤ q → 2 ≤ x → IsCoprime a (q : ℤ) →
      |(piAP x q a : ℝ) - li x / (Nat.totient q : ℝ)| ≤ C * x / Real.log x ^ A := by
  sorry

end L2MinusVanishing
