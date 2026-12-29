import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_lemma_4_5_siegel_walfisz_pi

namespace L2MinusVanishing

theorem p245j_ap_window (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (ha : IsCoprime a (q : ℤ)) :
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w →
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ a [ZMOD q] ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ 2 * w := by
  sorry

end L2MinusVanishing
