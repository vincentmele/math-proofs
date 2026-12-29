import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_5_1_family_qmP
import Theorems.Thm_L2MinusVanishing_p245j_pcount
import Theorems.Thm_L2MinusVanishing_p245j_crt_class
import Theorems.Thm_L2MinusVanishing_p245j_qw_bounds

namespace L2MinusVanishing

open Classical in
theorem p245j_v1_lower :
    ∃ w₁ x₁ : ℝ, ∀ x w : ℝ, x₁ ≤ x → w₁ ≤ w → w ≤ Lx x → Real.log (Pw w : ℝ) ≤ Lx x / 2 →
      x / (4 * (qw w : ℝ) * (Nat.totient (Mw w) : ℝ) * Real.log x) *
          ∑ m ∈ (Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊).filter
            (fun m : ℕ => m ∈ genBy (PwSet w) ∧ m % 4 = 1), (1 : ℝ) / m ≤ (V1count x : ℝ) := by
  sorry

end L2MinusVanishing
