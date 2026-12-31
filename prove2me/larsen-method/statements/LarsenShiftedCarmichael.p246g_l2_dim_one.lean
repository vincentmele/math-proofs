import Mathlib
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Theorems.Thm_MertensTheorems_mertens_second

namespace LarsenShiftedCarmichael

theorem p246g_l2_dim_one : ∃ K : ℝ, 2 ≤ K ∧ ∀ S : BoundingSieve,
    (∀ p : ℕ, p.Prime → p ∣ S.prodPrimes →
      S.nu p ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ∧ S.nu p ≤ 1 / 2) →
    MathlibNt.SieveTheory.SwitchingPrinciple.HasDimensionOneLocalProductBound S K := by
  sorry

end LarsenShiftedCarmichael
