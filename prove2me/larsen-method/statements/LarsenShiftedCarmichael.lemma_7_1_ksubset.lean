import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_7_1_ksubset (n : ℕ) (u : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (μ V : ℝ)
    (hμ : μ = (∑ i, u i) / n) (hV : V = (∑ i, (u i - μ) ^ 2) / n) :
    1 - 2 * Real.pi ^ 2 * k * V ≤
      ‖(∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ephase (∑ i ∈ S, u i)) /
        (((Finset.univ : Finset (Fin n)).powersetCard k).card : ℂ)‖ := by
  sorry

end LarsenShiftedCarmichael
