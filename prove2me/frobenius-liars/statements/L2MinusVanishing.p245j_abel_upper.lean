import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245j_abel_upper (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (K a v : ℝ) (hK : 0 ≤ K) (ha : 3 ≤ a)
    (hav : a ≤ v)
    (hcF : ∀ t : ℝ, a ≤ t → t ≤ v → ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k ≤ K * t / Real.log t) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊v⌋₊, c k / (k : ℝ) ≤
      K / Real.log v + K * (Real.log (Real.log v) - Real.log (Real.log a)) := by
  sorry

end L2MinusVanishing
