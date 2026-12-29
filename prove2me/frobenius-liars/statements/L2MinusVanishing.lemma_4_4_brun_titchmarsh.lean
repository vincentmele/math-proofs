import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem lemma_4_4_brun_titchmarsh (k : ℕ) (l : ℤ) (x : ℝ) (hk : 1 ≤ k) (hkx : (k : ℝ) < x)
    (hkl : IsCoprime (k : ℤ) l) :
    (piAP x k l : ℝ) < 3 * x / ((Nat.totient k : ℝ) * Real.log (x / k)) := by
  sorry

end L2MinusVanishing
