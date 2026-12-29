import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

open Classical in
theorem p245j_mertens_p (η : ℝ → ℝ) (C' w₀' : ℝ)
    (h52 : ∀ w v : ℝ, w₀' ≤ w → Real.exp (Real.log w ^ 3) ≤ v →
      ∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ Bw w), (1 : ℝ) / p ≤
        (1 / 2) * VR (Qw w) * (1 + η w) * Real.log (Real.log v) + 3 * Real.log (Real.log w) + C') :
    ∃ C₁ w₁ : ℝ, ∀ w v : ℝ, w₁ ≤ w → Real.exp (Real.log w ^ 3) ≤ v →
      (1 - (1 / 2) * VR (Qw w) * (1 + η w)) * Real.log (Real.log v) - 4 * Real.log (Real.log w) - C₁ ≤
        ∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ PwSet w), (1 : ℝ) / p := by
  sorry

end L2MinusVanishing
