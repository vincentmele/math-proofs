import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

open Filter Topology

open Classical in
theorem prop_5_4_count (k : ℕ) (hk : 1 ≤ k) :
    ∃ g : ℝ, 0 < g ∧ ∀ b : ℕ, Nat.Coprime b (Mk k) →
      Tendsto (fun y : ℝ =>
          (((Finset.Icc 1 ⌊y⌋₊).filter (fun m : ℕ => m ∈ Nk k ∧ m ≡ b [MOD Mk k])).card : ℝ) /
            (y * Real.log y ^ (-thetak k))) atTop (𝓝 g) := by
  sorry

end L2MinusVanishing
