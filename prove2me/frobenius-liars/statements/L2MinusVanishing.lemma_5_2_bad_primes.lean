import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

open Filter Topology

open Classical in
theorem lemma_5_2_bad_primes :
    ∃ (C' w₀' : ℝ) (η : ℝ → ℝ), Tendsto η atTop (𝓝 0) ∧
      ∀ w v : ℝ, w₀' ≤ w → Real.exp (Real.log w ^ 3) ≤ v →
        ∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ => p ∈ Bw w), (1 : ℝ) / p ≤
          (1 / 2) * VR (Qw w) * (1 + η w) * Real.log (Real.log v) + 3 * Real.log (Real.log w) + C' := by
  sorry

end L2MinusVanishing
