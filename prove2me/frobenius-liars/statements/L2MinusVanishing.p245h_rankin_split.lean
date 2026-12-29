import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245h_rankin_split (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (σ y : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hy : 0 < y) :
    (∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ ≤
      ∑ m ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun m : ℕ => m.primeFactors ⊆ s), (1 : ℝ) / m +
        y ^ (-σ) * ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹) ∧
    ∀ N : ℕ, ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => m.primeFactors ⊆ s ∧ y < (m : ℝ)), (1 : ℝ) / m ≤
      y ^ (-σ) * ∏ p ∈ s, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
  sorry

end L2MinusVanishing
