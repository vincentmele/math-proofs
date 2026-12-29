import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem lemma_4_3_bombieri_instance (U₁ : ℝ) (hU₁ : 0 < U₁) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → (4 : ℝ) ≤ Real.log x ^ 2 →
      ∑ d ∈ (Finset.range ⌈x ^ (1 / 2 : ℝ) / (4 * Real.log x ^ C₁)⌉₊).filter
          (fun d : ℕ => (d : ℝ) < x ^ (1 / 2 : ℝ) / (4 * Real.log x ^ C₁) ∧ Squarefree d),
          (2 : ℝ) ^ d.primeFactors.card * Ebv x (d * 4) ≤
        K * x / ((Nat.totient 4 : ℝ) * Real.log x ^ U₁) := by
  sorry

end L2MinusVanishing
