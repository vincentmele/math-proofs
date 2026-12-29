import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

theorem lemma_4_11_shifted_sieve_subsets :
    ∃ t₁ C : ℝ, ∀ t : ℝ, t₁ ≤ t → ∀ z : ℝ, 5 < z → z ≤ li t / 2 →
      ∀ R : Finset ℕ, (∀ ℓ ∈ R, ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) < z) →
        |(SR t R : ℝ) - li t / 2 * VR R| ≤
          C * (li t / 2 * VR R) *
            (Real.exp (-(Real.log (li t / 2) / Real.log z) / 2 *
                (Real.log (Real.log (li t / 2) / Real.log z) -
                  Real.log (Real.log (3 * (Real.log (li t / 2) / Real.log z))) - Real.log 4 - 2)) +
              1 / Real.log t) := by
  sorry

end L2MinusVanishing
