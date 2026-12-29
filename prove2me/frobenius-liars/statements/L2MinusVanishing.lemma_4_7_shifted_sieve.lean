import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem lemma_4_7_shifted_sieve :
    ∃ t₁ C : ℝ, ∀ t : ℝ, t₁ ≤ t → ∀ z : ℝ, 5 < z → z ≤ li t / 2 →
      |(Ssifted t z : ℝ) - li t / 2 * Vprod z| ≤
        C * (li t / 2 * Vprod z) *
          (Real.exp (-(Real.log (li t / 2) / Real.log z) / 2 *
              (Real.log (Real.log (li t / 2) / Real.log z) -
                Real.log (Real.log (3 * (Real.log (li t / 2) / Real.log z))) - Real.log 4 - 2)) +
            1 / Real.log t) := by
  sorry

end L2MinusVanishing
