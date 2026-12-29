import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem lemma_4_1_brun_instance :
    ∃ B₅ : ℝ, ∀ (x : ℝ) (Q : Finset ℕ), 1 ≤ x → (∀ p ∈ Q, p.Prime ∧ (p : ℝ) < x) →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
        B₅ * x * ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := by
  sorry

end L2MinusVanishing
