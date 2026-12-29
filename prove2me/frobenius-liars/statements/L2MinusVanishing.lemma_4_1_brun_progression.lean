import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem lemma_4_1_brun_progression :
    ∃ B₅ : ℝ, ∀ (Y : ℝ) (q b : ℕ) (Q : Finset ℕ), 1 ≤ q → 1 ≤ Y / q →
      (∀ p ∈ Q, p.Prime ∧ ¬ p ∣ q ∧ (p : ℝ) < Y / q) →
      (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
        B₅ * (Y / q) * ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := by
  sorry

end L2MinusVanishing
