import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

theorem lemma_5_1_family_qmP :
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w → 5 ≤ w → ∀ m P : ℕ, m ∈ genBy (PwSet w) → m % 4 = 1 → P.Prime →
      Mw w < P → InAw w (qw w * m * P) →
        (1 < qw w * m * P ∧ ¬ (qw w * m * P).Prime) ∧ (qw w * m * P) % 12 = 1 ∧
          L2minus (qw w * m * P) ≠ 0 := by
  sorry

end L2MinusVanishing
