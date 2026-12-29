import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

theorem p245j_crt_class (w : ℝ) (hw : 5 ≤ w) (n : ℕ) (hn : Nat.Coprime n (Mw w)) :
    ∃ c : ℕ, Nat.Coprime c (Mw w) ∧ ∀ P : ℕ, P ≡ c [MOD Mw w] → InAw w (n * P) := by
  sorry

end L2MinusVanishing
