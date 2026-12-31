import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem prop_5_5_core (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : InE b) (T : ℕ)
    (hLS : HypothesisLS a b T)
    (hP₂ : Filter.Tendsto (fun n₂ => (P2set a T n₂).card) Filter.atTop Filter.atTop)
    (hP₃ : ∀ᶠ n₂ in Filter.atTop, ∀ N : ℕ, ∃ n₃ : ℕ, N ≤ n₃ ∧ (P3set a b T n₂ n₃).Nonempty) :
    ∃ p₂ p₃ : ℕ, p₂.Prime ∧ p₃.Prime ∧ p₂ < p₃ ∧ AdmissibleMultiplier a b (p₂ * p₃) := by
  sorry

end LarsenShiftedCarmichael
