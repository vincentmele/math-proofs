import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_5_4_large_sieve (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : InE b) (T : ℕ)
    (hLS : HypothesisLS a b T) :
    ∃ N₀ : ℕ, ∀ n₂ : ℕ, N₀ ≤ n₂ → ∃ N₃ : ℕ, ∀ n₃ : ℕ, N₃ ≤ n₃ →
      ∑ p ∈ P3set a b T n₂ n₃, ∑ χ ∈ chars2T T (halfShift a p),
          ‖∑ p₂ ∈ P2set a T n₂, χ (p₂ : ZMod (halfShift a p))‖ ^ 2 ≤
        ((2 : ℝ) ^ (100 * T) + 1) * (P3set a b T n₂ n₃).card * (P2set a T n₂).card := by
  sorry

end LarsenShiftedCarmichael
