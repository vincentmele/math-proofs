import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246n_eu_product (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hg1 : g 1 = 1)
    (hmul : ∀ m n, m.Coprime n → g (m * n) = g m * g n) (N : ℕ) :
    ∑ e ∈ Finset.Icc 1 N, g e ≤
      ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ∑ k ∈ Finset.range (N + 1), g (p ^ k) := by
  sorry

end LarsenShiftedCarmichael
