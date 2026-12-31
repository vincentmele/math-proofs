import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_prop8 (N : ℕ) (G : ℝ) (hG : 1 ≤ G) (hNG : G < N) (Q₀ : Finset ℕ)
    (hQ : ∀ q ∈ Q₀, q.Prime) :
    ∃ R ⊆ Q₀, (R.card : ℝ) ≤ 1 + Real.logb 2 G ∧
      ∀ Q ⊆ Q₀ \ R, (Nat.gcd N (∏ q ∈ Q, q) : ℝ) < N / G := by
  sorry

end LarsenShiftedCarmichael
