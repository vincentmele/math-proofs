import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246q_plus_key (M : ℝ) (hM : 0 < M) : ∃ δ : ℝ, 0 < δ ∧ ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 ≤ q) →
    (∀ q ∈ S, ∀ q' ∈ S, ¬ q ∣ q' + 1) → ∑ q ∈ S, 1 / ((q : ℝ) - 1) ≤ M →
    ∃ T : Finset ℕ, Disjoint S T ∧ (∀ q ∈ T, q.Prime ∧ 3 ≤ q) ∧
      (∀ q ∈ S ∪ T, ∀ q' ∈ S ∪ T, ¬ q ∣ q' + 1) ∧ δ ≤ ∑ q ∈ T, 1 / ((q : ℝ) - 1) := by
  sorry

end LarsenShiftedCarmichael
