import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246q_plus_survivors (M : ℝ) (hM : 0 < M) : ∃ c : ℝ, 0 < c ∧ ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 ≤ q) →
    ∑ q ∈ S, 1 / ((q : ℝ) - 1) ≤ M → ∃ Z₀ : ℕ, ∀ Z : ℕ, Z₀ ≤ Z →
      c * Z / Real.log Z ≤ ((((Finset.Ioc Z (2 * Z)).filter
        (fun p : ℕ => p.Prime ∧ ∀ q ∈ S, ¬ q ∣ p + 1)).card : ℕ) : ℝ) := by
  sorry

end LarsenShiftedCarmichael
