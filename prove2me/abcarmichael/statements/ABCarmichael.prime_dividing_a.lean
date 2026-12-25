import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem prime_dividing_a (a : ℤ) (ha : a ≠ 0) (Q : ℕ) (hQ : Q.Prime) :
    (((Q : ℤ) = a ∨ (Q = 2 ∧ Odd a)) → ∀ n : ℕ, IsABCarmichael a a n → ¬ Q ∣ n) ∧
    (GRHStatement → (Q : ℤ) ∣ a → (Q : ℤ) ≠ a → ∀ ε : ℝ, 0 < ε →
      (∀ᶠ T : ℝ in atTop, T ^ ((7039 : ℝ) / 10000 - ε) ≤
        ({n : ℕ | IsABCarmichael a a n ∧ Q ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ)) ∧
      (0 < a → ∀ᶠ T : ℝ in atTop, T ^ (1 - lichtmanExp - ε) ≤
        ({n : ℕ | IsABCarmichael a a n ∧ Q ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ))) := by
  sorry

end ABCarmichael
