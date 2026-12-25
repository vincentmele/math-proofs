import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem gen_carmichael :
    (GRHStatement → ∀ k : ℤ, Odd k → ∀ ε : ℝ, 0 < ε →
      (∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
          (n : ℝ) ≤ T}.ncard : ℝ)) ∧
      ((k = 1 ∨ k = -1) → ∀ᶠ T : ℝ in atTop, T ^ (1 - lichtmanExp - ε) ≤
        ({n : ℕ | IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
          (n : ℝ) ≤ T}.ncard : ℝ))) ∧
    (∀ k : ℤ, k ≠ 0 → Even k → ∀ n : ℕ, IsGenCarmichael k n → 1 < n → ¬ n.Prime →
      ¬ Nat.Coprime n k.natAbs) := by
  sorry

end ABCarmichael
