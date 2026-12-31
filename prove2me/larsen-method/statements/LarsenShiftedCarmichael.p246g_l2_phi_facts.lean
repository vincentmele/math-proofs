import Mathlib

namespace LarsenShiftedCarmichael

theorem p246g_l2_phi_facts :
    (∀ m n : ℕ, Nat.totient (m * n) ≤ n * Nat.totient m) ∧
    (∀ m : ℕ, 0 < m → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (Nat.totient (m * ∏ p ∈ s, p) : ℝ) =
        Nat.totient m * ∏ p ∈ s, ((Nat.totient (m * p) : ℝ) / Nat.totient m)) := by
  sorry

end LarsenShiftedCarmichael
