import Mathlib

namespace LarsenShiftedCarmichael

theorem p246a_lc_dirichlet (K π n : ℕ) (hK : 0 < K) (hKp : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ K → ℓ ≤ 3)
    (hπ : Nat.Coprime π K) (hn : n ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % K = π % K ∧
      ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ n → p % ℓ = 1 := by
  sorry

end LarsenShiftedCarmichael
