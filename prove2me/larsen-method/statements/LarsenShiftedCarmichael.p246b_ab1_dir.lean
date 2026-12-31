import Mathlib

namespace LarsenShiftedCarmichael

theorem p246b_ab1_dir (K π n s : ℕ) (hK : 0 < K) (hKp : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ K → ℓ ≤ 3)
    (hπ : Nat.Coprime π K) (hn : n ≠ 0) (hs : s = 1 ∨ s = 2) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % K = π % K ∧
      ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ n → p % ℓ = s := by
  sorry

end LarsenShiftedCarmichael
