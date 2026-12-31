import Mathlib

namespace LarsenShiftedCarmichael

theorem p246j_lastprime_minus (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) (c : ℕ) (hcW : Nat.Coprime c W) (hc4 : c % 4 = 1)
    (hcc : Nat.Coprime ((c + 1) / 2) (W / 2)) (hj : jacobiSym v ((c + 1) / 2) = 1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ c [MOD W] ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → jacobiSym v ℓ = 1 := by
  sorry

end LarsenShiftedCarmichael
