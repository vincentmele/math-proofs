import Mathlib

namespace LarsenShiftedCarmichael

theorem p246g_l2_class_exists (d r e : ℕ) (b : ℤ) (hd : 0 < d) (hr : 0 < r) (he : 0 < e)
    (hre : Nat.Coprime r e) (hcop : Int.gcd (b * d + 1) r = 1) :
    ∃ c : ℕ, c < d * r * e ∧ Nat.Coprime c (d * r * e) ∧ ∀ p : ℕ,
      ((p : ℤ) ≡ c [ZMOD ((d * r * e : ℕ) : ℤ)] ↔
        ((p : ℤ) ≡ b * d + 1 [ZMOD ((d * r : ℕ) : ℤ)] ∧ (p : ℤ) ≡ 1 [ZMOD ((d * e : ℕ) : ℤ)])) := by
  sorry

end LarsenShiftedCarmichael
