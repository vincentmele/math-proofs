import Mathlib

namespace LarsenShiftedCarmichael

theorem p246y_class (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (hgsq : Squarefree g)
    (S : Finset ℕ) (hSne : S.Nonempty) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ q ∧ ¬ p ∣ g)
    (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ q ∧ ¬ ℓ ∣ g ∧ ∀ p ∈ S, ℓ ≠ p)
    (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 3 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a - 1) :
    ∃ W c : ℕ, 0 < W ∧ (8 * ((g * ∏ p ∈ S, p : ℕ) : ℤ) ∣ (W : ℤ)) ∧ q ∣ W ∧ Nat.Coprime c W ∧
      c % 4 = 3 ∧ Nat.Coprime ((c - 1) / 2) (W / 2) ∧
      jacobiSym ((g * ∏ p ∈ S, p : ℕ) : ℤ) ((c - 1) / 2) = 1 ∧ (c : ℤ) ≡ a [ZMOD q] ∧
      ∀ ℓ ∈ L, ℓ ∣ W ∧ jacobiSym (c : ℤ) ℓ = jacobiSym ((g * ∏ p ∈ S, p : ℕ) : ℤ) ℓ := by
  sorry

end LarsenShiftedCarmichael
