import Mathlib

namespace LarsenShiftedCarmichael

theorem p246a_lc_cls (q g p₁ : ℕ) (hq : 0 < q) (hgodd : Odd g) (hgsq : Squarefree g)
    (hp₁ : p₁.Prime) (hp5 : 5 ≤ p₁) (hp₁q : ¬ p₁ ∣ q) (hp₁g : ¬ p₁ ∣ g)
    (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ q ∧ ¬ ℓ ∣ g ∧ ℓ ≠ p₁)
    (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 1 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a + 1) :
    ∃ W c : ℕ, 0 < W ∧ (8 * ((g * p₁ : ℕ) : ℤ) ∣ (W : ℤ)) ∧ q ∣ W ∧ Nat.Coprime c W ∧
      c % 4 = 1 ∧ Nat.Coprime ((c + 1) / 2) (W / 2) ∧
      jacobiSym ((g * p₁ : ℕ) : ℤ) ((c + 1) / 2) = 1 ∧ (c : ℤ) ≡ a [ZMOD q] ∧
      ∀ ℓ ∈ L, ℓ ∣ W ∧ jacobiSym (c : ℤ) ℓ = jacobiSym (g : ℤ) ℓ := by
  sorry

end LarsenShiftedCarmichael
