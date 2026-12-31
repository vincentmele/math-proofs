import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246b_ab1_extend (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hC1 : Odd (Int.gcd r m) ∧ Squarefree (Int.gcd r m) ∧ Int.gcd b (Int.gcd r m) = 1 ∧
      Nat.Coprime (Int.gcd r m) (lambdaA a (Int.gcd r m)) ∧ Int.gcd b (lambdaA a (Int.gcd r m)) = 1)
    (hC2 : ((Nat.gcd (lambdaA a (Int.gcd r m)) m : ℕ) : ℤ) ∣ r - b)
    (p : ℕ) (hp : p.Prime) (hpm : m + b.natAbs + 1 < p)
    (hpg : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Int.gcd r m * b.natAbs → ¬ (ℓ : ℤ) ∣ (p : ℤ) - a)
    (hpr : ((Nat.gcd m ((p : ℤ) - a).natAbs : ℕ) : ℤ) ∣ r - b) :
    ∃ r₁ : ℤ, r₁ ≡ r [ZMOD m] ∧ r₁ ≡ 0 [ZMOD p] ∧
      Int.gcd r₁ ((p * m : ℕ) : ℤ) = p * Int.gcd r m ∧
      lambdaA a (p * Int.gcd r m) = Nat.lcm (lambdaA a (Int.gcd r m)) ((p : ℤ) - a).natAbs ∧
      (Odd (Int.gcd r₁ ((p * m : ℕ) : ℤ)) ∧ Squarefree (Int.gcd r₁ ((p * m : ℕ) : ℤ)) ∧
        Int.gcd b (Int.gcd r₁ ((p * m : ℕ) : ℤ)) = 1 ∧
        Nat.Coprime (Int.gcd r₁ ((p * m : ℕ) : ℤ)) (lambdaA a (Int.gcd r₁ ((p * m : ℕ) : ℤ))) ∧
        Int.gcd b (lambdaA a (Int.gcd r₁ ((p * m : ℕ) : ℤ))) = 1) ∧
      ((Nat.gcd (lambdaA a (Int.gcd r₁ ((p * m : ℕ) : ℤ))) (p * m) : ℕ) : ℤ) ∣ r₁ - b := by
  sorry

end LarsenShiftedCarmichael
