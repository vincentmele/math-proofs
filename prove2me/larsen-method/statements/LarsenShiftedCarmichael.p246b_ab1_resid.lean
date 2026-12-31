import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace LarsenShiftedCarmichael

theorem p246b_ab1_resid (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hr : IsABCompatible a b r m) :
    ∃ (ρ : ℤ) (μ : ℕ), 0 < μ ∧ r = (Int.gcd r m : ℤ) * ρ ∧ m = Int.gcd r m * μ ∧ Int.gcd ρ μ = 1 ∧
      (Odd (Int.gcd r m) ∧ Squarefree (Int.gcd r m) ∧ Int.gcd b (Int.gcd r m) = 1 ∧
        Nat.Coprime (Int.gcd r m) (lambdaA a (Int.gcd r m)) ∧ Int.gcd b (lambdaA a (Int.gcd r m)) = 1) ∧
      ((Nat.gcd (lambdaA a (Int.gcd r m)) m : ℕ) : ℤ) ∣ r - b ∧
      (3 ∣ lambdaA a (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m ∧ ¬ (3 : ℤ) ∣ b) ∧
      ¬ (3 ∣ Int.gcd r m ∧ (3 : ℤ) ∣ b) ∧
      (3 ∣ lambdaA a (Int.gcd r m) → 3 ∣ m → r ≡ b [ZMOD 3]) ∧
      (4 ∣ lambdaA a (Int.gcd r m) → 4 ∣ m → r ≡ b [ZMOD 4]) ∧
      (2 ∣ m → r ≡ b [ZMOD 2]) ∧
      (3 ∣ μ → ¬ (3 : ℤ) ∣ ρ) ∧ (2 ∣ μ → ¬ (2 : ℤ) ∣ ρ) ∧ (4 ∣ m → 4 ∣ μ) ∧
      (3 ∣ m → 3 ∣ Int.gcd r m ∨ 3 ∣ μ) ∧
      (a = -1 → (4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b) → ρ ≡ 1 [ZMOD 4]) ∧
      (a = -1 → ((3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b)) → 3 ∣ μ → ρ ≡ 1 [ZMOD 3]) ∧
      (a = 1 → (4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b) → ((3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b)) → 3 ∣ μ →
        (ρ ≡ 1 [ZMOD 12] ∨ ρ ≡ 11 [ZMOD 12])) := by
  sorry

end LarsenShiftedCarmichael
