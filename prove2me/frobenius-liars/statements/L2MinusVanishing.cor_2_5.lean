import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem cor_2_5 (n : ℕ) (hn : IsOddComposite n) :
    (n % 4 = 3 → 1 ≤ L2minus n) ∧
    (n % 3 = 2 → 1 ≤ L2minus n) ∧
    (n % 4 = 1 → (∃ p ∈ n.primeFactors, padicValNat 2 (p - 1) < sval n ∧
        ∃ j : ℕ, Nat.gcd (n + 1) (p ^ 2 - 1) = 2 ^ j) → L2minus n = 0) ∧
    (n % 4 = 1 → 3 ∣ n → L2minus n = 0) ∧
    (n % 12 = 1 → 7 ∣ n → L2minus n = 0) ∧
    (IsSquare n → L2minus n = 0) ∧
    (∀ p k : ℕ, p.Prime → 3 ≤ k → Odd k → n = p ^ k → (L2minus n : ℤ) = vP n p ∧ 0 < vP n p) := by
  sorry

end L2MinusVanishing
