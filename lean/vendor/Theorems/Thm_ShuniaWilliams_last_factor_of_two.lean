import Mathlib
import Definitions.Def_ShuniaWilliams
import P2MRelease.Close
import Proofs.Sol_ShuniaWilliams_last_factor_of_two

namespace ShuniaWilliams
open Polynomial in
theorem last_factor_of_two (n : ℕ) (hn : IsWilliamsNumber n) :
    let s : ℤ := if n % 4 = 1 then 1 else -1
    (∀ p ∈ n.primeFactors,
      ((p ^ 2 - 1) ∣ (n - p) ↔ Odd (((n : ℤ) - s) / ((p : ℤ) - s))) ∧
      (Odd (((n : ℤ) - s) / ((p : ℤ) - s)) ↔
        padicValInt 2 ((p : ℤ) - s) = padicValInt 2 ((n : ℤ) - s))) ∧
    (n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 →
      Odd n.primeFactors.card ∧
      ∀ r : ℕ, IsLeastNonDivisor r (n * (n - 1)) →
        ((2 ^ (n - 1) ≡ 1 [MOD n] ∧
            ((X : (ZMod n)[X]) ^ r - C 2) ∣ (1 + X) ^ n - (1 + X ^ n)) ↔
          ∀ p ∈ n.primeFactors, Even (((n : ℤ) - s) / ((p : ℤ) - s)) →
            (n % 3 = 2 → ∀ a : ZMod p, a ^ 3 = 2 →
              1 - a + a ^ 2 ≠ 0 ∧ IsSquare (1 - a + a ^ 2)) ∧
            (n % 12 = 7 → p % 8 = 7 ∧ ∀ b : ZMod p, b ^ 2 = 2 → ¬ IsSquare b →
              1 - b ≠ 0 ∧ IsSquare (1 - b)))) ∧
    (n % 24 = 5 ∨ n % 24 = 11 ∨ n % 24 = 19 →
      ∀ r : ℕ, IsLeastNonDivisor r (n * (n - 1)) →
        2 ^ (n - 1) ≡ 1 [MOD n] ∧
          ((X : (ZMod n)[X]) ^ r - C 2) ∣ (1 + X) ^ n - (1 + X ^ n)) := by
  p2m_close @P2MRelease.sol_ShuniaWilliams_last_factor_of_two
end ShuniaWilliams
