import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246b_ab1_mult_plus (q : ℕ) (hq : 0 < q) (A : ℤ) (hA : Int.gcd A q = 1)
    (h12 : ∃ n : ℤ, n ≡ A [ZMOD q] ∧ (n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12])) (g : ℕ) (hg : 0 < g)
    (hgodd : Odd g) (hgsq : Squarefree g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (lambdaA 1 P / 2) ∧ Nat.Coprime (lambdaA 1 P / 2) q ∧
      Nat.Coprime (lambdaA 1 P / 2) (g * P) ∧ (A : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧
      IsSquare (((ε * ((g * P : ℕ) : ℤ) : ℤ)) : ZMod (lambdaA 1 P / 2)) := by
  sorry

end LarsenShiftedCarmichael
