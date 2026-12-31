import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246y_verify (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (a : ℤ) (ha : Int.gcd a q = 1)
    (S : Finset ℕ) (hSne : S.Nonempty) (pk : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ g < p ∧ p < pk)
    (hpk : pk.Prime ∧ pk % 4 = 3 ∧ g < pk)
    (hcopS : ∀ p ∈ S, Nat.Coprime ((p - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hcopk : Nat.Coprime ((pk - 1) / 2) (q * g * ∏ p' ∈ S, p'))
    (hmod : ((pk * ∏ p ∈ S, p : ℕ) : ℤ) ≡ a [ZMOD q])
    (hsq : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ ∏ p ∈ insert pk S, (p - 1) / 2 →
      jacobiSym ((g * (pk * ∏ p ∈ S, p) : ℕ) : ℤ) ℓ = 1) :
    ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
      (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
      Odd (carLam P / 2) ∧ Nat.Coprime (carLam P / 2) q ∧ Nat.Coprime (carLam P / 2) (g * P) ∧
      (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((g * P : ℕ) : ZMod (carLam P / 2))) := by
  sorry

end LarsenShiftedCarmichael
