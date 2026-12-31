import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246w_witness (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) (q : ℕ) (a : ℤ) (hq : 0 < q)
    (hAq : m / Int.gcd r m ∣ q) (hBq : carLam (Int.gcd r m) ∣ q) (hcop : Int.gcd a q = 1)
    (ha1 : a ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)])
    (ha2 : a * (Int.gcd r m : ℤ) ≡ 1 [ZMOD (carLam (Int.gcd r m) : ℕ)])
    (P : ℕ) (hPsq : Squarefree P) (hPodd : Odd P) (hP2 : 2 ≤ P.primeFactors.card)
    (hPp : ∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ Int.gcd r m)
    (hlam : Odd (carLam P / 2)) (hlq : Nat.Coprime (carLam P / 2) q)
    (hlg : Nat.Coprime (carLam P / 2) (Int.gcd r m * P))
    (hinv : (a : ZMod q)⁻¹ * (P : ZMod q) = 1)
    (hsq : IsSquare (((Int.gcd r m * P : ℕ)) : ZMod (carLam P / 2))) :
    SquareWitness r m (Int.gcd r m * P) := by
  sorry

end LarsenShiftedCarmichael
