import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace LarsenShiftedCarmichael

theorem p246b_ab1_red_minus (b : ℤ) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsABCompatible (-1) b r m) :
    ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Squarefree P₀ ∧ Nat.Coprime P₀ (m * b.natAbs) ∧
      P₀.primeFactors.card ≤ 2 ∧
      r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧ IsABCompatible (-1) b r' (P₀ * m) ∧
      Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧ ∃ t : ℤ, ABClass (-1) b r' (P₀ * m) t ∧ ABStar (-1) t := by
  sorry

end LarsenShiftedCarmichael
