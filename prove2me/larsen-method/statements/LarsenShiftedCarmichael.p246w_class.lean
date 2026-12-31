import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246w_class (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) (t : ℤ)
    (ht : PlusMinusOne12 t) (h1 : Mod12First r m t) (h2 : Mod12Second r m t) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ m / Int.gcd r m ∣ q ∧ carLam (Int.gcd r m) ∣ q ∧
      Int.gcd a q = 1 ∧ (∃ n : ℤ, n ≡ a [ZMOD q] ∧ PlusMinusOne12 n) ∧
      a ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)] ∧
      a * (Int.gcd r m : ℤ) ≡ 1 [ZMOD (carLam (Int.gcd r m) : ℕ)] := by
  sorry

end LarsenShiftedCarmichael
