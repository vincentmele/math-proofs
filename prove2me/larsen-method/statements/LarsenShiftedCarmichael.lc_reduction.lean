import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace LarsenShiftedCarmichael

theorem lc_reduction (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) :
    ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Nat.Coprime P₀ m ∧ r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧
      IsLCCompatible r' (P₀ * m) ∧ Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧
      ∃ t : ℤ, LCClass r' (P₀ * m) t ∧ t ≡ 1 [ZMOD 12] := by
  sorry

end LarsenShiftedCarmichael
