import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_square (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (b : ℤ) (m τ : ℕ)
    (hodd : ∀ q ∈ Q, Odd (orderOf ((b * m : ℤ) : ZMod q)))
    (hmτ : (m : ℤ) * τ ≡ b [ZMOD ((∏ q ∈ Q, q : ℕ) : ℤ)]) :
    IsSquare ((τ : ℕ) : ZMod (∏ q ∈ Q, q)) ∧ Nat.Coprime τ (∏ q ∈ Q, q) := by
  sorry

end LarsenShiftedCarmichael
