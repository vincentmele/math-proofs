import Mathlib
import Definitions.Def_L2MinusVanishing
open Polynomial

namespace L2MinusVanishing

theorem p245a_field_count {k : Type} [Field k] [Finite k] (d : ℕ) :
    Nat.card {z : k // z ≠ 0 ∧ z ^ d = 1} = Nat.gcd (Nat.card k - 1) d := by
  sorry

end L2MinusVanishing
