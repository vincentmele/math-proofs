import Mathlib
import Definitions.Def_L2MinusVanishing
open Polynomial

namespace L2MinusVanishing

theorem p245a_unit_iff (p r : ℕ) (hp : p.Prime) (hr : r ≠ 0) (y : ZMod (p ^ r)) :
    IsUnit y ↔ ZMod.castHom (dvd_pow_self p hr) (ZMod p) y ≠ 0 := by
  sorry

end L2MinusVanishing
