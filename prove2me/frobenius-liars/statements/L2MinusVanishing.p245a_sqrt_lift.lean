import Mathlib
import Definitions.Def_L2MinusVanishing
open Polynomial

namespace L2MinusVanishing

theorem p245a_sqrt_lift (p r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hr : r ≠ 0) (y : ZMod (p ^ r)) (hy : IsUnit y)
    (hsq : IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) y)) : IsSquare y := by
  sorry

end L2MinusVanishing
