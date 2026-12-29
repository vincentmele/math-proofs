import Mathlib
import Definitions.Def_L2MinusVanishing
open Polynomial

namespace L2MinusVanishing

theorem p245a_inert_omega (p r n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (hpn : p ∣ n)
    (d0 : ZMod p) (hd0 : ¬ IsSquare d0) (D : ZMod (p ^ r))
    (hD : ZMod.castHom (dvd_pow_self p hr) (ZMod p) D = d0) :
    Nat.card {α : QuadraticAlgebra (ZMod (p ^ r)) D 0 // α ^ (n ^ 2 - 1) = 1 ∧ α ^ n = star α ∧
        ZMod.castHom (dvd_pow_self p hr) (ZMod p) α.im ≠ 0} + Nat.gcd (n - 1) (p - 1) =
      Nat.gcd (p ^ 2 - 1) (n - p) := by
  sorry

end L2MinusVanishing
