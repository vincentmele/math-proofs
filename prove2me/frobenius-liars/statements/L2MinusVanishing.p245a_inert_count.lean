import Mathlib
import Definitions.Def_L2MinusVanishing
open Polynomial

namespace L2MinusVanishing

open Classical in
theorem p245a_inert_count (p r n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (hpn : p ∣ n) :
    2 * (Finset.univ.filter fun xy : ZMod (p ^ r) × ZMod (p ^ r) =>
      IsUnit (xy.1 ^ 2 - 4 * xy.2) ∧
      ¬ IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) (xy.1 ^ 2 - 4 * xy.2)) ∧ IsUnit xy.2 ∧
      (X ^ 2 + C xy.1 * X + C xy.2) ∣ (X ^ n + X + C xy.1)).card + Nat.gcd (n - 1) (p - 1) =
      Nat.gcd (p ^ 2 - 1) (n - p) := by
  sorry

end L2MinusVanishing
