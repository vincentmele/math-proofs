/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245a_inert_omega`, Prove2Me theorem 76ff3141-2119-5447-a136-e9951f92c782
  https://prove2.me/theorems/76ff3141-2119-5447-a136-e9951f92c782
Statement by vincentmele, published 2026-12-27 01:37 UTC.
Proof used: accepted submission bafd0d5b-a7d9-4b24-819b-a9b3c2995edd by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:08 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245a_inert_omega.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:37 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_inert_omega`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245a_inert_omega
open Polynomial

namespace L2MinusVanishing

theorem p245a_inert_omega (p r n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hr : r ≠ 0) (hn : 0 < n) (hpn : p ∣ n)
    (d0 : ZMod p) (hd0 : ¬ IsSquare d0) (D : ZMod (p ^ r))
    (hD : ZMod.castHom (dvd_pow_self p hr) (ZMod p) D = d0) :
    Nat.card {α : QuadraticAlgebra (ZMod (p ^ r)) D 0 // α ^ (n ^ 2 - 1) = 1 ∧ α ^ n = star α ∧
        ZMod.castHom (dvd_pow_self p hr) (ZMod p) α.im ≠ 0} + Nat.gcd (n - 1) (p - 1) =
      Nat.gcd (p ^ 2 - 1) (n - p) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_inert_omega

end L2MinusVanishing
