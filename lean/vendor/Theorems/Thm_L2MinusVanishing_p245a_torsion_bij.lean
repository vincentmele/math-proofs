/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245a_torsion_bij`, Prove2Me theorem 1739220e-dc5c-5766-9737-09e8597a1b58
  https://prove2.me/theorems/1739220e-dc5c-5766-9737-09e8597a1b58
Statement by vincentmele, published 2026-12-27 01:23 UTC.
Proof used: accepted submission 51d3deba-712d-4a64-81dd-15c289d0e564 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:53 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245a_torsion_bij.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_torsion_bij`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245a_torsion_bij
open Polynomial

namespace L2MinusVanishing

theorem p245a_torsion_bij {S k : Type*} [CommRing S] [CommRing k] (π : S →+* k)
    (hsurj : Function.Surjective π) (p r m : ℕ) (hp : p.Prime) (hr : 1 ≤ r)
    (hpS : (p : S) ^ r = 0) (hker : ∀ s, π s = 0 → (p : S) ∣ s) (hm : 0 < m) (hcop : Nat.Coprime m p) :
    Set.BijOn π {x : S | x ^ m = 1} {z : k | z ^ m = 1} := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245a_torsion_bij

end L2MinusVanishing
