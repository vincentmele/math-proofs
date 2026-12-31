/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_dichotomy`, Prove2Me theorem a1fbeb5b-9943-5318-bdb8-dddf6f00fee0
  https://prove2.me/theorems/a1fbeb5b-9943-5318-bdb8-dddf6f00fee0
Statement by vincentmele, published 2026-12-30 03:16 UTC.
Proof used: accepted submission be1145d3-72f0-433c-b0a3-6540e469417b by vincentmele,
  submitted 2026-12-30 03:17 UTC, accepted 2026-12-30 03:18 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_dichotomy.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 03:16 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_dichotomy`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_dichotomy

namespace LarsenShiftedCarmichael

theorem p246z_dichotomy {G : Type} [CommGroup G] [Fintype G] (e r : ℕ) (hr : Odd r)
    (hcard : Fintype.card G = 2 ^ e * r) (Pop : Set G) (hPop : ∀ g ∈ Pop, ∃ g' : G, g' ^ r = g) :
    (∀ h : G, (∃ g : G, g ^ r = h) →
      ∃ l : List G, (∀ s ∈ l, s ∈ Pop) ∧ l.prod = h ∧ l.length < 2 ^ e) ∨
    (∃ χ : G →* ℤˣ, χ ≠ 1 ∧ ∀ g : G, g ^ r ∈ Pop → χ g = 1) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_dichotomy

end LarsenShiftedCarmichael
