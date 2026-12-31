/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.ab_necessity`, Prove2Me theorem e0cd4ae1-dc13-5e41-bfaa-1abd27ea87b8
  https://prove2.me/theorems/e0cd4ae1-dc13-5e41-bfaa-1abd27ea87b8
Statement by vincentmele, published 2026-12-31 02:11 UTC.
Proof used: accepted submission 9204b557-89e6-4958-aede-e9266c413bce by vincentmele,
  submitted 2026-12-31 02:38 UTC, accepted 2026-12-31 02:40 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_ab_necessity.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:11 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_necessity`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_ab_necessity

namespace LarsenShiftedCarmichael

theorem ab_necessity (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ) (n : ℕ)
    (hn : ABCarmichael.IsABCarmichael a b n) (hnb : Int.gcd n b = 1) (hnr : (n : ℤ) ≡ r [ZMOD m]) :
    IsABCompatible a b r m := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_necessity

end LarsenShiftedCarmichael
