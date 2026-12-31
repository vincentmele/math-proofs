/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lc_necessity`, Prove2Me theorem 2d9e1506-201c-52f8-93f2-821f41ab34aa
  https://prove2.me/theorems/2d9e1506-201c-52f8-93f2-821f41ab34aa
Statement by vincentmele, published 2026-12-30 18:56 UTC.
Proof used: accepted submission 2453d4a3-5091-4cdf-8b25-2a08910c1c57 by vincentmele,
  submitted 2026-12-30 19:29 UTC, accepted 2026-12-30 19:31 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lc_necessity.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:56 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lc_necessity`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lc_necessity

namespace LarsenShiftedCarmichael

theorem lc_necessity (m : ℕ) (hm : 0 < m) (r : ℤ) (n : ℕ)
    (hn : ABCarmichael.IsABCarmichael (-1) (-1) n) (hnr : (n : ℤ) ≡ r [ZMOD m]) :
    IsLCCompatible r m := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lc_necessity

end LarsenShiftedCarmichael
