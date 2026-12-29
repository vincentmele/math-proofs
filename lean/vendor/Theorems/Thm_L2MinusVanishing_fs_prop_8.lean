/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.fs_prop_8`, Prove2Me theorem 6b50a53c-4a54-56a9-9bfb-c0825ca69277
  https://prove2.me/theorems/6b50a53c-4a54-56a9-9bfb-c0825ca69277
Statement by vincentmele, published 2026-12-26 20:00 UTC.
Proof used: accepted submission bb934d87-d621-42ab-8ee1-247e694c456d by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_fs_prop_8.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_fs_prop_8`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_fs_prop_8

namespace L2MinusVanishing

theorem fs_prop_8 (n : ℕ) (hn : IsOddComposite n) (a b : ℤ)
    (hJ : jacobiSym (quadPoly a b).discr n = -1) :
    WilliamsClasses.FrobeniusPseudoprime (quadPoly a b) n ↔
      ∀ p ∈ n.primeFactors, LocalMinusTest n p (n.factorization p) a b := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_fs_prop_8

end L2MinusVanishing
