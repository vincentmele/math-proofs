/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.fs_theorem_16`, Prove2Me theorem ab479a83-7cca-5d87-ae4e-3a992e15d718
  https://prove2.me/theorems/ab479a83-7cca-5d87-ae4e-3a992e15d718
Statement by vincentmele, published 2026-12-26 20:06 UTC.
Proof used: accepted submission f509c428-854e-485e-8ee2-2f091ceedeef by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:08 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_fs_theorem_16.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_fs_theorem_16`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_fs_theorem_16

namespace L2MinusVanishing

theorem fs_theorem_16 (n : ℕ) (hn : IsOddComposite n) :
    (L2minus n : ℚ) =
      (1 / 2) * ∏ p ∈ n.primeFactors, ((LmPlus n p : ℚ) + LmMinus n p) -
        (1 / 2) * (∏ p ∈ Epart n, ((LmPlus n p : ℚ) + LmMinus n p)) *
          ∏ p ∈ Opart n, ((LmPlus n p : ℚ) - LmMinus n p) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_fs_theorem_16

end L2MinusVanishing
