/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.thm_2_4_criterion`, Prove2Me theorem cf8547a5-c561-53c6-ac65-caf857899b8e
  https://prove2.me/theorems/cf8547a5-c561-53c6-ac65-caf857899b8e
Statement by vincentmele, published 2026-12-26 20:13 UTC.
Proof used: accepted submission aa0c50c4-d86a-4f05-b27a-a2f6a00c5537 by vincentmele,
  submitted 2026-12-27 02:27 UTC, accepted 2026-12-27 02:27 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_thm_2_4_criterion.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:13 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_thm_2_4_criterion`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_thm_2_4_criterion

namespace L2MinusVanishing

theorem thm_2_4_criterion (n : ℕ) (hn : IsOddComposite n) :
    L2minus n ≠ 0 ↔
      (∀ p ∈ n.primeFactors, 0 < uP n p + vP n p) ∧
        ((∃ p ∈ Opart n, 0 < uP n p ∧ 0 < vP n p) ∨
          Odd ((Opart n).filter (fun p : ℕ => 0 < vP n p)).card) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_thm_2_4_criterion

end L2MinusVanishing
