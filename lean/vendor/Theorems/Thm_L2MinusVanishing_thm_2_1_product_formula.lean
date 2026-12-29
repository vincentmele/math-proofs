/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.thm_2_1_product_formula`, Prove2Me theorem 5805378b-c0f7-55ec-a17c-6fa69db0a052
  https://prove2.me/theorems/5805378b-c0f7-55ec-a17c-6fa69db0a052
Statement by vincentmele, published 2026-12-26 20:08 UTC.
Proof used: accepted submission f78c1245-48dc-43a4-bf8a-515009649d16 by vincentmele,
  submitted 2026-12-27 02:20 UTC, accepted 2026-12-27 02:21 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_thm_2_1_product_formula.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:08 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_thm_2_1_product_formula`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_thm_2_1_product_formula

namespace L2MinusVanishing

theorem thm_2_1_product_formula (n : ℕ) (hn : IsOddComposite n) :
    (L2minus n : ℚ) =
      (1 / 2) * ∏ p ∈ n.primeFactors, ((uP n p + vP n p : ℤ) : ℚ) -
        (1 / 2) * (∏ p ∈ Epart n, ((uP n p + vP n p : ℤ) : ℚ)) *
          ∏ p ∈ Opart n, ((uP n p - vP n p : ℤ) : ℚ) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_thm_2_1_product_formula

end L2MinusVanishing
