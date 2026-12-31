/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_lemma_11`, Prove2Me theorem 6052ce2e-94b8-5c3b-85e2-78c6cab5952f
  https://prove2.me/theorems/6052ce2e-94b8-5c3b-85e2-78c6cab5952f
Statement by vincentmele, published 2026-12-30 00:45 UTC.
Proof used: accepted submission 08f31b01-351b-47f0-8fc6-32795d7d6ea5 by vincentmele,
  submitted 2026-12-30 01:03 UTC, accepted 2026-12-30 01:04 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_lemma_11.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:45 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_lemma_11`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_lemma_11

namespace LarsenShiftedCarmichael

theorem p246r_lemma_11 (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (m : ℝ) (hm : 0 < m)
    (hmq : ∀ q ∈ S, m ≤ (q : ℝ)) :
    (1 - (S.card : ℝ) / m) * ((∏ q ∈ S, q : ℕ) : ℝ) ≤ (((∏ q ∈ S, q).totient : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_lemma_11

end LarsenShiftedCarmichael
