/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_tau_sum`, Prove2Me theorem 33ce6dc9-dbd0-5087-b931-cbd101b97a3a
  https://prove2.me/theorems/33ce6dc9-dbd0-5087-b931-cbd101b97a3a
Statement by vincentmele, published 2026-12-30 04:18 UTC.
Proof used: accepted submission eff65df1-271e-4570-9c3b-f4152dcedae3 by vincentmele,
  submitted 2026-12-30 04:37 UTC, accepted 2026-12-30 04:39 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_tau_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:18 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_tau_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_tau_sum

namespace LarsenShiftedCarmichael

theorem p246n_tau_sum (j : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) :
    ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree, (j : ℝ) ^ q.primeFactors.card ≤
      Q * (1 + Real.log Q) ^ j := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_tau_sum

end LarsenShiftedCarmichael
