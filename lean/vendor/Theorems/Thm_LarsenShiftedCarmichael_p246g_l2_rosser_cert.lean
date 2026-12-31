/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246g_l2_rosser_cert`, Prove2Me theorem 71c2e225-0c17-5f1d-b5f0-3a1e21977489
  https://prove2.me/theorems/71c2e225-0c17-5f1d-b5f0-3a1e21977489
Statement by vincentmele, published 2026-12-29 17:40 UTC.
Proof used: accepted submission b4ad2495-162b-4872-a71e-c0c04c01508b by vincentmele,
  submitted 2026-12-29 17:46 UTC, accepted 2026-12-29 17:46 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246g_l2_rosser_cert.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_rosser_cert`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246g_l2_rosser_cert

namespace LarsenShiftedCarmichael

theorem p246g_l2_rosser_cert (P D : ℕ) (hP : Squarefree P) (hD : ∀ p ∈ P.primeFactors, p < D) :
    MathlibNt.SieveTheory.LinearSieve.IsLowerMoebiusOn P
      (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight P D) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_rosser_cert

end LarsenShiftedCarmichael
