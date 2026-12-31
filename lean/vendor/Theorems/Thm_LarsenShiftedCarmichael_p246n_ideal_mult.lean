/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_ideal_mult`, Prove2Me theorem 9f122b42-b338-5f95-9942-08a6b8db32e0
  https://prove2.me/theorems/9f122b42-b338-5f95-9942-08a6b8db32e0
Statement by vincentmele, published 2026-12-30 04:50 UTC.
Proof used: accepted submission f9ae8f9f-6d43-4ad6-9e77-1f1324b83323 by vincentmele,
  submitted 2026-12-30 05:01 UTC, accepted 2026-12-30 05:01 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_ideal_mult.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_ideal_mult`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_ideal_mult

namespace LarsenShiftedCarmichael

open NumberField in
theorem p246n_ideal_mult (K : Type) [Field K] [NumberField K] (m n : ℕ) (hmn : m.Coprime n) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} =
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} * Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_ideal_mult

end LarsenShiftedCarmichael
