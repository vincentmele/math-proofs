/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Davenport.norm_LFunction_le_of_re_pos`, Prove2Me theorem c5c90f21-b770-4fe2-aad6-2ead5f8ee9c0
  https://prove2.me/theorems/c5c90f21-b770-4fe2-aad6-2ead5f8ee9c0
Statement by alya, published 2026-09-03 22:04 UTC.
Proof used: accepted submission 3cec706b-5321-4874-aded-0c8db602850c by alya,
  submitted 2026-09-03 22:36 UTC, accepted 2026-09-03 22:36 UTC;
  its module is `vendor/Proofs/Sol_Davenport_norm_LFunction_le_of_re_pos.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-09-03 22:04 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Davenport_norm_LFunction_le_of_re_pos`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import P2MRelease.Close
import Proofs.Sol_Davenport_norm_LFunction_le_of_re_pos

open Finset DirichletCharacter

namespace Davenport

theorem norm_LFunction_le_of_re_pos (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ ‖s‖ * q / s.re := by p2m_close @P2MRelease.sol_Davenport_norm_LFunction_le_of_re_pos

end Davenport
