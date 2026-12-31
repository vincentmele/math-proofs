/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.JointResidue1145.class_error`, Prove2Me theorem 3a555fe0-e451-575f-a2c3-11feb8cc2a1c
  https://prove2.me/theorems/3a555fe0-e451-575f-a2c3-11feb8cc2a1c
Statement by vincentmele, published 2026-12-21 22:29 UTC.
Proof used: accepted submission 09c87bd0-f5f7-4aa6-93f4-181c6f362968 by vincentmele,
  submitted 2026-12-21 22:36 UTC, accepted 2026-12-21 22:37 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_JointResidue1145_class_error.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:29 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_class_error`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_JointResidue1145
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_JointResidue1145_class_error

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.JointResidue1145

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

theorem HughesCSP.JointResidue1145.class_error (Y1 Y2 d v : ℕ) (hd : 0 < d) :
    |((((Ioc Y1 Y2).filter (fun n => Nat.ModEq d n v)).card : ℕ) : ℝ) -
      ((Y2 - Y1 : ℕ) : ℝ) / d| ≤ 1 := by p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_class_error
