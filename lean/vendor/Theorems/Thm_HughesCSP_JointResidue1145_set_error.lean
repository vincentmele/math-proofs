/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.JointResidue1145.set_error`, Prove2Me theorem 9182513d-2982-526d-aa49-0b4ac341f5bf
  https://prove2.me/theorems/9182513d-2982-526d-aa49-0b4ac341f5bf
Statement by vincentmele, published 2026-12-21 22:29 UTC.
Proof used: accepted submission e7f5deba-8500-4ee4-bad4-460cdfd3b99a by vincentmele,
  submitted 2026-12-21 22:36 UTC, accepted 2026-12-21 22:37 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_JointResidue1145_set_error.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:29 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_set_error`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_JointResidue1145
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_JointResidue1145_set_error

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.JointResidue1145

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

theorem HughesCSP.JointResidue1145.set_error (Y1 Y2 d : ℕ) (hd : 0 < d) (R : Finset ℕ) (hR : R ⊆ range d) :
    |(((Ioc Y1 Y2).filter (fun n => n % d ∈ R)).card : ℝ) -
      (R.card : ℝ) * (((Y2 - Y1 : ℕ) : ℝ) / d)| ≤ R.card := by p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_set_error
