/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.JointResidue1145.fibre_sum`, Prove2Me theorem 819938ad-931f-5da4-9504-3772ce0510e2
  https://prove2.me/theorems/819938ad-931f-5da4-9504-3772ce0510e2
Statement by vincentmele, published 2026-12-21 22:29 UTC.
Proof used: accepted submission 12a45483-a1d3-44ee-963c-902598f96bce by vincentmele,
  submitted 2026-12-21 22:36 UTC, accepted 2026-12-21 22:37 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_JointResidue1145_fibre_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:29 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_fibre_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_JointResidue1145
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_JointResidue1145_fibre_sum

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.JointResidue1145

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

theorem HughesCSP.JointResidue1145.fibre_sum (S : Finset ℕ) (Ω : (p : ℕ) → Finset (ZMod p)) (Y1 Y2 : ℕ) (G : ℕ → Prop) [DecidablePred G] :
    (∑ m ∈ (Ioc Y1 Y2).image (F S Ω),
        if G m then (((Ioc Y1 Y2).filter (fun n => F S Ω n = m)).card : ℝ) else 0) =
      (((Ioc Y1 Y2).filter (fun n => G (F S Ω n))).card : ℝ) := by p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_fibre_sum
