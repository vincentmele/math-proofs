/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.JointResidue1145.siftedSum_eq`, Prove2Me theorem 2793336d-02ec-5a17-aa9e-9776bbcd0453
  https://prove2.me/theorems/2793336d-02ec-5a17-aa9e-9776bbcd0453
Statement by vincentmele, published 2026-12-21 22:29 UTC.
Proof used: accepted submission 4746217a-35f8-43b7-88c7-b0e8d27db363 by vincentmele,
  submitted 2026-12-21 22:36 UTC, accepted 2026-12-21 22:37 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_JointResidue1145_siftedSum_eq.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:29 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_siftedSum_eq`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_JointResidue1145
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_JointResidue1145_siftedSum_eq

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.JointResidue1145

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

theorem HughesCSP.JointResidue1145.siftedSum_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (Y1 Y2 : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    (residueSieve S hS Ω hpos hlt Y1 Y2 D hD).siftedSum =
      (((Ioc Y1 Y2).filter (fun n => ∀ p ∈ S, ((n : ℕ) : ZMod p) ∉ Ω p)).card : ℝ) := by p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_siftedSum_eq
