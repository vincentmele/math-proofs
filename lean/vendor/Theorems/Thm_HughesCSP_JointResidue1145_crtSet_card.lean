/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.JointResidue1145.crtSet_card`, Prove2Me theorem 3cea5520-fefd-5725-81b9-c33f1dd2ac0a
  https://prove2.me/theorems/3cea5520-fefd-5725-81b9-c33f1dd2ac0a
Statement by vincentmele, published 2026-12-21 22:30 UTC.
Proof used: accepted submission c015bb18-37f4-49b2-9d57-d797cc116106 by vincentmele,
  submitted 2026-12-21 22:35 UTC, accepted 2026-12-21 22:36 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_JointResidue1145_crtSet_card.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:30 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_crtSet_card`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_JointResidue1145
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_JointResidue1145_crtSet_card

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.JointResidue1145

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

theorem HughesCSP.JointResidue1145.crtSet_card (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p)) :
    (crtSet T Ω).card = ∏ p ∈ T, (Ω p).card := by p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_crtSet_card
