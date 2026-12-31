/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.JointResidue1145.abs_rem_le`, Prove2Me theorem 05b18d8b-d1bd-534a-a7a3-93ae5b8a2bf1
  https://prove2.me/theorems/05b18d8b-d1bd-534a-a7a3-93ae5b8a2bf1
Statement by vincentmele, published 2026-12-21 22:30 UTC.
Proof used: accepted submission 0296a541-c6fc-44b8-9909-d8843a7aef55 by vincentmele,
  submitted 2026-12-21 22:36 UTC, accepted 2026-12-21 22:37 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_JointResidue1145_abs_rem_le.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:30 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_abs_rem_le`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_JointResidue1145
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_JointResidue1145_abs_rem_le

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.JointResidue1145

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

theorem HughesCSP.JointResidue1145.abs_rem_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p))
    (hpos : ∀ p ∈ S, 0 < (Ω p).card) (hlt : ∀ p ∈ S, (Ω p).card < p)
    (Y1 Y2 : ℕ) (D : ℝ) (hD : 1 ≤ D) {d : ℕ} (hd : d ∣ ∏ p ∈ S, p) :
    |(residueSieve S hS Ω hpos hlt Y1 Y2 D hD).rem d| ≤ ∏ p ∈ d.primeFactors, ((Ω p).card : ℝ) := by p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_abs_rem_le
