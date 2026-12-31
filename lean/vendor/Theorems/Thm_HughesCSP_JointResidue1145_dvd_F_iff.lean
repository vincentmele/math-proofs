/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.JointResidue1145.dvd_F_iff`, Prove2Me theorem d915360f-4095-5cb5-bf1d-3f6f42fae5df
  https://prove2.me/theorems/d915360f-4095-5cb5-bf1d-3f6f42fae5df
Statement by vincentmele, published 2026-12-21 22:29 UTC.
Proof used: accepted submission 990d9428-315d-47dc-ad27-a9f4b4ab62ac by vincentmele,
  submitted 2026-12-21 22:36 UTC, accepted 2026-12-21 22:37 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_JointResidue1145_dvd_F_iff.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:29 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_dvd_F_iff`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_JointResidue1145
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_JointResidue1145_dvd_F_iff

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.JointResidue1145

open scoped BigOperators ArithmeticFunction.omega

open Finset SelbergPack

theorem HughesCSP.JointResidue1145.dvd_F_iff (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Ω : (p : ℕ) → Finset (ZMod p)) {d : ℕ} (hd : d ∣ ∏ p ∈ S, p) (n : ℕ) :
    d ∣ F S Ω n ↔ ∀ p ∈ d.primeFactors, ((n : ℕ) : ZMod p) ∈ Ω p := by p2m_close @P2MRelease.sol_HughesCSP_JointResidue1145_dvd_F_iff
