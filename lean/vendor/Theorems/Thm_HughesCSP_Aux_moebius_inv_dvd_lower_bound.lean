/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HughesCSP.Aux.moebius_inv_dvd_lower_bound`, Prove2Me theorem 201326d1-6db4-559b-acdb-f072af1ddc13
  https://prove2.me/theorems/201326d1-6db4-559b-acdb-f072af1ddc13
Statement by vincentmele, published 2026-12-21 22:06 UTC.
Proof used: accepted submission 42a8fa2d-824f-4305-bef0-178780e22a1f by vincentmele,
  submitted 2026-12-21 22:10 UTC, accepted 2026-12-21 22:11 UTC;
  its module is `vendor/Proofs/Sol_HughesCSP_Aux_moebius_inv_dvd_lower_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 22:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HughesCSP_Aux_moebius_inv_dvd_lower_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4AuxResults
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HughesCSP_Aux_moebius_inv_dvd_lower_bound

set_option maxSynthPendingDepth 3

open HughesCSP HughesCSP.Aux

open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

theorem HughesCSP.Aux.moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by p2m_close @P2MRelease.sol_HughesCSP_Aux_moebius_inv_dvd_lower_bound
