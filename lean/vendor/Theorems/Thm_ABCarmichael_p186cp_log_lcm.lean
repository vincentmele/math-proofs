/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cp_log_lcm`, Prove2Me theorem 29ce5ea8-2c38-5e58-b8dc-e4ecf4410fa2
  https://prove2.me/theorems/29ce5ea8-2c38-5e58-b8dc-e4ecf4410fa2
Statement by vincentmele, published 2026-12-23 04:45 UTC.
Proof used: accepted submission 5c581414-5835-4700-ae56-7699161aeeae by vincentmele,
  submitted 2026-12-23 04:57 UTC, accepted 2026-12-23 04:57 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cp_log_lcm.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:45 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cp_log_lcm`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_log_lcm
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_log_lcm (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (α : ℝ) (hα : 0 < α) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ (p : ℝ) ≤ x ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) →
      Real.log (P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs) : ℕ) ≤ CL * x ^ α := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_log_lcm

end ABCarmichael
