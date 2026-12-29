/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.howe_assumption_corollary`, Prove2Me theorem d0f52ca5-1550-5c7d-97c4-9cab86ba5508
  https://prove2.me/theorems/d0f52ca5-1550-5c7d-97c4-9cab86ba5508
Statement by vincentmele, published 2026-12-24 16:26 UTC.
Proof used: accepted submission 0a474d89-7494-48df-b8f0-9f200f41a7d0 by vincentmele,
  submitted 2026-12-24 17:09 UTC, accepted 2026-12-24 17:13 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_howe_assumption_corollary.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_howe_assumption_corollary`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_howe_assumption_corollary
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem howe_assumption_corollary (hGRH : ABCarmichael.GRHStatement) (u v : ℝ) (hv : 1 < v)
    (hvu : v < u) (h1 : 1 / 2 < v / u - 1 / v) (h2 : 2 < 3 * v / u - 1 / v)
    (hA : ∀ᶠ y : ℝ in atTop, y ^ v ≤
      ({q : ℕ | q.Prime ∧ (q : ℝ) < y ^ u ∧
        ∀ ℓ ∈ ((q ^ 2 - 1) * (q ^ 2 + q + 1) : ℕ).primeFactors, (ℓ : ℝ) ≤ y}.ncard : ℝ)) :
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ IsRigidCarmichael 3 n := by p2m_close @P2MRelease.sol_HigherCarmichael_howe_assumption_corollary

end HigherCarmichael
