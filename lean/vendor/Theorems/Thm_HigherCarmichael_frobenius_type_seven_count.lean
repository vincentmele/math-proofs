/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.frobenius_type_seven_count`, Prove2Me theorem 60c270f1-c8f2-5b77-998a-3928dd522412
  https://prove2.me/theorems/60c270f1-c8f2-5b77-998a-3928dd522412
Statement by vincentmele, published 2026-12-24 16:26 UTC.
Proof used: accepted submission 461271c9-c6f7-4f8d-b685-f5a93d919789 by vincentmele,
  submitted 2026-12-24 17:35 UTC, accepted 2026-12-24 17:36 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_frobenius_type_seven_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_frobenius_type_seven_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_frobenius_type_seven_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem frobenius_type_seven_count (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyQuartic504 σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | IsFrobeniusType n ∧ ShuniaWilliams.IsCarmichaelOfOrder 3 n ∧
          ¬ IsRigidCarmichael 3 n ∧ ShuniaWilliams.IsWilliamsNumber n ∧
          (∀ p ∈ n.primeFactors, p % 7 = 2) ∧ n % 7 = 2 ∧ IsAgrawalCounterexample 7 n ∧
          (n : ℝ) ≤ T}.ncard : ℝ) := by p2m_close @P2MRelease.sol_HigherCarmichael_frobenius_type_seven_count

end HigherCarmichael
