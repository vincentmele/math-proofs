/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.agrawal_seven_count`, Prove2Me theorem d2afebd1-f260-5b81-a289-77056f12df7d
  https://prove2.me/theorems/d2afebd1-f260-5b81-a289-77056f12df7d
Statement by vincentmele, published 2026-12-24 16:26 UTC.
Proof used: accepted submission a63f6b8d-4920-46d0-a990-8840cd9c4fac by vincentmele,
  submitted 2026-12-24 17:37 UTC, accepted 2026-12-24 17:38 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_agrawal_seven_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_agrawal_seven_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_agrawal_seven_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem agrawal_seven_count (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyCubic84 σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | Squarefree n ∧ (∀ p ∈ n.primeFactors, p % 7 = 2) ∧ n % 7 = 2 ∧
          IsAgrawalCounterexample 7 n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by p2m_close @P2MRelease.sol_HigherCarmichael_agrawal_seven_count

end HigherCarmichael
