/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.agrawal_count_every_r`, Prove2Me theorem 4ef4f6ef-46f6-5e58-9286-2e741f29a89b
  https://prove2.me/theorems/4ef4f6ef-46f6-5e58-9286-2e741f29a89b
Statement by vincentmele, published 2026-12-24 16:25 UTC.
Proof used: accepted submission e778d638-7f4c-43fa-9f90-1699cf3eed39 by vincentmele,
  submitted 2026-12-24 17:35 UTC, accepted 2026-12-24 17:36 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_agrawal_count_every_r.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_agrawal_count_every_r`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_agrawal_count_every_r
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem agrawal_count_every_r (r c : ℕ) (hr : r.Prime) (hcr : c < r) (hc3 : c ^ 3 % r = 1)
    (hc1 : c ≠ 1) (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyCubicClass r c σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | Squarefree n ∧ (∀ p ∈ n.primeFactors, p % r = c) ∧ n % r = c ∧
          IsAgrawalCounterexample r n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by p2m_close @P2MRelease.sol_HigherCarmichael_agrawal_count_every_r

end HigherCarmichael
