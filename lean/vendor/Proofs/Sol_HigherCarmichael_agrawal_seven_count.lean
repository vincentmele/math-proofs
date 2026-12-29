/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.agrawal_seven_count`, Prove2Me theorem d2afebd1-f260-5b81-a289-77056f12df7d
  https://prove2.me/theorems/d2afebd1-f260-5b81-a289-77056f12df7d
Submission a63f6b8d-4920-46d0-a990-8840cd9c4fac by vincentmele,
  submitted 2026-12-24 17:37 UTC, accepted 2026-12-24 17:38 UTC.
Statement by vincentmele, published 2026-12-24 16:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:38 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_agrawal_seven_count`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_agrawal_count_every_r
open Real Filter
open scoped Topology

namespace HigherCarmichael

private theorem p210n_supply_84 (σ β : ℝ) (hS : SupplyCubic84 σ β) : SupplyCubicClass 7 2 σ β := by
  have h : (fun p : ℕ => p % 84 = 23) = (fun p : ℕ => p % 12 = 11 ∧ p % 7 = 2) := by
    funext p; apply propext; omega
  unfold SupplyCubic84 at hS
  unfold SupplyCubicClass
  rw [h] at hS
  exact hS

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_agrawal_seven_count (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyCubic84 σ β) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε) ≤
      ({n : ℕ | Squarefree n ∧ (∀ p ∈ n.primeFactors, p % 7 = 2) ∧ n % 7 = 2 ∧
          IsAgrawalCounterexample 7 n ∧ (n : ℝ) ≤ T}.ncard : ℝ) :=
  agrawal_count_every_r 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hGRH σ β hσ hβ
    h1 h2 (p210n_supply_84 σ β hS) ε hε
