/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.rigid_count_every_order`, Prove2Me theorem 78579370-2fc9-5bb0-ac32-9c183d05c44d
  https://prove2.me/theorems/78579370-2fc9-5bb0-ac32-9c183d05c44d
Submission fe8db3a5-5ae0-4751-a92d-b53d06a1bd26 by vincentmele,
  submitted 2026-12-24 17:35 UTC, accepted 2026-12-24 17:36 UTC.
Statement by vincentmele, published 2026-12-24 16:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_rigid_count_every_order`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_p210n_interp
import Theorems.Thm_HigherCarmichael_p210n_rigid_single
open Real Filter
open scoped Topology

namespace HigherCarmichael

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_rigid_count_every_order (m : ℕ) (hm : 1 ≤ m) (hGRH : ABCarmichael.GRHStatement) (σ β : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (h1 : σ < 1 / 2 - β) (h2 : σ < 1 - 3 * β)
    (hS : SupplyOrder m σ β) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - σ - 3 * β - ε₀) ≤
      ({n : ℕ | IsRigidCarmichael m n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by
  set X : ℝ := 1 - σ - 3 * β with hX
  have hX0 : 0 < X := by rw [hX]; linarith
  set ε : ℝ := min (ε₀ / 32) (min ((1 / 2 - β - σ) / 2) (min (X / 16) (1 / 2))) with hε
  have hε0 : 0 < ε :=
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by norm_num)))
  have hεa : ε ≤ ε₀ / 32 := min_le_left _ _
  have hεb : ε ≤ (1 / 2 - β - σ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε ≤ X / 16 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεd : ε ≤ 1 / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsingle := p210n_rigid_single hGRH m hm σ β ε hσ hβ hε0 hεd (by linarith)
    (by rw [hX] at hεc; linarith) hS
  set κ : ℝ := 1 - σ - 3 * (β + ε) - 5 * ε with hκ
  have hκX : κ = X - 8 * ε := by rw [hκ, hX]; ring
  have hκ0 : 0 < κ := by rw [hκX]; linarith
  have hint := p210n_interp (fun n => IsRigidCarmichael m n)
    (σ + 2 * (β + ε) + 2 * ε) κ (1 + ε) (by positivity) hκ0 (by positivity) hsingle (ε₀ / 2)
    (by linarith)
  filter_upwards [hint, eventually_ge_atTop (1 : ℝ)] with T hT hT1
  refine le_trans ?_ hT
  apply Real.rpow_le_rpow_of_exponent_le hT1
  have he : 0 < 1 + ε := by positivity
  have h3 : κ / (1 + ε) ≥ κ - ε := by
    rw [ge_iff_le, le_div_iff₀ he]
    nlinarith [mul_pos hε0 hκ0]
  linarith
