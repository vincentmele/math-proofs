/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.conj2a_lower_half`, Prove2Me theorem 4fe4b458-d25f-570d-b9f6-4b55fe9fcc76
  https://prove2.me/theorems/4fe4b458-d25f-570d-b9f6-4b55fe9fcc76
Submission 4e94b53c-6786-4de7-945e-9f690a79f9d7 by vincentmele,
  submitted 2026-12-27 02:28 UTC, accepted 2026-12-27 02:30 UTC.
Statement by vincentmele, published 2026-12-26 21:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_conj2a_lower_half`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_GP2aLowerHalf_carmichael_lower_half

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_conj2a_lower_half (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU)
    (ν : ℝ) (hν₀ : 1 / 2 < ν) (hν₁ : ν < 1) (k : ℝ → ℕ)
    (hk : Filter.Tendsto (fun x => nu (k x) x) Filter.atTop (nhds ν)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in Filter.atTop, x ^ (ν - ε) ≤ carmichaelCount (k x) x := by
  set δ : ℝ := min (min (ν - 1 / 2) (1 - ν) / 2) (ε / 2) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos (lt_min (by linarith) (by linarith))) (half_pos hε)
  have hδ1 : δ ≤ min (ν - 1 / 2) (1 - ν) / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / 2 := min_le_right _ _
  have hm1 : min (ν - 1 / 2) (1 - ν) ≤ ν - 1 / 2 := min_le_left _ _
  have hm2 : min (ν - 1 / 2) (1 - ν) ≤ 1 - ν := min_le_right _ _
  have hmpos : 0 < min (ν - 1 / 2) (1 - ν) := lt_min (by linarith) (by linarith)
  obtain ⟨x₁, hx₁⟩ := carmichael_lower_half hGRH hU (Set.Icc (ν - δ) (ν + δ)) isCompact_Icc
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (ε / 2) (half_pos hε)
  have hev : ∀ᶠ x in Filter.atTop, nu (k x) x ∈ Set.Icc (ν - δ) (ν + δ) :=
    hk (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev, Filter.eventually_ge_atTop x₁, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1 hx2
  have h := hx₁ x hx1 (k x) hx
  refine le_trans ?_ h
  apply Real.rpow_le_rpow_of_exponent_le hx2
  linarith [hx.1]
