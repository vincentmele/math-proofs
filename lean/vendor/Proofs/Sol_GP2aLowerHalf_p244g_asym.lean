/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244g_asym`, Prove2Me theorem 84343cb7-38bc-5ddf-a168-9de906ecf2c1
  https://prove2.me/theorems/84343cb7-38bc-5ddf-a168-9de906ecf2c1
Submission dc7d9e6e-9884-4bf2-902c-fb1a7ec5e40e by vincentmele,
  submitted 2026-12-27 13:17 UTC, accepted 2026-12-27 13:18 UTC.
Statement by vincentmele, published 2026-12-27 13:01 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:18 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244g_asym`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

open GP2aLowerHalf Filter

private lemma asym_pow (K p q : ℝ) (hpq : p < q) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * t ^ p ≤ t ^ q := by
  set d := q - p with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  refine ⟨max 1 (|K| ^ d⁻¹), le_max_left _ _, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 < t := by linarith
  have hK : |K| ≤ t ^ d := by
    have h1 : |K| ^ d⁻¹ ≤ t := le_trans (le_max_right _ _) ht
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg K) _) h1 hd0.le
    rwa [Real.rpow_inv_rpow (abs_nonneg K) hd0.ne'] at h2
  have hsplit : t ^ q = t ^ d * t ^ p := by
    rw [← Real.rpow_add ht0, hd]
    ring_nf
  have htp : 0 ≤ t ^ p := Real.rpow_nonneg ht0.le p
  rw [hsplit]
  calc K * t ^ p ≤ |K| * t ^ p := mul_le_mul_of_nonneg_right (le_abs_self K) htp
    _ ≤ t ^ d * t ^ p := mul_le_mul_of_nonneg_right hK htp

private lemma asym_log (K q : ℝ) (hq : 0 < q) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * Real.log t ≤ t ^ q := by
  obtain ⟨T, hT1, hT⟩ := asym_pow (|K| * (2 / q)) (q / 2) q (by linarith)
  refine ⟨T, hT1, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have h1 : Real.log t ≤ t ^ (q / 2) / (q / 2) := Real.log_le_rpow_div ht0 (by linarith)
  have h2 : t ^ (q / 2) / (q / 2) = 2 / q * t ^ (q / 2) := by field_simp
  calc K * Real.log t ≤ |K| * Real.log t := mul_le_mul_of_nonneg_right (le_abs_self K) hlog0
    _ ≤ |K| * (2 / q * t ^ (q / 2)) := mul_le_mul_of_nonneg_left (h2 ▸ h1) (abs_nonneg K)
    _ = |K| * (2 / q) * t ^ (q / 2) := by ring
    _ ≤ t ^ q := hT t ht

private lemma asym_exp (K p c : ℝ) (hc : 0 < c) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * t ^ p ≤ Real.exp (c * t) := by
  have ho := isLittleO_rpow_exp_pos_mul_atTop p hc
  have hb := ho.bound (show (0 : ℝ) < 1 / (|K| + 1) by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hb
  refine ⟨max T 1, le_max_right _ _, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have h := hT t (le_trans (le_max_left _ _) ht)
  have htp : 0 ≤ t ^ p := Real.rpow_nonneg (by linarith) p
  rw [Real.norm_of_nonneg htp, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  have hK1 : 0 < |K| + 1 := by positivity
  have h2 : (|K| + 1) * t ^ p ≤ Real.exp (c * t) := by
    have := mul_le_mul_of_nonneg_left h hK1.le
    rwa [← mul_assoc, mul_one_div_cancel hK1.ne', one_mul] at this
  calc K * t ^ p ≤ |K| * t ^ p := mul_le_mul_of_nonneg_right (le_abs_self K) htp
    _ ≤ (|K| + 1) * t ^ p := mul_le_mul_of_nonneg_right (by linarith) htp
    _ ≤ Real.exp (c * t) := h2

/-- Three comparisons for large `t`: a smaller power, a multiple of `log t`, and any power against `e^{ct}`. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244g_asym :
    (∀ K p q : ℝ, p < q → ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * t ^ p ≤ t ^ q) ∧
    (∀ K q : ℝ, 0 < q → ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * Real.log t ≤ t ^ q) ∧
    (∀ K p c : ℝ, 0 < c → ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * t ^ p ≤ Real.exp (c * t)) :=
  ⟨asym_pow, asym_log, asym_exp⟩
