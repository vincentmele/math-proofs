/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cp_final`, Prove2Me theorem eaa1e2a7-c30a-502d-b3a2-23fc3065f4bb
  https://prove2.me/theorems/eaa1e2a7-c30a-502d-b3a2-23fc3065f4bb
Submission 31234575-58cf-4a6b-b6cb-e9825c9393b0 by vincentmele,
  submitted 2026-12-23 04:58 UTC, accepted 2026-12-23 04:59 UTC.
Statement by vincentmele, published 2026-12-23 04:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 04:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cp_final`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private theorem p186_final (x α e δ m nn Lp D : ℝ) (k : ℕ) (hx : 1 < x) (he : 0 < e) (hα : 0 ≤ α)
    (hm : 0 < m) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδe : δ ≤ e / 12)
    (hnn : 0 < nn) (hq : (1 - α - e / 2) * Real.log x ≤ Real.log (nn / m))
    (hLp : 0 < Lp) (hLD : Lp ≤ D)
    (hD : Real.log (2 * D) ≤ e / 4 * m * Real.log x) :
    (x ^ ((1 + 2 * δ) * m)) ^ (1 - α - e) ≤
      (2 : ℝ) ^ k / (2 * Lp) * (nn / m) ^ ((1 - δ) * m) := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hD0 : 0 < D := lt_of_lt_of_le hLp hLD
  have hnm : 0 < nn / m := div_pos hnn hm
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hlow : 1 / (2 * D) * (nn / m) ^ ((1 - δ) * m) ≤
      (2 : ℝ) ^ k / (2 * Lp) * (nn / m) ^ ((1 - δ) * m) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnm.le _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    first | linarith [mul_le_mul_of_nonneg_right h2k (by positivity : (0 : ℝ) ≤ 2 * D)] | nlinarith [mul_le_mul_of_nonneg_right h2k (by positivity : (0 : ℝ) ≤ 2 * D)]
  refine le_trans ?_ hlow
  rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hnm]
  have hD2 : 0 < 2 * D := by positivity
  have e1 : 1 / (2 * D) = Real.exp (-Real.log (2 * D)) := by
    rw [Real.exp_neg, Real.exp_log hD2, one_div]
  rw [e1, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hΛ : 0 < m * Real.log x := by positivity
  have hq' : (1 - δ) * m * ((1 - α - e / 2) * Real.log x) ≤
      Real.log (nn / m) * ((1 - δ) * m) := by
    have h01 : 0 ≤ 1 - δ := by linarith
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg h01 hm.le)
    linarith
  have hbr : (1 - δ) * (1 - α - e / 2) - (1 + 2 * δ) * (1 - α - e) ≥ e / 4 := by
    first | linarith [mul_nonneg hδ0.le hα, mul_nonneg hδ0.le he.le] | nlinarith [mul_nonneg hδ0.le hα, mul_nonneg hδ0.le he.le]
  have hbr' : m * Real.log x * (e / 4) ≤
      m * Real.log x * ((1 - δ) * (1 - α - e / 2) - (1 + 2 * δ) * (1 - α - e)) :=
    mul_le_mul_of_nonneg_left hbr hΛ.le
  first | linarith [hq', hbr', hD] | nlinarith [hq', hbr', hD]

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cp_final (x α e δ m nn Lp D : ℝ) (k : ℕ) (hx : 1 < x) (he : 0 < e) (hα : 0 ≤ α)
    (hm : 0 < m) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδe : δ ≤ e / 12)
    (hnn : 0 < nn) (hq : (1 - α - e / 2) * Real.log x ≤ Real.log (nn / m))
    (hLp : 0 < Lp) (hLD : Lp ≤ D)
    (hD : Real.log (2 * D) ≤ e / 4 * m * Real.log x) :
    (x ^ ((1 + 2 * δ) * m)) ^ (1 - α - e) ≤
      (2 : ℝ) ^ k / (2 * Lp) * (nn / m) ^ ((1 - δ) * m) :=
  p186_final x α e δ m nn Lp D k hx he hα hm hδ0 hδ1 hδe hnn hq hLp hLD hD
