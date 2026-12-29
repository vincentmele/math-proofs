/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245j_bracket`, Prove2Me theorem 18f33366-6564-5a61-9e5c-8cf3530a7753
  https://prove2.me/theorems/18f33366-6564-5a61-9e5c-8cf3530a7753
Submission 91da3dfa-ddf8-46d9-942f-96867789dc8c by vincentmele,
  submitted 2026-12-27 03:15 UTC, accepted 2026-12-27 03:16 UTC.
Statement by vincentmele, published 2026-12-27 03:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:16 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245j_bracket`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245j_bracket :
    ∃ u₁ : ℝ, ∀ u : ℝ, u₁ ≤ u →
      1 ≤ Real.log u - Real.log (Real.log (3 * u)) - Real.log 4 - 2 := by
  refine ⟨1000000, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have h3u : 0 < 3 * u := by linarith
  set s := Real.sqrt u with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = u := Real.sq_sqrt hu0.le
  have hs1000 : 1000 ≤ s := by
    by_contra h
    have h' := not_le.1 h
    have : s ^ 2 < 1000 ^ 2 := pow_lt_pow_left₀ h' hs0 (by norm_num)
    linarith
  have hlog : Real.log (3 * u) ≤ 4 * s := by
    have h1 := Real.log_le_rpow_div h3u.le (show (0:ℝ) < 1 / 2 by norm_num)
    have h2 : (3 * u) ^ (1 / 2 : ℝ) = Real.sqrt (3 * u) := (Real.sqrt_eq_rpow _).symm
    rw [h2] at h1
    have h3 : Real.sqrt (3 * u) ≤ 2 * s := by
      rw [show (2 : ℝ) * s = Real.sqrt (4 * u) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have : Real.sqrt (3 * u) / (1 / 2) = 2 * Real.sqrt (3 * u) := by ring
    linarith
  have hm : 0 < Real.log (3 * u) := Real.log_pos (by linarith)
  have he3 : Real.exp 3 ≤ 21 := by
    have h1 := Real.exp_one_lt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ h0 h1.le 3
      _ ≤ 21 := by norm_num
  have hu84 : 84 * Real.log (3 * u) ≤ u := by
    nlinarith
  have hq : Real.exp 3 ≤ u / (4 * Real.log (3 * u)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hq0 : 0 < u / (4 * Real.log (3 * u)) := by positivity
  have h3 : 3 ≤ Real.log (u / (4 * Real.log (3 * u))) := by
    have := Real.log_le_log (Real.exp_pos 3) hq
    rwa [Real.log_exp] at this
  rw [Real.log_div hu0.ne' (by positivity), Real.log_mul (by norm_num) hm.ne'] at h3
  linarith
