/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212e_numl`, Prove2Me theorem 828fbf1e-c447-5d1e-9639-e70dc341aa3a
  https://prove2.me/theorems/828fbf1e-c447-5d1e-9639-e70dc341aa3a
Submission 95b552a1-8cdc-4f07-92ff-e25cebdc7a47 by vincentmele,
  submitted 2026-12-25 00:59 UTC, accepted 2026-12-25 01:00 UTC.
Statement by vincentmele, published 2026-12-25 00:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 01:00 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212e_numl`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

private theorem p212e_numl_logm (m : ℕ) (hm : 1 ≤ m) :
    Real.log (Real.sqrt m) ≤ (m : ℝ) / 8 + 0.2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Real.log_sqrt hm'.le]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / 4 by positivity)
  rw [Real.log_div hm'.ne' (by norm_num)] at h1
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_lt_d9
  linarith

private theorem p212e_numl_Lambda (N k n' m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn' : n' + 4 * k = N) (h4 : 4 * m ≤ n') (h36 : 36 * k ≤ N) :
    (m : ℝ) / 4 ≤ ((m : ℝ) / n') * (1 - (m : ℝ) / n') *
        ((n' : ℝ) - (1 / 3 : ℝ) * N - ((N - n' : ℕ) : ℝ)) := by
  have hNn : N - n' = 4 * k := by omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4' : 4 * (m : ℝ) ≤ n' := by exact_mod_cast h4
  have hn : (0 : ℝ) < n' := by linarith
  have hn'r : (n' : ℝ) + 4 * k = N := by exact_mod_cast hn'
  have h36r : 36 * (k : ℝ) ≤ N := by exact_mod_cast h36
  rw [hNn]
  push_cast
  have hr : (m : ℝ) / n' ≤ 1 / 4 := by
    rw [div_le_iff₀ hn]; linarith
  have hr0 : 0 ≤ (m : ℝ) / n' := by positivity
  have hmn : (m : ℝ) / n' * n' = m := by field_simp
  have hbig : (n' : ℝ) / 2 ≤ (n' : ℝ) - 1 / 3 * N - 4 * k := by linarith
  have hfac : 3 / 4 * ((m : ℝ) / n') ≤ (m : ℝ) / n' * (1 - (m : ℝ) / n') := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.2 hr)]
  have hpos : 0 ≤ (m : ℝ) / n' * (1 - (m : ℝ) / n') :=
    mul_nonneg hr0 (by linarith)
  calc (m : ℝ) / 4 ≤ 3 / 4 * ((m : ℝ) / n') * ((n' : ℝ) / 2) := by nlinarith
    _ ≤ (m : ℝ) / n' * (1 - (m : ℝ) / n') * ((n' : ℝ) / 2) := by
        apply mul_le_mul_of_nonneg_right hfac (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hbig hpos]

private theorem p212e_numl_main (N k n' m : ℕ) (D : ℝ) (hD : 0 < D) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn' : n' + 4 * k = N) (h4 : 4 * m ≤ n') (h36 : 36 * k ≤ N)
    (hlog : Real.log (40 * ((k : ℝ) + 1)) + Real.log D + 1 ≤ (m : ℝ) / 8) :
    40 * ((k : ℝ) + 1) * D * Real.sqrt m *
      Real.exp (-(((m : ℝ) / n') * (1 - (m : ℝ) / n') *
        ((n' : ℝ) - (1 / 3 : ℝ) * N - ((N - n' : ℕ) : ℝ)))) ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm'
  have hk' : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hΛ := p212e_numl_Lambda N k n' m hk hm hn' h4 h36
  have hX : 0 < 40 * ((k : ℝ) + 1) * D * Real.sqrt m :=
    mul_pos (mul_pos (mul_pos (by norm_num) hk') hD) hS
  have hlogX : Real.log (40 * ((k : ℝ) + 1) * D * Real.sqrt m) ≤ (m : ℝ) / 4 := by
    rw [Real.log_mul (by positivity) hS.ne', Real.log_mul (by positivity) hD.ne']
    have := p212e_numl_logm m hm
    linarith
  have hXe : 40 * ((k : ℝ) + 1) * D * Real.sqrt m ≤
      Real.exp (((m : ℝ) / n') * (1 - (m : ℝ) / n') *
        ((n' : ℝ) - (1 / 3 : ℝ) * N - ((N - n' : ℕ) : ℝ))) := by
    calc _ = Real.exp (Real.log (40 * ((k : ℝ) + 1) * D * Real.sqrt m)) :=
          (Real.exp_log hX).symm
      _ ≤ _ := Real.exp_le_exp.mpr (hlogX.trans hΛ)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact hXe

end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212e_numl (N k n' m : ℕ) (D : ℝ) (hD : 0 < D) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn' : n' + 4 * k = N) (h4 : 4 * m ≤ n') (h36 : 36 * k ≤ N)
    (hlog : Real.log (40 * ((k : ℝ) + 1)) + Real.log D + 1 ≤ (m : ℝ) / 8) :
    40 * ((k : ℝ) + 1) * D * Real.sqrt m *
      Real.exp (-(((m : ℝ) / n') * (1 - (m : ℝ) / n') *
        ((n' : ℝ) - (1 / 3 : ℝ) * N - ((N - n' : ℕ) : ℝ)))) ≤ 1 :=
  p212e_numl_main N k n' m D hD hk hm hn' h4 h36 hlog
