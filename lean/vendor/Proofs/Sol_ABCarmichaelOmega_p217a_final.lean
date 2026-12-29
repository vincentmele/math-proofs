/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217a_final`, Prove2Me theorem 6d90c66e-df49-50d9-8887-0caf1732cedb
  https://prove2.me/theorems/6d90c66e-df49-50d9-8887-0caf1732cedb
Submission 7ae91d78-e609-4601-942a-5495011f2f36 by vincentmele,
  submitted 2026-12-25 04:40 UTC, accepted 2026-12-25 04:42 UTC.
Statement by vincentmele, published 2026-12-25 04:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:42 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217a_final`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

set_option maxHeartbeats 1000000 in
private theorem p217a_final_main (x α η ε CL L nn : ℝ) (R k : ℕ) (hx : 1 < x) (hη : 0 < η) (hCL : 0 ≤ CL)
    (hy : 1 < x ^ α)
    (hR1 : x ^ α * Real.log x ≤ R) (hR2 : (R : ℝ) ≤ x ^ (1 - η))
    (hk : (k : ℝ) ≤ Real.log x)
    (hnn1 : 4 * x ^ (1 - η) ≤ nn) (hnn2 : nn ≤ x)
    (hL : 1 ≤ L) (hlogL : Real.log L ≤ (CL + 1) * x ^ α)
    (hB1 : 1 / x ^ α + Real.log (x / nn) / (η * Real.log x) +
      (CL + 2) / (η * (Real.log x) ^ 2) ≤ ε)
    (hB2 : Real.log (10 * ((k : ℝ) + 1)) + Real.log x / 2 ≤ x ^ α) :
    Real.exp ((1 - ε) * R * Real.log (x / R)) ≤
      (nn / R) ^ (R - k) / (10 * L * ((k : ℝ) + 1) * Real.sqrt R) := by
  have hx0 : 0 < x := by linarith
  have hlam : 0 < Real.log x := Real.log_pos hx
  have hy0 : 0 < x ^ α := by linarith
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le (mul_pos hy0 hlam) hR1
  have hR1' : (1 : ℝ) ≤ R := by
    have : 0 < R := Nat.cast_pos.mp hRpos
    exact_mod_cast Nat.succ_le_of_lt this
  have hxp0 : 0 < x ^ (1 - η) := Real.rpow_pos_of_pos hx0 _
  have hxpow : x ^ (1 - η) ≤ x := by
    calc x ^ (1 - η) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      _ = x := Real.rpow_one x
  have hnn0 : 0 < nn := by linarith
  have hRx : (R : ℝ) ≤ x := hR2.trans hxpow
  have hlogR : Real.log R ≤ (1 - η) * Real.log x := by
    calc Real.log R ≤ Real.log (x ^ (1 - η)) := Real.log_le_log hRpos hR2
      _ = (1 - η) * Real.log x := Real.log_rpow hx0 _
  have hlogRx : Real.log R ≤ Real.log x := Real.log_le_log hRpos hRx
  have hlogR0 : 0 ≤ Real.log R := Real.log_nonneg hR1'
  -- Q = log (x/R)
  have hQe : Real.log (x / R) = Real.log x - Real.log R := Real.log_div hx0.ne' hRpos.ne'
  have hQ : η * Real.log x ≤ Real.log (x / R) := by rw [hQe]; nlinarith
  -- l = log (x/nn)
  have hle : Real.log (x / nn) = Real.log x - Real.log nn := Real.log_div hx0.ne' hnn0.ne'
  have hl0 : 0 ≤ Real.log (x / nn) := Real.log_nonneg ((one_le_div hnn0).mpr hnn2)
  have hnnlog : (1 - η) * Real.log x ≤ Real.log nn := by
    have h1 : x ^ (1 - η) ≤ nn := by linarith
    calc (1 - η) * Real.log x = Real.log (x ^ (1 - η)) := (Real.log_rpow hx0 _).symm
      _ ≤ Real.log nn := Real.log_le_log hxp0 h1
  have hl1 : Real.log (x / nn) ≤ η * Real.log x := by rw [hle]; linarith
  have hnR : Real.log (nn / R) = Real.log (x / R) - Real.log (x / nn) := by
    rw [hQe, hle, Real.log_div hnn0.ne' hRpos.ne']; ring
  -- k and R - k
  have hkR : (k : ℝ) ≤ R / x ^ α := by
    have : Real.log x ≤ R / x ^ α := by rw [le_div_iff₀ hy0]; linarith
    linarith
  have hkR' : (k : ℝ) ≤ R := hkR.trans (div_le_self hRpos.le hy.le)
  have hk_nat : k ≤ R := by exact_mod_cast hkR'
  have hcast : ((R - k : ℕ) : ℝ) = R - k := Nat.cast_sub hk_nat
  -- the three small quantities
  set Q := Real.log (x / R) with hQdef
  set l := Real.log (x / nn) with hldef
  set lam := Real.log x with hlamdef
  set y := x ^ α with hydef
  set s := 1 / y with hsdef
  set t := l / (η * lam) with htdef
  set c := (CL + 2) / (η * lam ^ 2) with hcdef
  have hη' : η ≠ 0 := hη.ne'
  have hlam' : lam ≠ 0 := hlam.ne'
  have hηl : 0 < η * lam := mul_pos hη hlam
  have hs0 : 0 ≤ s := by rw [hsdef]; exact (one_div_pos.mpr hy0).le
  have hs1 : s ≤ 1 := by rw [hsdef, div_le_one hy0]; exact hy.le
  have ht0 : 0 ≤ t := by rw [htdef]; exact div_nonneg hl0 hηl.le
  have ht1 : t ≤ 1 := by rw [htdef, div_le_one hηl]; exact hl1
  have hc0 : 0 ≤ c := by
    rw [hcdef]; exact div_nonneg (by linarith) (mul_nonneg hη.le (sq_nonneg _))
  have hQ0 : 0 ≤ Q := le_trans hηl.le hQ
  have hRQ : 0 ≤ (R : ℝ) * Q := mul_nonneg hRpos.le hQ0
  have hlt : l = t * (η * lam) := by rw [htdef]; field_simp
  have hRk : (R : ℝ) * (1 - s) ≤ R - k := by
    have : (k : ℝ) ≤ R * s := by rw [hsdef]; calc (k : ℝ) ≤ R / y := hkR
      _ = R * (1 / y) := by ring
    linarith
  have hnR2 : Q * (1 - t) ≤ Real.log (nn / R) := by
    rw [hnR]
    have : t * (η * lam) ≤ t * Q := mul_le_mul_of_nonneg_left hQ ht0
    nlinarith
  have hmain : (R : ℝ) * Q * (1 - s - t) ≤ (R - k) * Real.log (nn / R) := by
    have h1 : (R : ℝ) * (1 - s) * (Q * (1 - t)) ≤ (R - k) * Real.log (nn / R) :=
      mul_le_mul hRk hnR2 (mul_nonneg hQ0 (sub_nonneg.2 ht1)) (by linarith)
    have h2 : 0 ≤ (R : ℝ) * Q * (s * t) := mul_nonneg hRQ (mul_nonneg hs0 ht0)
    nlinarith
  -- the denominator
  have hLpos : 0 < L := by linarith
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkp : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hsqrt : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRpos
  have hden0 : 0 < 10 * L * ((k : ℝ) + 1) * Real.sqrt R :=
    mul_pos (mul_pos (mul_pos (by norm_num) hLpos) hkp) hsqrt
  have hdenlog : Real.log (10 * L * ((k : ℝ) + 1) * Real.sqrt R) =
      Real.log (10 * ((k : ℝ) + 1)) + Real.log L + Real.log R / 2 := by
    rw [show 10 * L * ((k : ℝ) + 1) * Real.sqrt R = (10 * ((k : ℝ) + 1)) * L * Real.sqrt R by ring,
      Real.log_mul (by positivity) hsqrt.ne', Real.log_mul (by positivity) hLpos.ne',
      Real.log_sqrt hRpos.le]
    try ring
  have hdenle : Real.log (10 * L * ((k : ℝ) + 1) * Real.sqrt R) ≤ (CL + 2) * y := by
    rw [hdenlog]; nlinarith
  have hdenc : (CL + 2) * y ≤ c * ((R : ℝ) * Q) := by
    have h1 : (y * lam) * (η * lam) ≤ (R : ℝ) * Q := mul_le_mul hR1 hQ hηl.le hRpos.le
    have hlam2 : 0 < η * lam ^ 2 := by positivity
    rw [hcdef, div_mul_eq_mul_div, le_div_iff₀ hlam2]
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ CL + 2 by linarith)]
  -- assemble
  have hB1' : s + t + c ≤ ε := hB1
  have hexp : (1 - ε) * R * Q ≤ ((R - k : ℕ) : ℝ) * Real.log (nn / R) -
      Real.log (10 * L * ((k : ℝ) + 1) * Real.sqrt R) := by
    rw [hcast]
    nlinarith [mul_nonneg hRQ (sub_nonneg.2 hB1')]
  have hnR0 : 0 < nn / R := by positivity
  have hrhs : (nn / R) ^ (R - k) / (10 * L * ((k : ℝ) + 1) * Real.sqrt R) =
      Real.exp (((R - k : ℕ) : ℝ) * Real.log (nn / R) -
        Real.log (10 * L * ((k : ℝ) + 1) * Real.sqrt R)) := by
    have hpow : (nn / R) ^ (R - k) = Real.exp (((R - k : ℕ) : ℝ) * Real.log (nn / R)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hnR0 _)]
    rw [Real.exp_sub, Real.exp_log hden0, hpow]
  rw [hrhs]
  exact Real.exp_le_exp.mpr hexp

end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217a_final (x α η ε CL L nn : ℝ) (R k : ℕ) (hx : 1 < x) (hη : 0 < η) (hCL : 0 ≤ CL)
    (hy : 1 < x ^ α)
    (hR1 : x ^ α * Real.log x ≤ R) (hR2 : (R : ℝ) ≤ x ^ (1 - η))
    (hk : (k : ℝ) ≤ Real.log x)
    (hnn1 : 4 * x ^ (1 - η) ≤ nn) (hnn2 : nn ≤ x)
    (hL : 1 ≤ L) (hlogL : Real.log L ≤ (CL + 1) * x ^ α)
    (hB1 : 1 / x ^ α + Real.log (x / nn) / (η * Real.log x) +
      (CL + 2) / (η * (Real.log x) ^ 2) ≤ ε)
    (hB2 : Real.log (10 * ((k : ℝ) + 1)) + Real.log x / 2 ≤ x ^ α) :
    Real.exp ((1 - ε) * R * Real.log (x / R)) ≤
      (nn / R) ^ (R - k) / (10 * L * ((k : ℝ) + 1) * Real.sqrt R) :=
  p217a_final_main x α η ε CL L nn R k hx hη hCL hy hR1 hR2 hk hnn1 hnn2 hL hlogL hB1 hB2
