/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244f_numf2`, Prove2Me theorem 27562e59-4923-5489-93ea-8a0b1d2e4de7
  https://prove2.me/theorems/27562e59-4923-5489-93ea-8a0b1d2e4de7
Submission 16273d5f-bc7d-4539-ac64-39ee4c07c4fc by vincentmele,
  submitted 2026-12-27 13:14 UTC, accepted 2026-12-27 13:16 UTC.
Statement by vincentmele, published 2026-12-27 12:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:16 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244f_numf2`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244f_numf2 (Y w ε : ℝ) (hY : 1 < Y) (hw : 1 / 2 < w) (hw1 : w < 1) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (κ R n' : ℕ) (D : ℝ) (hD : 0 < D) (hκR : κ ≤ R) (hR : 1 ≤ R)
    (hn : Y ^ (w - ε / 2) * R ≤ n') (h2 : 8 * (κ : ℝ) ≤ ε * R)
    (h3 : Real.log (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) ≤ ε / 8 * R * Real.log Y) :
    Y ^ ((w - ε) * (R : ℝ)) ≤ ((n' : ℝ) / R) ^ (R - κ) / (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) := by
  have hY0 : 0 < Y := by linarith
  have hlam : 0 < Real.log Y := Real.log_pos hY
  set t : ℝ := w - ε / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have ht1 : t ≤ 1 := by rw [ht]; linarith
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hYt1 : 1 ≤ Y ^ t := Real.one_le_rpow hY.le ht0.le
  have h1 : Y ^ t ≤ n' / R := by rw [le_div_iff₀ hR0]; exact hn
  have hpow : (Y ^ t) ^ (R - κ) ≤ ((n' : ℝ) / R) ^ (R - κ) := pow_le_pow_left₀ (by linarith) h1 _
  set A : ℝ := 10 * D * ((κ : ℝ) + 1) * Real.sqrt R with hA
  have hA0 : 0 < A := by
    have : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
    positivity
  have hAexp : A ≤ Real.exp (ε / 8 * R * Real.log Y) := by
    calc A = Real.exp (Real.log A) := (Real.exp_log hA0).symm
      _ ≤ _ := Real.exp_le_exp.2 h3
  have hRκ : ((R - κ : ℕ) : ℝ) = (R : ℝ) - κ := by rw [Nat.cast_sub hκR]
  have hYpow : (Y ^ t) ^ (R - κ) = Real.exp (Real.log Y * (t * (R - κ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, Real.rpow_def_of_pos hY0, hRκ]
  have hexpo : Real.log Y * ((w - ε) * (R : ℝ)) + ε / 8 * R * Real.log Y ≤
      Real.log Y * (t * ((R : ℝ) - κ)) := by
    have hk8 : (κ : ℝ) ≤ ε * R / 8 := by linarith
    have hc : (t * ((R : ℝ) - κ)) ≥ (t - ε / 8) * R := by
      have : t * κ ≤ ε * R / 8 := by
        calc t * κ ≤ 1 * κ := by gcongr
          _ ≤ ε * R / 8 := by linarith
      linarith
    have hc2 : (w - ε) * (R : ℝ) + ε / 8 * R ≤ t * ((R : ℝ) - κ) := by
      have : (w - ε) * (R : ℝ) + ε / 8 * R = (t - 3 * ε / 8) * R := by rw [ht]; ring
      rw [this]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left hc2 hlam.le
    linarith
  have key : A * Y ^ ((w - ε) * (R : ℝ)) ≤ (Y ^ t) ^ (R - κ) := by
    rw [hYpow, Real.rpow_def_of_pos hY0]
    calc A * Real.exp (Real.log Y * ((w - ε) * (R : ℝ)))
        ≤ Real.exp (ε / 8 * R * Real.log Y) * Real.exp (Real.log Y * ((w - ε) * (R : ℝ))) := by
          gcongr
      _ = Real.exp (Real.log Y * ((w - ε) * (R : ℝ)) + ε / 8 * R * Real.log Y) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hexpo
  rw [le_div_iff₀ hA0]
  calc Y ^ ((w - ε) * (R : ℝ)) * A = A * Y ^ ((w - ε) * (R : ℝ)) := by ring
    _ ≤ (Y ^ t) ^ (R - κ) := key
    _ ≤ _ := hpow
