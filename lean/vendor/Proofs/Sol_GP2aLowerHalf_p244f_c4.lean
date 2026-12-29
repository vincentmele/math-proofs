/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244f_c4`, Prove2Me theorem 120dfc86-32b2-5e6d-8fda-76a62bf34664
  https://prove2.me/theorems/120dfc86-32b2-5e6d-8fda-76a62bf34664
Submission 4c453c58-c775-4e9b-824a-8ea71f082e41 by vincentmele,
  submitted 2026-12-27 13:10 UTC, accepted 2026-12-27 13:11 UTC.
Statement by vincentmele, published 2026-12-27 12:58 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244f_c4`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244f_c4 (κ m R : ℕ) (η D : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hD : 0 < D) (hm : 1 ≤ m)
    (hmR : m + κ / 2 = R) (hκR : 2 * κ ≤ R)
    (hC4 : Real.log (40 * Real.exp 2 * ((κ : ℝ) + 1)) + Real.log D + 1 / 2 * Real.log R ≤
      (3 / 4 * R - (κ : ℝ) / 2 - 1) * (Real.log (1 / η) - Real.log 3)) :
    40 * Real.exp 2 * ((κ : ℝ) + 1) * Real.sqrt m * D * (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) ≤ 1 := by
  set a : ℝ := 40 * Real.exp 2 * ((κ : ℝ) + 1) with ha
  have ha0 : 0 < a := by positivity
  have hmR' : m ≤ R := by omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmRr : (m : ℝ) ≤ R := by exact_mod_cast hmR'
  have hR0 : (0 : ℝ) < R := by linarith
  set t : ℝ := Real.log (1 / η) - Real.log 3 with ht
  have h3η : 0 < 3 * η := by positivity
  have hlog3η : Real.log (3 * η) = -t := by
    rw [ht, one_div, Real.log_inv, Real.log_mul (by norm_num) hη0.ne']; ring
  have htpos : 0 < t := by
    have : Real.log (3 * η) < 0 := Real.log_neg h3η (by linarith)
    linarith
  -- the exponent
  set e : ℤ := (m : ℤ) - ⌈(κ : ℝ) / 2⌉ with he
  have hceil : (⌈(κ : ℝ) / 2⌉ : ℝ) < (κ : ℝ) / 2 + 1 := Int.ceil_lt_add_one _
  have hk2 : (κ : ℝ) / 2 - 1 < ((κ / 2 : ℕ) : ℝ) := by
    have : (κ : ℝ) = 2 * ((κ / 2 : ℕ) : ℝ) + ((κ % 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : κ = 2 * (κ / 2) + κ % 2)
    have h2 : ((κ % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast Nat.mod_lt κ (by norm_num)
    linarith
  have hmreal : (m : ℝ) + ((κ / 2 : ℕ) : ℝ) = R := by exact_mod_cast hmR
  have hκR' : 2 * (κ : ℝ) ≤ R := by exact_mod_cast hκR
  have hk2le : ((κ / 2 : ℕ) : ℝ) ≤ (κ : ℝ) / 2 := by
    have : ((κ / 2 : ℕ) : ℝ) * 2 ≤ κ := by exact_mod_cast (by omega : κ / 2 * 2 ≤ κ)
    linarith
  have heR : (e : ℝ) = (m : ℝ) - (⌈(κ : ℝ) / 2⌉ : ℝ) := by simp [he]
  have hew : 3 / 4 * (R : ℝ) - (κ : ℝ) / 2 - 1 ≤ (e : ℝ) := by
    rw [heR]; linarith
  -- (3η)^e = exp(-e t)
  have hpow : (3 * η) ^ e = Real.exp (Real.log (3 * η) * (e : ℝ)) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos h3η]
  have hpow' : (3 * η) ^ e ≤ Real.exp (-(3 / 4 * (R : ℝ) - (κ : ℝ) / 2 - 1) * t) := by
    rw [hpow, hlog3η]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  -- the other factors
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hexp : Real.exp (Real.log a + Real.log D + 1 / 2 * Real.log R) = a * D * Real.sqrt R := by
    have : 1 / 2 * Real.log R = Real.log (Real.sqrt R) := by
      rw [Real.log_sqrt hR0.le]; ring
    rw [this, Real.exp_add, Real.exp_add, Real.exp_log ha0, Real.exp_log hD, Real.exp_log hsR]
  have h1 : a * Real.sqrt m * D ≤ Real.exp (Real.log a + Real.log D + 1 / 2 * Real.log R) := by
    rw [hexp]
    have : Real.sqrt m ≤ Real.sqrt R := Real.sqrt_le_sqrt hmRr
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg ha0.le hD.le)]
  have h2 : Real.exp (Real.log a + Real.log D + 1 / 2 * Real.log R) ≤
      Real.exp ((3 / 4 * (R : ℝ) - (κ : ℝ) / 2 - 1) * t) := by
    refine Real.exp_le_exp.2 ?_
    have : Real.log (40 * Real.exp 2 * ((κ : ℝ) + 1)) = Real.log a := by rw [ha]
    linarith
  have hpos : 0 ≤ (3 * η) ^ e := zpow_nonneg h3η.le _
  calc a * Real.sqrt m * D * (3 * η) ^ e
      ≤ Real.exp ((3 / 4 * (R : ℝ) - (κ : ℝ) / 2 - 1) * t) *
          Real.exp (-(3 / 4 * (R : ℝ) - (κ : ℝ) / 2 - 1) * t) :=
        mul_le_mul (h1.trans h2) hpow' hpos (Real.exp_pos _).le
    _ = 1 := by
        rw [← Real.exp_add]
        have h0 : (3 / 4 * (R : ℝ) - (κ : ℝ) / 2 - 1) * t + -(3 / 4 * (R : ℝ) - (κ : ℝ) / 2 - 1) * t = 0 := by ring
        rw [h0, Real.exp_zero]
