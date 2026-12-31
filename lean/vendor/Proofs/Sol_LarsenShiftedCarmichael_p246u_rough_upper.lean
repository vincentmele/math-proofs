/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_rough_upper`, Prove2Me theorem 66d78b2f-0f30-55ef-accf-18818d8c3d79
  https://prove2.me/theorems/66d78b2f-0f30-55ef-accf-18818d8c3d79
Submission af1b321a-45c5-457a-96ae-94391ba0d950 by vincentmele,
  submitted 2026-12-30 02:15 UTC, accepted 2026-12-30 02:17 UTC.
Statement by vincentmele, published 2026-12-30 02:10 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_rough_upper`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_HughesCSP_Paper_pollack_brun_upper_corrected

/-!
# Integers up to `x` free of prime factors up to `x^ι`

Pollack's upper-bound sieve with the single class `0` at every prime `p ≤ z`, `z = ⌊x^{ι'}⌋`, `ι' = min(ι, 1/4)`,
gives `≤ C x / log z + C z² (1 + log z)³ ≪ x / log x`.
-/

namespace P246uRough

private lemma log_pow_bound {x : ℝ} (hx : 3 ≤ x) :
    (1 + Real.log x) ^ 3 * Real.log x ≤ 2 ^ 20 * x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hL : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
    have := Real.log_le_rpow_div hx0.le (show (0:ℝ) < 1 / 8 by norm_num)
    have e : x ^ (1 / 8 : ℝ) / (1 / 8) = 8 * x ^ (1 / 8 : ℝ) := by ring
    linarith
  have h4 : Real.log x ^ 4 ≤ 8 ^ 4 * x ^ (1 / 2 : ℝ) := by
    calc Real.log x ^ 4 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) hL 4
      _ = 8 ^ 4 * x ^ (1 / 2 : ℝ) := by
          have e : (x ^ (1 / 8 : ℝ)) ^ 4 = x ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
          rw [mul_pow, e]
  calc (1 + Real.log x) ^ 3 * Real.log x ≤ (2 * Real.log x) ^ 3 * Real.log x := by gcongr; linarith
    _ = 8 * Real.log x ^ 4 := by ring
    _ ≤ 8 * (8 ^ 4 * x ^ (1 / 2 : ℝ)) := by gcongr
    _ ≤ 2 ^ 20 * x ^ (1 / 2 : ℝ) := by
        have : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
        nlinarith

end P246uRough

open P246uRough in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_rough_upper (ι : ℝ) (hι : 0 < ι) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter fun n => x ^ ι < (n.minFac : ℝ)).card : ℝ) ≤ C * x / Real.log x := by
  obtain ⟨C₁, Z0, hC₁, hZ0, hP⟩ := HughesCSP.Paper.pollack_brun_upper_corrected 0
  set ι' := min ι (1 / 4) with hι'
  have hι'pos : 0 < ι' := lt_min hι (by norm_num)
  have hι'le : ι' ≤ ι := min_le_left _ _
  have hι'4 : ι' ≤ 1 / 4 := min_le_right _ _
  refine ⟨2 * C₁ / ι' + C₁ * 2 ^ 20 * 4, by positivity,
    max 3 ((2 * (Z0 + 1)) ^ (1 / ι')), fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set w := x ^ ι' with hw
  have hwpos : 0 < w := Real.rpow_pos_of_pos hx0 _
  have hwbig : 2 * (Z0 + 1) ≤ w := by
    have := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hx) hι'pos.le
    rwa [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hι'pos.ne', Real.rpow_one] at this
  set z : ℕ := ⌊w⌋₊ with hz
  have hz_le : (z : ℝ) ≤ w := Nat.floor_le hwpos.le
  have hz_gt : w < z + 1 := Nat.lt_floor_add_one _
  have hz_ge : w / 2 ≤ z := by linarith
  have hzZ : Z0 ≤ (z : ℝ) := by linarith
  have hz2 : (2 : ℝ) ≤ z := by linarith
  have hlogw : Real.log w = ι' * Real.log x := Real.log_rpow hx0 _
  have hL1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hlogz : ι' / 2 * Real.log x ≤ Real.log z := by
    have h1 : Real.log (w / 2) ≤ Real.log z := Real.log_le_log (by positivity) hz_ge
    rw [Real.log_div hwpos.ne' (by norm_num), hlogw] at h1
    have h2 : Real.log 2 ≤ ι' / 2 * Real.log x := by
      have hw4 : 4 ≤ w := by linarith
      have : Real.log 4 ≤ Real.log w := Real.log_le_log (by norm_num) hw4
      rw [hlogw] at this
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    linarith
  have hlzpos : 0 < ι' / 2 * Real.log x := by positivity
  -- the sieve hypotheses for the single class `0`
  have hrange : ∀ p ∈ Nat.primesLE z, 0 ∈ ({0} : Finset ℕ) ∧ ({0} : Finset ℕ) ⊆ Finset.range p ∧
      (fun _ => 0 : ℕ → ℕ) p < p ∧ (fun _ => 0 : ℕ → ℕ) p ≤ 0 ∧
      (fun _ => 0 : ℕ → ℕ) p + 1 ≤ ({0} : Finset ℕ).card ∧ ({0} : Finset ℕ).card ≤ 0 + 1 := by
    intro p hp
    have := (Nat.mem_primesLE.1 hp).2.pos
    refine ⟨Finset.mem_singleton_self 0, by simpa using this, this, le_rfl, by simp, by simp⟩
  have hpol := hP z hzZ 0 ⌊x⌋₊ (fun _ => 0) (fun _ => {0}) hrange
  simp only [Nat.cast_zero, zero_div, sub_zero, Finset.prod_const_one, mul_one] at hpol
  -- our set is inside the sifted set
  have hsub : ((Finset.Icc 1 ⌊x⌋₊).filter fun n => x ^ ι < (n.minFac : ℝ)) ⊆
      (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ Nat.primesLE z, n % p ∉ ({0} : Finset ℕ)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, hn.1.2⟩, fun p hp h0 => ?_⟩
    have hpp := Nat.mem_primesLE.1 hp
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (Finset.mem_singleton.1 h0)
    have hmin : n.minFac ≤ p := Nat.minFac_le_of_dvd hpp.2.two_le hdvd
    have hpz : (p : ℝ) ≤ z := by exact_mod_cast hpp.1
    have hwι : w ≤ x ^ ι := Real.rpow_le_rpow_of_exponent_le hx1 hι'le
    have : (n.minFac : ℝ) ≤ p := by exact_mod_cast hmin
    linarith [hn.2]
  have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter fun n => x ^ ι < (n.minFac : ℝ)).card : ℝ) ≤
      (((Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ Nat.primesLE z,
        n % p ∉ ({0} : Finset ℕ))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hB : (((⌊x⌋₊ - 0 : ℕ)) : ℝ) ≤ x := by simpa using Nat.floor_le hx0.le
  have hlz : 0 < Real.log z := lt_of_lt_of_le hlzpos hlogz
  have hmain : C₁ * ((((⌊x⌋₊ - 0 : ℕ)) : ℝ) / Real.log z) ≤ 2 * C₁ / ι' * x / Real.log x := by
    have h1 : (((⌊x⌋₊ - 0 : ℕ)) : ℝ) / Real.log z ≤ x / (ι' / 2 * Real.log x) :=
      div_le_div₀ hx0.le hB hlzpos hlogz
    have e : C₁ * (x / (ι' / 2 * Real.log x)) = 2 * C₁ / ι' * x / Real.log x := by field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left h1 hC₁.le
  -- the error term
  have hzx : (z : ℝ) ≤ x := by
    have : w ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (show ι' ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    linarith
  have hz2sq : (z : ℝ) ^ 2 ≤ x ^ (1 / 2 : ℝ) := by
    have h1 : w ^ 2 ≤ x ^ (1 / 2 : ℝ) := by
      rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    nlinarith
  have hlzx : Real.log z ≤ Real.log x := Real.log_le_log (by linarith) hzx
  have hlz0 : 0 ≤ Real.log z := hlz.le
  have hE : C₁ * (z : ℝ) ^ 2 * (1 + Real.log z) ^ (3 * (0 + 1)) ≤ C₁ * 2 ^ 20 * 4 * x / Real.log x := by
    rw [show 3 * (0 + 1) = 3 by rfl]
    have h1 : (1 + Real.log z) ^ 3 ≤ (1 + Real.log x) ^ 3 := by gcongr
    have hb := log_pow_bound hx3
    have hxx : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by rw [← Real.rpow_add hx0]; norm_num
    rw [le_div_iff₀ (by linarith)]
    have hsq0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    calc C₁ * (z : ℝ) ^ 2 * (1 + Real.log z) ^ 3 * Real.log x
        ≤ C₁ * x ^ (1 / 2 : ℝ) * ((1 + Real.log x) ^ 3 * Real.log x) := by
          have : (z : ℝ) ^ 2 * (1 + Real.log z) ^ 3 ≤ x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 3 :=
            mul_le_mul hz2sq h1 (by positivity) hsq0
          have h := mul_le_mul_of_nonneg_left this (show 0 ≤ C₁ * Real.log x by positivity)
          calc C₁ * (z : ℝ) ^ 2 * (1 + Real.log z) ^ 3 * Real.log x
              = C₁ * Real.log x * ((z : ℝ) ^ 2 * (1 + Real.log z) ^ 3) := by ring
            _ ≤ C₁ * Real.log x * (x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 3) := h
            _ = _ := by ring
      _ ≤ C₁ * x ^ (1 / 2 : ℝ) * (2 ^ 20 * x ^ (1 / 2 : ℝ)) := by gcongr
      _ = C₁ * 2 ^ 20 * x := by
          rw [show C₁ * x ^ (1 / 2 : ℝ) * (2 ^ 20 * x ^ (1 / 2 : ℝ)) =
            C₁ * 2 ^ 20 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) by ring, hxx]
      _ ≤ C₁ * 2 ^ 20 * 4 * x := by nlinarith
  calc _ ≤ _ := hcard
    _ ≤ _ := hpol
    _ ≤ 2 * C₁ / ι' * x / Real.log x + C₁ * 2 ^ 20 * 4 * x / Real.log x := add_le_add hmain hE
    _ = (2 * C₁ / ι' + C₁ * 2 ^ 20 * 4) * x / Real.log x := by ring
