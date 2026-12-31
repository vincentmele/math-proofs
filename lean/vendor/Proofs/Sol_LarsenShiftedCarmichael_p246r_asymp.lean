/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_asymp`, Prove2Me theorem 5072452a-0e8d-56e0-b80e-d6f9e04e28d2
  https://prove2.me/theorems/5072452a-0e8d-56e0-b80e-d6f9e04e28d2
Submission dec82f95-b58b-4b19-876a-8d8f577be7c3 by vincentmele,
  submitted 2026-12-30 01:06 UTC, accepted 2026-12-30 01:10 UTC.
Statement by vincentmele, published 2026-12-30 00:56 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:10 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_asymp`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_ArtinPrimitiveRoots_mertens_prime_reciprocals

/-!
# The numerical conditions of the construction hold for every large `y`

Every condition is a power of `log y` against a positive power of `y` (`log^r y = o(y^s)`), a lower bound for
`log y`, or (Mertens) `Σ_{y^{1/7} < p ≤ y} 1/p → log 7 < 5/2`.
-/

namespace LarsenShiftedCarmichael

open Filter

private theorem ev_pow_le (n : ℕ) (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, Real.log y ^ n ≤ c * y ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) hs).bound hc
  filter_upwards [h, eventually_ge_atTop 1] with y hy hy1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hy1) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_natCast] at hy
  exact hy

private theorem pow_ge_mul (L : ℝ) (hL : 1 ≤ L) (a b : ℕ) (hab : a + 1 ≤ b) : L ^ a * L ≤ L ^ b := by
  rw [← pow_succ]; exact pow_le_pow_right₀ hL hab

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Filter

set_option maxHeartbeats 1600000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_asymp (ι ρ C : ℝ) (κ : ℕ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 18 - 3 * ι) (hC : 0 < C) (hκ : 20 ≤ κ) :
    ∀ᶠ y : ℝ in Filter.atTop, 1 ≤ y ∧ 2 ≤ Real.log y ∧ 5120 ≤ Real.log y ∧
      y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ ∧
      64 * (1 + Real.log y) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ ∧
      7 * (⌈2 * Real.log y⌉₊ : ℝ) + (7 * (⌈2 * Real.log y⌉₊ : ℝ)) ^ 6 * (1 + Real.log y) * y ^ ρ *
        Real.log y ^ 3 / (40 * C * Real.log y ^ κ) ≤ Real.exp (-1) * y ^ ρ ∧
      (y + 1) * Real.exp (-(⌈2 * Real.log y⌉₊ : ℝ)) ≤ 1 / 6 ∧
      16 * (y ^ ρ) ^ 2 * Real.log y ^ 6 *
        (y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ)) ≤ C ^ 2 / 2880 ∧
      16 * (y ^ ρ) ^ 2 ≤ C * y / Real.log y ^ 3 ∧
      (y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) *
        Real.exp (-(y ^ (1 / 6 - 2 * ι) / (16 * y ^ ρ * Real.log y ^ (κ + 7)))) ≤ 1 / 6 ∧
      7680 * Real.pi ^ 2 * (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2 ≤ Real.log y ^ 3 ∧
      Real.log y ^ 7 * y ^ ρ ≤ 5 * y ^ 2 ∧
      ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ y ^ ((1 : ℝ) / 7) < (p : ℝ)),
        (1 : ℝ) / p ≤ 5 / 2 ∧
      1 + y ^ ((1 : ℝ) / 2) ≤ C * y / Real.log y ^ 3 ∧
      2 * ((y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) + 1) *
        Real.exp (-(y ^ (1 / 6 - 2 * ι) / (3072 * y ^ ρ * Real.log y ^ (κ + 8)))) < 1 ∧
      512 * Real.log y ^ (κ + 8) ≤ y ^ (2 * ι) ∧
      2 * Real.log y ^ κ ≤ y ^ (1 / 6 - 2 * ι + ρ) := by
  set θ : ℝ := 1 / 6 - 2 * ι with hθ
  have hθρ : 0 < θ - 2 * ρ := by rw [hθ]; linarith
  have h3ρθ : 3 * ρ - θ ≤ 0 := by rw [hθ]; linarith
  have hθ0 : 0 < θ + ρ := by rw [hθ]; linarith
  -- lower bounds on log y
  set K : ℝ := max (max (max 5120 (1 / (40 * C))) (max (128 / (40 * C)) (2 * 21 ^ 6 * 2 * Real.exp 1 / (40 * C))))
    (max (16 * 2880 / (40 * C ^ 3)) (30720 * Real.pi ^ 2 + 7)) with hK
  have eL := Real.tendsto_log_atTop.eventually_ge_atTop K
  have e1 := ev_pow_le 1 ρ (Real.exp (-1) / 42) hρ (by positivity)
  have e3 := ev_pow_le 3 (1 - 2 * ρ) (C / 16) (by linarith) (by positivity)
  have e7 := ev_pow_le 7 (2 - ρ) 5 (by linarith) (by norm_num)
  have e8 := ev_pow_le (κ + 8) (θ - 2 * ρ) (1 / 112) hθρ (by norm_num)
  have e9 := ev_pow_le (κ + 9) (θ - 2 * ρ) (1 / 21504) hθρ (by norm_num)
  have e10 := ev_pow_le (κ + 8) (2 * ι) (1 / 512) (by linarith) (by norm_num)
  have e11 := ev_pow_le κ (θ + ρ) (1 / 2) hθ0 (by norm_num)
  have e12 := ev_pow_le 3 (1 / 2) (C / 2) (by norm_num) (by positivity)
  have hmert := ArtinPrimitiveRoots.mertens_prime_reciprocals (1 / 7) 1 (by norm_num) (by norm_num)
  have hlog7 : Real.log (1 / (1 / 7)) < 5 / 2 := by
    rw [show (1 : ℝ) / (1 / 7) = 7 by norm_num]
    have h1 : Real.log 7 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h3 := Real.log_two_lt_d9
    linarith
  have eM := hmert.eventually (gt_mem_nhds hlog7)
  filter_upwards [eL, e1, e3, e7, e8, e9, e10, e11, e12, eM, eventually_ge_atTop (2 : ℝ)]
    with y hL he1 he3 he7 he8 he9 he10 he11 he12 heM hy2
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  set L := Real.log y with hLdef
  have hK1 : 5120 ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hKC1 : 1 / (40 * C) ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hKC2 : 128 / (40 * C) ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hKC3 : 2 * 21 ^ 6 * 2 * Real.exp 1 / (40 * C) ≤ K :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hKC4 : 16 * 2880 / (40 * C ^ 3) ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKC5 : 30720 * Real.pi ^ 2 + 7 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL5120 : 5120 ≤ L := le_trans hK1 hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hyρ1 : 1 ≤ y ^ ρ := Real.one_le_rpow hy1 hρ.le
  have hpowκ : ∀ a : ℕ, a + 1 ≤ κ → L ^ a * L ≤ L ^ κ := fun a ha => pow_ge_mul L hL1 a κ ha
  have hLC : ∀ c : ℝ, 0 < c → ∀ a : ℕ, a + 1 ≤ κ → c / (40 * C) ≤ K → c * L ^ a ≤ 40 * C * L ^ κ := by
    intro c hc a ha hcK
    have h1 : c ≤ 40 * C * L := by
      have := le_trans hcK hL
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    calc c * L ^ a ≤ 40 * C * L * L ^ a := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 40 * C * (L ^ a * L) := by ring
      _ ≤ 40 * C * L ^ κ := mul_le_mul_of_nonneg_left (hpowκ a ha) (by positivity)
  -- k = ⌈2L⌉
  have hk1 : (⌈2 * L⌉₊ : ℝ) ≤ 3 * L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * L by linarith); linarith
  have hk2 : 2 * L ≤ (⌈2 * L⌉₊ : ℝ) := Nat.le_ceil _
  have hyρθ : y ^ (ρ - θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by rw [hθ]; linarith)
  -- the prefactor (y+1)^m y^m (y+1) ≤ exp(6 y^ρ L)
  have hm : ((⌊y ^ ρ⌋₊ : ℕ) : ℝ) ≤ y ^ ρ := Nat.floor_le (by linarith)
  have hP : (y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) ≤ Real.exp (6 * y ^ ρ * L) := by
    have h2y : 2 * y ≤ y * y := mul_le_mul_of_nonneg_right hy2 hy0.le
    have hy2' : y + 1 ≤ y ^ 2 := by rw [sq]; linarith
    have hyy : y ≤ y ^ 2 := by rw [sq]; linarith
    have h1 : (y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) ≤
        (y ^ 2) ^ ⌊y ^ ρ⌋₊ * (y ^ 2) ^ ⌊y ^ ρ⌋₊ * y ^ 2 := by
      apply mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by linarith) hy2' _) (pow_le_pow_left₀ (by linarith) hyy _)
        (by positivity) (by positivity)) hy2' (by linarith) (by positivity)
    have h2 : (y ^ 2) ^ ⌊y ^ ρ⌋₊ * (y ^ 2) ^ ⌊y ^ ρ⌋₊ * y ^ 2 = Real.exp (((4 * ⌊y ^ ρ⌋₊ + 2 : ℕ) : ℝ) * L) := by
      rw [Real.exp_nat_mul, hLdef, Real.exp_log hy0]
      ring
    have h3 : ((4 * ⌊y ^ ρ⌋₊ + 2 : ℕ) : ℝ) * L ≤ 6 * y ^ ρ * L := by
      apply mul_le_mul_of_nonneg_right _ hL0.le
      push_cast; linarith
    rw [h2] at h1
    exact le_trans h1 (Real.exp_le_exp.2 h3)
  have hlog6 : Real.log 6 ≤ y ^ ρ * L := by
    have h1 : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : L ≤ y ^ ρ * L := by
      calc L = 1 * L := (one_mul _).symm
        _ ≤ y ^ ρ * L := mul_le_mul_of_nonneg_right hyρ1 hL0.le
    linarith
  refine ⟨hy1, by linarith, hL5120, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- H2
    calc y ^ (ρ - θ) * L ^ 3 ≤ 1 * L ^ 3 := mul_le_mul_of_nonneg_right hyρθ (by positivity)
      _ = 1 * L ^ 3 := rfl
      _ ≤ 40 * C * L ^ κ := hLC 1 one_pos 3 (by omega) hKC1
  · -- H3
    calc 64 * (1 + L) * L ^ 3 ≤ 128 * L ^ 4 := by
          have : 1 + L ≤ 2 * L := by linarith
          calc 64 * (1 + L) * L ^ 3 ≤ 64 * (2 * L) * L ^ 3 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) (by positivity)
            _ = 128 * L ^ 4 := by ring
      _ ≤ 40 * C * L ^ κ := hLC 128 (by norm_num) 4 (by omega) hKC2
  · -- H4
    have hA : 7 * (⌈2 * L⌉₊ : ℝ) ≤ Real.exp (-1) / 2 * y ^ ρ := by
      have : L ^ 1 ≤ Real.exp (-1) / 42 * y ^ ρ := he1
      rw [pow_one] at this
      linarith
    have hB : (7 * (⌈2 * L⌉₊ : ℝ)) ^ 6 * (1 + L) * y ^ ρ * L ^ 3 / (40 * C * L ^ κ) ≤
        Real.exp (-1) / 2 * y ^ ρ := by
      have h1 : (7 * (⌈2 * L⌉₊ : ℝ)) ^ 6 ≤ 21 ^ 6 * L ^ 6 := by
        calc (7 * (⌈2 * L⌉₊ : ℝ)) ^ 6 ≤ (21 * L) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
          _ = 21 ^ 6 * L ^ 6 := by ring
      have h2 : (7 * (⌈2 * L⌉₊ : ℝ)) ^ 6 * (1 + L) * L ^ 3 ≤ 2 * 21 ^ 6 * L ^ 10 := by
        calc (7 * (⌈2 * L⌉₊ : ℝ)) ^ 6 * (1 + L) * L ^ 3 ≤ (21 ^ 6 * L ^ 6) * (2 * L) * L ^ 3 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul h1 (by linarith) (by linarith) (by positivity)
          _ = 2 * 21 ^ 6 * L ^ 10 := by ring
      have h3 : 2 * 21 ^ 6 * 2 * Real.exp 1 * L ^ 10 ≤ 40 * C * L ^ κ :=
        hLC (2 * 21 ^ 6 * 2 * Real.exp 1) (by positivity) 10 (by omega) hKC3
      have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      rw [div_le_iff₀ (by positivity)]
      have h4 : 2 * 21 ^ 6 * L ^ 10 ≤ Real.exp (-1) / 2 * (40 * C * L ^ κ) := by
        have : Real.exp (-1) / 2 * (2 * 21 ^ 6 * 2 * Real.exp 1 * L ^ 10) = 2 * 21 ^ 6 * L ^ 10 := by
          rw [show Real.exp (-1) / 2 * (2 * 21 ^ 6 * 2 * Real.exp 1 * L ^ 10) =
            (Real.exp (-1) * Real.exp 1) * (2 * 21 ^ 6 * L ^ 10) by ring, hexp, one_mul]
        rw [← this]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      calc (7 * (⌈2 * L⌉₊ : ℝ)) ^ 6 * (1 + L) * y ^ ρ * L ^ 3 =
            ((7 * (⌈2 * L⌉₊ : ℝ)) ^ 6 * (1 + L) * L ^ 3) * y ^ ρ := by ring
        _ ≤ (2 * 21 ^ 6 * L ^ 10) * y ^ ρ := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ ≤ (Real.exp (-1) / 2 * (40 * C * L ^ κ)) * y ^ ρ := mul_le_mul_of_nonneg_right h4 (by linarith)
        _ = Real.exp (-1) / 2 * y ^ ρ * (40 * C * L ^ κ) := by ring
    linarith
  · -- H5
    have h1 : Real.exp (-(⌈2 * L⌉₊ : ℝ)) ≤ Real.exp (-(2 * L)) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-(2 * L)) = 1 / y ^ 2 := by
      rw [show -(2 * L) = -(2 * Real.log y) from rfl, ← Real.log_rpow hy0, Real.exp_neg,
        Real.exp_log (by positivity)]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hy7 : 7 ≤ y := by
      have h1 := Real.add_one_le_exp L
      rw [hLdef, Real.exp_log hy0] at h1
      linarith
    calc (y + 1) * Real.exp (-(⌈2 * L⌉₊ : ℝ)) ≤ (y + 1) * (1 / y ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) (by linarith)
      _ ≤ 1 / 6 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have h6 : 7 * y ≤ y * y := mul_le_mul_of_nonneg_right hy7 hy0.le
          calc (y + 1) * 6 = 6 * y + 6 := by ring
            _ ≤ 7 * y := by linarith
            _ ≤ y * y := h6
            _ = 1 * y ^ 2 := by ring
  · -- H6
    have h1 : (y ^ ρ) ^ 2 * y ^ (ρ - θ) ≤ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, ← Real.rpow_add hy0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hy1 (by push_cast; linarith)
    have h2 : 16 * 2880 * L ^ 9 ≤ C ^ 2 * (40 * C * L ^ κ) := by
      have := hLC (16 * 2880 / C ^ 2) (by positivity) 9 (by omega) (by
        rw [div_div, show C ^ 2 * (40 * C) = 40 * C ^ 3 by ring]; exact hKC4)
      have e : C ^ 2 * (16 * 2880 / C ^ 2 * L ^ 9) = 16 * 2880 * L ^ 9 := by field_simp
      rw [← e]; exact mul_le_mul_of_nonneg_left this (by positivity)
    rw [show 16 * (y ^ ρ) ^ 2 * L ^ 6 * (y ^ (ρ - θ) * L ^ 3 / (40 * C * L ^ κ)) =
      ((y ^ ρ) ^ 2 * y ^ (ρ - θ)) * (16 * L ^ 9 / (40 * C * L ^ κ)) by ring]
    have h3 : 16 * L ^ 9 / (40 * C * L ^ κ) ≤ C ^ 2 / 2880 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc ((y ^ ρ) ^ 2 * y ^ (ρ - θ)) * (16 * L ^ 9 / (40 * C * L ^ κ)) ≤ 1 * (C ^ 2 / 2880) :=
          mul_le_mul h1 h3 (by positivity) zero_le_one
      _ = C ^ 2 / 2880 := one_mul _
  · -- H7
    have h1 : L ^ 3 ≤ C / 16 * y ^ (1 - 2 * ρ) := he3
    have e : (y ^ ρ) ^ 2 * y ^ (1 - 2 * ρ) = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, ← Real.rpow_add hy0]; push_cast; ring_nf
      exact Real.rpow_one y
    rw [le_div_iff₀ (by positivity)]
    calc 16 * (y ^ ρ) ^ 2 * L ^ 3 ≤ 16 * (y ^ ρ) ^ 2 * (C / 16 * y ^ (1 - 2 * ρ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * ((y ^ ρ) ^ 2 * y ^ (1 - 2 * ρ)) := by ring
      _ = C * y := by rw [e]
  · -- H8
    have hX : 7 * y ^ ρ * L ≤ y ^ θ / (16 * y ^ ρ * L ^ (κ + 7)) := by
      have h1 : L ^ (κ + 8) ≤ 1 / 112 * y ^ (θ - 2 * ρ) := he8
      have e : y ^ (2 * ρ) * y ^ (θ - 2 * ρ) = y ^ θ := by rw [← Real.rpow_add hy0]; ring_nf
      have e2 : (y ^ ρ) ^ 2 = y ^ (2 * ρ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; ring_nf
      rw [le_div_iff₀ (by positivity)]
      calc 7 * y ^ ρ * L * (16 * y ^ ρ * L ^ (κ + 7)) = 112 * (y ^ ρ) ^ 2 * L ^ (κ + 8) := by ring
        _ ≤ 112 * (y ^ ρ) ^ 2 * (1 / 112 * y ^ (θ - 2 * ρ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = y ^ (2 * ρ) * y ^ (θ - 2 * ρ) := by rw [e2]; ring
        _ = y ^ θ := e
    calc (y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) * Real.exp (-(y ^ θ / (16 * y ^ ρ * L ^ (κ + 7))))
        ≤ Real.exp (6 * y ^ ρ * L) * Real.exp (-(y ^ θ / (16 * y ^ ρ * L ^ (κ + 7)))) :=
          mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le
      _ = Real.exp (6 * y ^ ρ * L - y ^ θ / (16 * y ^ ρ * L ^ (κ + 7))) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-Real.log 6) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 6 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  · -- H10
    have hlog4 : 1 ≤ Real.log 4 := by
      have h := Real.log_two_gt_d9
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have hpi : 0 < 16 * Real.pi ^ 2 := by positivity
    have hlog16 : Real.log (16 * Real.pi ^ 2) ≤ 16 * Real.pi ^ 2 := by
      have := Real.log_le_sub_one_of_pos hpi; linarith
    have hlog16' : 0 ≤ Real.log (16 * Real.pi ^ 2) := by
      apply Real.log_nonneg
      have : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have : (9 : ℝ) ≤ Real.pi ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) this.le 2; norm_num at h; linarith
      linarith
    have hnum : Real.log (16 * Real.pi ^ 2 * y ^ ρ) = Real.log (16 * Real.pi ^ 2) + ρ * L := by
      rw [Real.log_mul hpi.ne' (by positivity), Real.log_rpow hy0]
    have hlgle : Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) ≤ 16 * Real.pi ^ 2 + L := by
      rw [Real.logb, hnum, div_le_iff₀ (by linarith)]
      have hρL : ρ * L ≤ L := by
        have : ρ ≤ 1 := by linarith
        calc ρ * L ≤ 1 * L := mul_le_mul_of_nonneg_right this hL0.le
          _ = L := one_mul _
      have h0 : 0 ≤ Real.log (16 * Real.pi ^ 2) + ρ * L := by positivity
      have h1 : Real.log (16 * Real.pi ^ 2) + ρ * L ≤ (Real.log (16 * Real.pi ^ 2) + ρ * L) * Real.log 4 := by
        calc Real.log (16 * Real.pi ^ 2) + ρ * L = (Real.log (16 * Real.pi ^ 2) + ρ * L) * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hlog4 h0
      have h3 : (16 * Real.pi ^ 2 + L) * 1 ≤ (16 * Real.pi ^ 2 + L) * Real.log 4 :=
        mul_le_mul_of_nonneg_left hlog4 (by positivity)
      linarith
    have hlg0 : 0 ≤ Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) := by
      rw [Real.logb, hnum]; positivity
    have hLbig : 30720 * Real.pi ^ 2 ≤ L := by linarith
    have hpi1 : 1 ≤ Real.pi ^ 2 := by
      have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h3.le 2; norm_num at h; linarith
    have h2 : Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1 ≤ 2 * L := by
      have : 16 * Real.pi ^ 2 + 1 ≤ L := by linarith
      linarith
    calc 7680 * Real.pi ^ 2 * (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2
        ≤ 7680 * Real.pi ^ 2 * (2 * L) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h2 2) (by positivity)
      _ = (30720 * Real.pi ^ 2) * L ^ 2 := by ring
      _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right hLbig (by positivity)
      _ = L ^ 3 := by ring
  · -- H11
    have h1 : L ^ 7 ≤ 5 * y ^ (2 - ρ) := he7
    have e : y ^ (2 - ρ) * y ^ ρ = y ^ 2 := by
      rw [← Real.rpow_add hy0]; ring_nf; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc L ^ 7 * y ^ ρ ≤ 5 * y ^ (2 - ρ) * y ^ ρ := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = 5 * y ^ 2 := by rw [mul_assoc, e]
  · -- H12
    have := heM
    simp only [Real.rpow_one] at this
    exact this.le
  · -- removal
    have h1 : L ^ 3 ≤ C / 2 * y ^ ((1 : ℝ) / 2) := he12
    have hs1 : 1 ≤ y ^ ((1 : ℝ) / 2) := Real.one_le_rpow hy1 (by norm_num)
    have e : y ^ ((1 : ℝ) / 2) * y ^ ((1 : ℝ) / 2) = y := by
      rw [← Real.rpow_add hy0]; norm_num
    rw [le_div_iff₀ (by positivity)]
    calc (1 + y ^ ((1 : ℝ) / 2)) * L ^ 3 ≤ (2 * y ^ ((1 : ℝ) / 2)) * (C / 2 * y ^ ((1 : ℝ) / 2)) :=
          mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      _ = C * (y ^ ((1 : ℝ) / 2) * y ^ ((1 : ℝ) / 2)) := by ring
      _ = C * y := by rw [e]
  · -- split sum
    have hX : 7 * y ^ ρ * L ≤ y ^ θ / (3072 * y ^ ρ * L ^ (κ + 8)) := by
      have h1 : L ^ (κ + 9) ≤ 1 / 21504 * y ^ (θ - 2 * ρ) := he9
      have e : y ^ (2 * ρ) * y ^ (θ - 2 * ρ) = y ^ θ := by rw [← Real.rpow_add hy0]; ring_nf
      have e2 : (y ^ ρ) ^ 2 = y ^ (2 * ρ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; ring_nf
      rw [le_div_iff₀ (by positivity)]
      calc 7 * y ^ ρ * L * (3072 * y ^ ρ * L ^ (κ + 8)) = 21504 * (y ^ ρ) ^ 2 * L ^ (κ + 9) := by ring
        _ ≤ 21504 * (y ^ ρ) ^ 2 * (1 / 21504 * y ^ (θ - 2 * ρ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = y ^ (2 * ρ) * y ^ (θ - 2 * ρ) := by rw [e2]; ring
        _ = y ^ θ := e
    have hP1 : (1 : ℝ) ≤ (y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) := by
      have a1 : (1 : ℝ) ≤ (y + 1) ^ ⌊y ^ ρ⌋₊ := one_le_pow₀ (by linarith)
      have a2 : (1 : ℝ) ≤ y ^ ⌊y ^ ρ⌋₊ := one_le_pow₀ hy1
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul a1 a2 zero_le_one (by linarith)) (by linarith) zero_le_one (by positivity)
    have hexpL : Real.exp (-(y ^ ρ * L)) ≤ 1 / y := by
      have hLL : L ≤ y ^ ρ * L := by
        calc L = 1 * L := (one_mul _).symm
          _ ≤ y ^ ρ * L := mul_le_mul_of_nonneg_right hyρ1 hL0.le
      have h1 : Real.exp (-(y ^ ρ * L)) ≤ Real.exp (-L) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-L) = 1 / y := by rw [Real.exp_neg, hLdef, Real.exp_log hy0, one_div]
      exact h1.trans h2.le
    calc 2 * ((y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) + 1) *
          Real.exp (-(y ^ θ / (3072 * y ^ ρ * L ^ (κ + 8))))
        ≤ 2 * (2 * Real.exp (6 * y ^ ρ * L)) * Real.exp (-(y ^ θ / (3072 * y ^ ρ * L ^ (κ + 8)))) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith
      _ = 4 * Real.exp (6 * y ^ ρ * L - y ^ θ / (3072 * y ^ ρ * L ^ (κ + 8))) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ 4 * Real.exp (-(y ^ ρ * L)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
      _ ≤ 4 * (1 / y) := mul_le_mul_of_nonneg_left hexpL (by norm_num)
      _ < 1 := by
          rw [mul_one_div, div_lt_one hy0]
          have h1 := Real.add_one_le_exp L
          rw [hLdef, Real.exp_log hy0] at h1
          linarith
  · -- 512 L^{κ+8} ≤ y^{2ι}
    have := he10
    linarith
  · -- 2 L^κ ≤ y^{θ+ρ}
    have := he11
    linarith
