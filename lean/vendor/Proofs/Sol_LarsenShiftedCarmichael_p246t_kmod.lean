/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246t_kmod`, Prove2Me theorem 9c92f3bc-269e-5fdb-bed8-09e47300b8f4
  https://prove2.me/theorems/9c92f3bc-269e-5fdb-bed8-09e47300b8f4
Submission 5b3985eb-fe1e-46ac-8f01-de660ff00ea2 by vincentmele,
  submitted 2026-12-30 10:37 UTC, accepted 2026-12-30 10:41 UTC.
Statement by vincentmele, published 2026-12-30 10:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 10:41 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246t_kmod`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246t_gamlow

/-!
# Lower bounds for the modulus of the reflected gamma kernel on a vertical line

`x = σ + m = 3/2 - 1/(2n) ∈ [5/4, 3/2)`. With `|2 cos(a+ib)| ≥ 2|cos a| cosh b` and `|2 sin(a+ib)| ≥ 2|sin a| cosh b`:
* `|t| ≥ 1/2`: raise `p246t_gamlow` (a) to the `n`-th power; `(9/4+t²)^{n(3/2-x)} = √(9/4+t²)`,
  `exp(6n(3/2-x)/t²) = exp(3/t²)`, and `cosh(πt)^n = cosh(πt)^{r₁} (cosh(πt)²)^{r₂} ≤ (8|2cos|²)^{r₁} (|2 sin|²)^{r₂}`;
* `|t| ≤ 1/2`: `p246t_gamlow` (b), `|2cos|² ≥ 1/4`, `|2 sin|² ≥ 1`.
-/

open Complex

namespace P246tKmod

private lemma re_cos (a b : ℝ) : (Complex.cos ((a : ℂ) + (b : ℂ) * I)).re = Real.cos a * Real.cosh b := by
  rw [Complex.cos_add_mul_I]
  simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.cosh_ofReal_re]

private lemma re_sin (a b : ℝ) : (Complex.sin ((a : ℂ) + (b : ℂ) * I)).re = Real.sin a * Real.cosh b := by
  rw [Complex.sin_add_mul_I]
  simp [Complex.mul_re, Complex.sin_ofReal_re, Complex.cosh_ofReal_re]

private lemma two_cos_sq (a b : ℝ) :
    4 * Real.cos a ^ 2 * Real.cosh b ^ 2 ≤ ‖2 * Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
  have h := Complex.abs_re_le_norm (Complex.cos ((a : ℂ) + (b : ℂ) * I))
  rw [re_cos, abs_mul, abs_of_pos (Real.cosh_pos b)] at h
  rw [norm_mul, Complex.norm_two]
  have h0 : 0 ≤ |Real.cos a| * Real.cosh b := by positivity
  have := pow_le_pow_left₀ h0 h 2
  calc 4 * Real.cos a ^ 2 * Real.cosh b ^ 2 = 4 * (|Real.cos a| * Real.cosh b) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
    _ ≤ 4 * ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by linarith
    _ = (2 * ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖) ^ 2 := by ring

private lemma two_sin_sq (a b : ℝ) :
    4 * Real.sin a ^ 2 * Real.cosh b ^ 2 ≤ ‖2 * Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
  have h := Complex.abs_re_le_norm (Complex.sin ((a : ℂ) + (b : ℂ) * I))
  rw [re_sin, abs_mul, abs_of_pos (Real.cosh_pos b)] at h
  rw [norm_mul, Complex.norm_two]
  have h0 : 0 ≤ |Real.sin a| * Real.cosh b := by positivity
  have := pow_le_pow_left₀ h0 h 2
  calc 4 * Real.sin a ^ 2 * Real.cosh b ^ 2 = 4 * (|Real.sin a| * Real.cosh b) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
    _ ≤ 4 * ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by linarith
    _ = (2 * ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖) ^ 2 := by ring

private theorem kmod (n r1 r2 m : ℕ) (hn : r1 + 2 * r2 = n) (hn2 : 2 ≤ n) (σ : ℝ)
    (hx : 2 * (n : ℝ) * (3 / 2 - (σ + (m : ℝ))) = 1)
    (hcos : 1 / 16 ≤ Real.cos (Real.pi * σ / 2) ^ 2) (hsin : 1 / 4 ≤ Real.sin (Real.pi * σ) ^ 2)
    (t : ℝ) :
    (1 / 2 ≤ |t| →
      (Real.pi * (1 / 4 + t ^ 2)) ^ n ≤
        8 ^ r1 * Real.sqrt (9 / 4 + t ^ 2) * Real.exp (3 / t ^ 2) *
          (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))‖ ^ (2 * n) *
            ‖2 * Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ^ (2 * r1) *
            ‖2 * Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * r2))) ∧
    (|t| ≤ 1 / 2 →
      1 ≤ 400 ^ n * 4 ^ r1 *
          (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))‖ ^ (2 * n) *
            ‖2 * Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ^ (2 * r1) *
            ‖2 * Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * r2))) := by
  set x : ℝ := σ + (m : ℝ) with hxdef
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hd : 3 / 2 - x = 1 / (2 * (n : ℝ)) := by
    field_simp; linarith
  have hxhi : x ≤ 3 / 2 := by
    have : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    linarith
  have hxlo : 5 / 4 ≤ x := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hw : (σ : ℂ) + (t : ℂ) * I + (m : ℂ) = ((x : ℝ) : ℂ) + (t : ℂ) * I := by
    rw [hxdef]; push_cast; ring
  have hz1 : (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) / 2 =
      ((Real.pi * σ / 2 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * I := by push_cast; ring
  have hz2 : (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) =
      ((Real.pi * σ : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [hw, hz1, hz2]
  set G := ‖Complex.Gamma ((x : ℂ) + (t : ℂ) * I)‖ with hG
  set C := ‖2 * Complex.cos (((Real.pi * σ / 2 : ℝ) : ℂ) + ((Real.pi * t / 2 : ℝ) : ℂ) * I)‖ with hC
  set S := ‖2 * Complex.sin (((Real.pi * σ : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * I)‖ with hS
  have hCsq := two_cos_sq (Real.pi * σ / 2) (Real.pi * t / 2)
  have hSsq := two_sin_sq (Real.pi * σ) (Real.pi * t)
  rw [← hC] at hCsq
  rw [← hS] at hSsq
  have hG0 : 0 ≤ G := norm_nonneg _
  have hC0 : 0 ≤ C := norm_nonneg _
  have hS0 : 0 ≤ S := norm_nonneg _
  have hpow : ∀ (u : ℝ) (k : ℕ), u ^ (2 * k) = (u ^ 2) ^ k := fun u k => pow_mul u 2 k
  constructor
  · intro ht
    have h1 := LarsenShiftedCarmichael.p246t_gamlow.1 x t (by linarith) hxhi ht
    rw [← hG] at h1
    have ht2 : 0 < t ^ 2 := by
      have : 0 < |t| := by linarith
      rw [← sq_abs]; positivity
    have hch := Real.cosh_pos (Real.pi * t)
    set R := (9 / 4 + t ^ 2) ^ (3 / 2 - x) with hR
    set X := Real.exp (6 * (3 / 2 - x) / t ^ 2) with hX
    have hR0 : 0 ≤ R := by positivity
    have hX0 : 0 ≤ X := by positivity
    have hRn : R ^ n = Real.sqrt (9 / 4 + t ^ 2) := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hd, Real.sqrt_eq_rpow]
      congr 1; field_simp
    have hXn : X ^ n = Real.exp (3 / t ^ 2) := by
      rw [hX, ← Real.exp_nat_mul, hd]; congr 1; field_simp; ring
    -- cosh bounds
    have hcp : Real.cosh (Real.pi * t) ≤ 8 * C ^ 2 := by
      have e : Real.cosh (Real.pi * t) = Real.cosh (Real.pi * t / 2) ^ 2 + Real.sinh (Real.pi * t / 2) ^ 2 := by
        rw [← Real.cosh_two_mul]; ring_nf
      have e2 := Real.cosh_sq (Real.pi * t / 2)
      have hc2 : 0 ≤ Real.cosh (Real.pi * t / 2) ^ 2 := by positivity
      nlinarith
    have hsp : Real.cosh (Real.pi * t) ^ 2 ≤ S ^ 2 := by
      have hc2 : 0 ≤ Real.cosh (Real.pi * t) ^ 2 := by positivity
      nlinarith
    have hcoshn : Real.cosh (Real.pi * t) ^ n ≤ 8 ^ r1 * C ^ (2 * r1) * S ^ (2 * r2) := by
      rw [← hn, pow_add, pow_mul, hpow C r1, hpow S r2, ← mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ hch.le hcp r1)
        (pow_le_pow_left₀ (by positivity) hsp r2) (by positivity) (by positivity)
    have hbase : Real.pi * (1 / 4 + t ^ 2) ≤ G ^ 2 * R * X * Real.cosh (Real.pi * t) := by
      rw [div_le_iff₀ hch] at h1; linarith
    calc (Real.pi * (1 / 4 + t ^ 2)) ^ n ≤ (G ^ 2 * R * X * Real.cosh (Real.pi * t)) ^ n :=
          pow_le_pow_left₀ (by positivity) hbase n
      _ = (G ^ 2) ^ n * R ^ n * X ^ n * Real.cosh (Real.pi * t) ^ n := by ring
      _ ≤ (G ^ 2) ^ n * R ^ n * X ^ n * (8 ^ r1 * C ^ (2 * r1) * S ^ (2 * r2)) := by
          gcongr
      _ = 8 ^ r1 * Real.sqrt (9 / 4 + t ^ 2) * Real.exp (3 / t ^ 2) *
            (G ^ (2 * n) * C ^ (2 * r1) * S ^ (2 * r2)) := by
          rw [hRn, hXn, hpow G n]; ring
  · intro ht
    have h1 := LarsenShiftedCarmichael.p246t_gamlow.2 x t hxlo hxhi ht
    rw [← hG] at h1
    have hcosh1 : 1 ≤ Real.cosh (Real.pi * t / 2) ^ 2 := by
      have := Real.one_le_cosh (Real.pi * t / 2); nlinarith
    have hcosh2 : 1 ≤ Real.cosh (Real.pi * t) ^ 2 := by
      have := Real.one_le_cosh (Real.pi * t); nlinarith
    have hC4 : 1 / 4 ≤ C ^ 2 := by nlinarith
    have hS1 : 1 ≤ S ^ 2 := by nlinarith
    rw [hpow G n, hpow C r1, hpow S r2]
    have e1 : (1 : ℝ) = 400 ^ n * 4 ^ r1 * ((1 / 400) ^ n * (1 / 4) ^ r1 * 1) := by
      rw [div_pow, div_pow, one_pow, one_pow]; field_simp
    rw [e1]
    gcongr
    exact one_le_pow₀ hS1
end P246tKmod

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246t_kmod (n r1 r2 m : ℕ) (hn : r1 + 2 * r2 = n) (hn2 : 2 ≤ n) (σ : ℝ)
    (hx : 2 * (n : ℝ) * (3 / 2 - (σ + (m : ℝ))) = 1)
    (hcos : 1 / 16 ≤ Real.cos (Real.pi * σ / 2) ^ 2) (hsin : 1 / 4 ≤ Real.sin (Real.pi * σ) ^ 2)
    (t : ℝ) :
    (1 / 2 ≤ |t| →
      (Real.pi * (1 / 4 + t ^ 2)) ^ n ≤
        8 ^ r1 * Real.sqrt (9 / 4 + t ^ 2) * Real.exp (3 / t ^ 2) *
          (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))‖ ^ (2 * n) *
            ‖2 * Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ^ (2 * r1) *
            ‖2 * Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * r2))) ∧
    (|t| ≤ 1 / 2 →
      1 ≤ 400 ^ n * 4 ^ r1 *
          (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))‖ ^ (2 * n) *
            ‖2 * Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ^ (2 * r1) *
            ‖2 * Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * r2))) :=
  P246tKmod.kmod n r1 r2 m hn hn2 σ hx hcos hsin t
