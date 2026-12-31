/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_knu`, Prove2Me theorem 6761da16-2e94-5352-aa8f-543f93e8e01b
  https://prove2.me/theorems/6761da16-2e94-5352-aa8f-543f93e8e01b
Submission bab21a13-add1-49da-91e7-250a12381246 by vincentmele,
  submitted 2026-12-30 08:34 UTC, accepted 2026-12-30 09:00 UTC.
Statement by vincentmele, published 2026-12-30 08:08 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 09:00 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_knu`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246i_nushift
import Theorems.Thm_LarsenShiftedCarmichael_p246i_nubound

/-!
# Landau's bound for the `n`-th difference of `K` from the oscillatory bound on `Re s = ν = 1/2 - 1/(2n)`

`p246i_nushift` writes `∑ (-1)^{n-l} C(n,l) K(w+lz)` as `(1/2π) ∫_ν Ξ(s) D^{1/2-s} G(s) dt` (integrable), and
`p246i_nubound` bounds every truncation of that integral by `A z^n (w+nz)^ν D^{1/2n}`. Hence the full integral
obeys the same bound, and `(w+nz)^ν ≤ ((n+1)w)^ν ≤ (n+1) w^ν` for `z ≤ w`, `0 ≤ ν ≤ 1`.
-/

open Complex MeasureTheory Filter Topology NumberField NumberField.InfinitePlace

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_knu (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (A : ℝ)
    (hA : ∀ lam T : ℝ, ‖∫ t in (-T)..T, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) *
        ((Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) * (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)))‖ ≤ A)
    (Kc : ℝ → ℂ)
    (hKc : ∀ w : ℝ, Kc w = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      (w : ℂ) ^ ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ)) *
        ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((Complex.Gammaℝ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))) :
    ∀ w z : ℝ, 0 < z → z ≤ w →
      ‖∑ l ∈ Finset.range (n + 1), (((-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) : ℝ) : ℂ) * Kc (w + (l : ℝ) * z)‖ ≤
        A / (2 * Real.pi) * ((n : ℝ) + 1) * z ^ n * |(discr K : ℝ)| ^ (1 / (2 * (n : ℝ))) *
          w ^ (1 / 2 - 1 / (2 * (n : ℝ))) := by
  intro w z hz hzw
  have hw : 0 < w := lt_of_lt_of_le hz hzw
  obtain ⟨hint, heq⟩ := LarsenShiftedCarmichael.p246i_nushift K n hn hn2 Kc hKc w z hw hz
  have hb := fun T => LarsenShiftedCarmichael.p246i_nubound K n hn hn2 A hA w z T hw hz
  have hlim := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hI := le_of_tendsto' hlim.norm (fun T => hb T)
  have hA0 : 0 ≤ A := by
    have := hA 0 0
    simpa using (norm_nonneg _).trans this
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hν0 : 0 ≤ 1 / 2 - 1 / (2 * (n : ℝ)) := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hν1 : 1 / 2 - 1 / (2 * (n : ℝ)) ≤ 1 := by
    have : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    linarith
  have h1 : (w + (n : ℝ) * z) ^ (1 / 2 - 1 / (2 * (n : ℝ))) ≤
      (((n : ℝ) + 1) * w) ^ (1 / 2 - 1 / (2 * (n : ℝ))) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) hν0
  have h2 : (((n : ℝ) + 1) * w) ^ (1 / 2 - 1 / (2 * (n : ℝ))) =
      ((n : ℝ) + 1) ^ (1 / 2 - 1 / (2 * (n : ℝ))) * w ^ (1 / 2 - 1 / (2 * (n : ℝ))) :=
    Real.mul_rpow (by positivity) hw.le
  have h3 : ((n : ℝ) + 1) ^ (1 / 2 - 1 / (2 * (n : ℝ))) ≤ (n : ℝ) + 1 := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) hν1
    rwa [Real.rpow_one] at this
  have hW : (w + (n : ℝ) * z) ^ (1 / 2 - 1 / (2 * (n : ℝ))) ≤ ((n : ℝ) + 1) * w ^ (1 / 2 - 1 / (2 * (n : ℝ))) :=
    h1.trans (h2 ▸ mul_le_mul_of_nonneg_right h3 (by positivity))
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc _ ≤ 1 / (2 * Real.pi) * (A * z ^ n * (w + (n : ℝ) * z) ^ (1 / 2 - 1 / (2 * (n : ℝ))) *
        |(discr K : ℝ)| ^ (1 / (2 * (n : ℝ)))) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ 1 / (2 * Real.pi) * (A * z ^ n * (((n : ℝ) + 1) * w ^ (1 / 2 - 1 / (2 * (n : ℝ)))) *
        |(discr K : ℝ)| ^ (1 / (2 * (n : ℝ)))) := by gcongr
    _ = _ := by ring
