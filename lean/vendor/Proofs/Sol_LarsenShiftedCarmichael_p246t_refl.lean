/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246t_refl`, Prove2Me theorem 9d8a45cb-87ae-5ed0-ac7f-c8cdf4d08ae3
  https://prove2.me/theorems/9d8a45cb-87ae-5ed0-ac7f-c8cdf4d08ae3
Submission 965f1e66-ac8c-4dcd-8ba9-91aeb160d2c6 by vincentmele,
  submitted 2026-12-30 10:29 UTC, accepted 2026-12-30 10:31 UTC.
Statement by vincentmele, published 2026-12-30 10:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 10:31 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246t_refl`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

/-!
# The gamma factor of a number field through the reflection formula

For `s` off the integers, with `L = log(2π)`:
* `Γℝ(1-s)/Γℝ(s) = (Γℂ(s) cos(πs/2))⁻¹ = e^{Ls} / (2 Γ(s) cos(πs/2))` (Mathlib's `Gammaℝ_div_Gammaℝ_one_sub`);
* `Γℂ(1-s)/Γℂ(s) = e^{2Ls} / (2 Γ(s)² sin(πs))` (Euler's reflection formula);
* `Γ(s+m) = Γ(s) ∏_{j<m} (s+j)`.
-/

open Complex

namespace P246tRefl

private lemma cpow_two_pi (z : ℂ) :
    (2 * (Real.pi : ℂ)) ^ z = Complex.exp (((Real.log (2 * Real.pi) : ℝ) : ℂ) * z) := by
  have h : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have h0 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  rw [h, Complex.cpow_def_of_ne_zero h0, ← Complex.ofReal_log (by positivity)]

private lemma exp_L : Complex.exp (((Real.log (2 * Real.pi) : ℝ) : ℂ)) = 2 * (Real.pi : ℂ) := by
  rw [← Complex.ofReal_exp, Real.exp_log (by positivity)]; push_cast; ring

private lemma Gamma_add_nat (s : ℂ) (hs : ∀ j : ℕ, s + (j : ℂ) ≠ 0) (m : ℕ) :
    Complex.Gamma (s + (m : ℂ)) = Complex.Gamma s * ∏ j ∈ Finset.range m, (s + (j : ℂ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, show s + ((k + 1 : ℕ) : ℂ) = (s + (k : ℂ)) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ (hs k), ih]
    ring

private theorem refl (n r1 r2 m : ℕ) (hn : r1 + 2 * r2 = n) (s : ℂ) (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    (Complex.Gammaℝ (1 - s) ^ r1 * Complex.Gammaℂ (1 - s) ^ r2) /
        (Complex.Gammaℝ s ^ r1 * Complex.Gammaℂ s ^ r2) =
      Complex.exp ((n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) * s) *
          (∏ j ∈ Finset.range m, (s + (j : ℂ))) ^ n /
        (Complex.Gamma (s + (m : ℂ)) ^ n * (2 * Complex.cos ((Real.pi : ℂ) * s / 2)) ^ r1 *
          (2 * Complex.sin ((Real.pi : ℂ) * s)) ^ r2) := by
  set L : ℂ := ((Real.log (2 * Real.pi) : ℝ) : ℂ) with hL
  have hpi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- nonvanishing
  have hnat : ∀ j : ℕ, s ≠ -(j : ℂ) := by
    intro j h; exact hs (-(j : ℤ)) (by rw [h]; push_cast; ring)
  have hsj : ∀ j : ℕ, s + (j : ℂ) ≠ 0 := by
    intro j h; exact hnat j (by linear_combination h)
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hnat
  have hsin : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro h; rw [Complex.sin_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    exact hs k (mul_left_cancel₀ hpi0 (by rw [hk]; ring))
  have hcos : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro h; rw [Complex.cos_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    exact hs (2 * k + 1) (mul_left_cancel₀ hpi0 (by push_cast; linear_combination 2 * hk))
  have hodd : ∀ j : ℕ, s ≠ -(2 * (j : ℂ) + 1) := by
    intro j h; exact hs (-(2 * (j : ℤ) + 1)) (by rw [h]; push_cast; ring)
  have hR1 : Complex.Gammaℝ (1 - s) ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]; rintro ⟨j, hj⟩
    exact hs (2 * j + 1) (by push_cast; linear_combination -hj)
  have hR : Complex.Gammaℝ s ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]; rintro ⟨j, hj⟩
    exact hs (-(2 * (j : ℤ))) (by rw [hj]; push_cast; ring)
  have hE : ∀ z : ℂ, Complex.exp z ≠ 0 := Complex.exp_ne_zero
  -- the two quotients
  have hA : Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s =
      Complex.exp (L * s) / (2 * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)) := by
    have h := Complex.Gammaℝ_div_Gammaℝ_one_sub hodd
    rw [Complex.Gammaℂ_def, cpow_two_pi] at h
    have h2 : Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s = (Complex.Gammaℝ s / Complex.Gammaℝ (1 - s))⁻¹ := by
      rw [inv_div]
    rw [h2, h, ← hL]
    have hexp : Complex.exp (L * -s) = (Complex.exp (L * s))⁻¹ := by
      rw [← Complex.exp_neg]; ring_nf
    rw [hexp]
    field_simp
  have hΓ1 : Complex.Gamma (1 - s) = (Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * s) * Complex.Gamma s) := by
    have h := Complex.Gamma_mul_Gamma_one_sub s
    rw [eq_div_iff (mul_ne_zero hsin hG)]
    calc Complex.Gamma (1 - s) * (Complex.sin ((Real.pi : ℂ) * s) * Complex.Gamma s)
        = (Complex.Gamma s * Complex.Gamma (1 - s)) * Complex.sin ((Real.pi : ℂ) * s) := by ring
      _ = (Real.pi : ℂ) := by rw [h, div_mul_cancel₀ _ hsin]
  have hB : Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s =
      Complex.exp (L * s) ^ 2 / (2 * Complex.Gamma s ^ 2 * Complex.sin ((Real.pi : ℂ) * s)) := by
    rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def, cpow_two_pi, cpow_two_pi, ← hL, hΓ1]
    have h1 : Complex.exp (L * -(1 - s)) = Complex.exp (L * s) / (2 * (Real.pi : ℂ)) := by
      rw [← exp_L, ← hL, ← Complex.exp_sub]; ring_nf
    have h2 : Complex.exp (L * -s) = (Complex.exp (L * s))⁻¹ := by
      rw [← Complex.exp_neg]; ring_nf
    rw [h1, h2]
    field_simp
  -- assemble
  have hsplit : (Complex.Gammaℝ (1 - s) ^ r1 * Complex.Gammaℂ (1 - s) ^ r2) /
      (Complex.Gammaℝ s ^ r1 * Complex.Gammaℂ s ^ r2) =
      (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) ^ r1 * (Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s) ^ r2 := by
    rw [div_pow, div_pow, mul_div_mul_comm]
  rw [hsplit, hA, hB, Gamma_add_nat s hsj m]
  have hQ : ∏ j ∈ Finset.range m, (s + (j : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hsj j)
  have hexpn : Complex.exp ((n : ℂ) * L * s) = Complex.exp (L * s) ^ n := by
    rw [← Complex.exp_nat_mul]; ring_nf
  rw [hexpn, ← hn, div_pow, div_pow, div_mul_div_comm]
  have hc2 : (2 : ℂ) ≠ 0 := two_ne_zero
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hc2 hG) hcos))
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hc2 (pow_ne_zero _ hG)) hsin)))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hG hQ)) (pow_ne_zero _ (mul_ne_zero hc2 hcos)))
      (pow_ne_zero _ (mul_ne_zero hc2 hsin)))]
  ring

end P246tRefl

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246t_refl (n r1 r2 m : ℕ) (hn : r1 + 2 * r2 = n) (s : ℂ) (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    (Complex.Gammaℝ (1 - s) ^ r1 * Complex.Gammaℂ (1 - s) ^ r2) /
        (Complex.Gammaℝ s ^ r1 * Complex.Gammaℂ s ^ r2) =
      Complex.exp ((n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) * s) *
          (∏ j ∈ Finset.range m, (s + (j : ℂ))) ^ n /
        (Complex.Gamma (s + (m : ℂ)) ^ n * (2 * Complex.cos ((Real.pi : ℂ) * s / 2)) ^ r1 *
          (2 * Complex.sin ((Real.pi : ℂ) * s)) ^ r2) :=
  P246tRefl.refl n r1 r2 m hn s hs
