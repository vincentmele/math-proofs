/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246x_root`, Prove2Me theorem fea4eeca-84fb-57b5-86e3-126f1dc84592
  https://prove2.me/theorems/fea4eeca-84fb-57b5-86e3-126f1dc84592
Submission d4578901-3446-4348-8f44-9fbac3237f32 by vincentmele,
  submitted 2026-12-30 00:35 UTC, accepted 2026-12-30 00:36 UTC.
Statement by vincentmele, published 2026-12-30 00:32 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 00:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_root`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
Two facts on complex numbers of modulus one. For `‖ζ‖ = 1` with argument `φ ∈ (-π, π]`,
`‖1 + ζ‖ / 2 = cos (φ / 2)`. (i) If `ζ ^ N = 1` and `ζ ≠ 1` then `N φ ∈ 2π ℤ \ {0}`, so `|φ / 2| ≥ π / N` and
`‖1 + ζ‖ / 2 ≤ cos (π / N)`. (ii) If `‖1 + ζ‖ / 2 > cos β` with `0 ≤ β ≤ π / 2` then `|φ / 2| < β`.
-/

open LarsenShiftedCarmichael

namespace P246xRoot

private lemma half_norm (ζ : ℂ) (h : ‖ζ‖ = 1) : ‖1 + ζ‖ / 2 = Real.cos (Complex.arg ζ / 2) := by
  have hζ0 : ζ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hre : ζ.re = Real.cos (Complex.arg ζ) := by rw [Complex.cos_arg hζ0, h, div_one]
  have him : ζ.im = Real.sin (Complex.arg ζ) := by rw [Complex.sin_arg, h, div_one]
  set φ := Complex.arg ζ with hφ
  have hlo : -Real.pi < φ := Complex.neg_pi_lt_arg ζ
  have hhi : φ ≤ Real.pi := Complex.arg_le_pi ζ
  have hc : 0 ≤ Real.cos (φ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcs : Real.cos (φ / 2) ^ 2 = 1 / 2 + Real.cos φ / 2 := by
    rw [Real.cos_sq (φ / 2)]; ring_nf
  have hsq : ‖1 + ζ‖ ^ 2 = (2 * Real.cos (φ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have h2 : ‖1 + ζ‖ = 2 * Real.cos (φ / 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (1 + ζ)), hsq, Real.sqrt_sq (by positivity)]
  rw [h2]; ring

private lemma exp_arg (ζ : ℂ) (h : ‖ζ‖ = 1) : ζ = Complex.exp (Complex.arg ζ * Complex.I) := by
  have := Complex.norm_mul_exp_arg_mul_I ζ
  rw [h, Complex.ofReal_one, one_mul] at this
  exact this.symm

private lemma part1 (ζ : ℂ) (N : ℕ) (hN : 0 < N) (hpow : ζ ^ N = 1) (hne : ζ ≠ 1) :
    ‖1 + ζ‖ / 2 ≤ Real.cos (Real.pi / N) := by
  have hnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow (by omega)
  rw [half_norm ζ hnorm]
  set φ := Complex.arg ζ with hφ
  have hlo : -Real.pi < φ := Complex.neg_pi_lt_arg ζ
  have hhi : φ ≤ Real.pi := Complex.arg_le_pi ζ
  have hζ := exp_arg ζ hnorm
  -- N φ = 2 π j
  have hexp : Complex.exp ((N * φ : ℝ) * Complex.I) = 1 := by
    rw [← hpow, hζ, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp hexp
  have hjr : (N : ℝ) * φ = j * (2 * Real.pi) := by
    have h1 : ((N * φ : ℝ) : ℂ) = (j * (2 * Real.pi) : ℝ) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have := hj
      push_cast at this ⊢
      have h3 : ((N : ℂ) * (φ : ℂ)) * Complex.I = ((j : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by
        rw [this]; ring
      exact mul_right_cancel₀ hI h3
    exact_mod_cast h1
  have hj0 : j ≠ 0 := by
    intro hj0
    rw [hj0, Int.cast_zero, zero_mul] at hjr
    have hφ0 : φ = 0 := by
      rcases mul_eq_zero.mp hjr with h | h
      · exact absurd h (by exact_mod_cast hN.ne')
      · exact h
    have harg0 : Complex.arg ζ = 0 := by rw [← hφ]; exact hφ0
    apply hne
    rw [hζ, harg0]; simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hjabs : (1 : ℝ) ≤ |(j : ℝ)| := by
    have : (1 : ℤ) ≤ |j| := Int.one_le_abs hj0
    exact_mod_cast this
  -- |φ| ≥ 2π / N
  have habs : 2 * Real.pi ≤ (N : ℝ) * |φ| := by
    have : |(N : ℝ) * φ| = |(j : ℝ)| * (2 * Real.pi) := by
      rw [hjr, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [abs_mul, abs_of_pos hNpos] at this
    rw [this]; nlinarith [Real.pi_pos]
  have hlow : Real.pi / N ≤ |φ / 2| := by
    rw [abs_div, abs_two, div_le_div_iff₀ hNpos two_pos]
    linarith
  have hup : |φ / 2| ≤ Real.pi := by
    rw [abs_le]; constructor <;> linarith [Real.pi_pos]
  rw [← Real.cos_abs (φ / 2)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hup hlow

private lemma part2 (ζ : ℂ) (β : ℝ) (hnorm : ‖ζ‖ = 1) (hβ0 : 0 ≤ β) (hβ : β ≤ Real.pi / 2)
    (hlt : Real.cos β < ‖1 + ζ‖ / 2) :
    ∃ φ : ℝ, |φ| < 2 * β ∧ ζ = Complex.exp (φ * Complex.I) := by
  refine ⟨Complex.arg ζ, ?_, exp_arg ζ hnorm⟩
  rw [half_norm ζ hnorm] at hlt
  set φ := Complex.arg ζ with hφ
  have hlo : -Real.pi < φ := Complex.neg_pi_lt_arg ζ
  have hhi : φ ≤ Real.pi := Complex.arg_le_pi ζ
  by_contra hge
  push Not at hge
  have h1 : β ≤ |φ / 2| := by rw [abs_div, abs_two]; linarith
  have h2 : |φ / 2| ≤ Real.pi := by
    rw [abs_le]; constructor <;> linarith [Real.pi_pos]
  have := Real.cos_le_cos_of_nonneg_of_le_pi hβ0 h2 h1
  rw [Real.cos_abs] at this
  linarith

end P246xRoot

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_root :
    (∀ (ζ : ℂ) (N : ℕ), 0 < N → ζ ^ N = 1 → ζ ≠ 1 → ‖1 + ζ‖ / 2 ≤ Real.cos (Real.pi / N)) ∧
    (∀ (ζ : ℂ) (β : ℝ), ‖ζ‖ = 1 → 0 ≤ β → β ≤ Real.pi / 2 → Real.cos β < ‖1 + ζ‖ / 2 →
      ∃ φ : ℝ, |φ| < 2 * β ∧ ζ = Complex.exp (φ * Complex.I)) :=
  ⟨P246xRoot.part1, P246xRoot.part2⟩
