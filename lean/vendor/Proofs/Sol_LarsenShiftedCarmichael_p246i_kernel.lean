/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_kernel`, Prove2Me theorem 599a4ec0-a296-59b2-92fd-2fe877741f5d
  https://prove2.me/theorems/599a4ec0-a296-59b2-92fd-2fe877741f5d
Submission 5b6e0350-e012-4753-9c41-7d61ad3773e9 by vincentmele,
  submitted 2026-12-30 07:36 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 06:10 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_kernel`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246i_contin
import Theorems.Thm_LarsenShiftedCarmichael_p246i_perron
import Theorems.Thm_LarsenShiftedCarmichael_p246i_shift
import Theorems.Thm_LarsenShiftedCarmichael_p246i_growth
import Theorems.Thm_LarsenShiftedCarmichael_p246i_gint
import Theorems.Thm_LarsenShiftedCarmichael_p246i_kbound

/-!
# Landau's kernel: the Riesz mean of the ideal count through the functional equation

`p246i_perron` (order `n`, line `Re s = 2`) writes `Ω(y)` as `(1/2π) ∫ y^{s+n} ζ_K(s) / (s ⋯ (s+n)) dt`.
With `R = (s-1) ζ_K` from `p246i_contin` and the growth bound `p246i_growth`, `p246i_shift` moves the line to
`Re s = -1/4`, picking up `κ y^{n+1}/(n+1)! - R(0) y^n/n!`. On `Re s = -1/4` the functional equation gives
`R(s)/(s-1) = D^{1/2-s} γ(1-s)/γ(s) · ζ_K(1-s)`, and `ζ_K(1-s) = ∑ τ_m m^{s-1}` converges absolutely
(`Re (1-s) = 5/4`). Since `γ(1-s)/(γ(s) s ⋯ (s+n))` is integrable on the line (`p246i_gint`), sum and integral
interchange, and the `m`-th term is `τ_m m^{-n-1} · 2π K(m y)` with Landau's kernel `K`. Taking real parts gives
the expansion with `F = Re K` and `Z₀ = -Re R(0)`; the bounds for `F` are `p246i_kbound`, and `|Z₀| ≤ √D κ`
is in `p246i_contin`.
-/

open Complex MeasureTheory Set NumberField NumberField.InfinitePlace nonZeroDivisors

namespace P246iKernel

variable (K : Type) [Field K] [NumberField K]

/-- The ideals of norm at most `M`, counted by norm. -/
private lemma card_le_eq_sum (M : ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ M} =
      ∑ m ∈ Finset.Icc 1 M, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} := by
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 M = Finset.Ioc 0 M from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (M.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-- The Dirichlet series of `τ` converges absolutely on `Re s > 1`. -/
private lemma summable_tau {c : ℝ} (hc : 1 < c) :
    Summable fun m : ℕ => ‖LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ))
      (c : ℂ) m‖ := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ))
      =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    have ht := (Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
    have hb : ∀ᶠ n : ℕ in Filter.atTop, (Nat.card {I : (Ideal (𝓞 K))⁰ //
        Ideal.absNorm (I : Ideal (𝓞 K)) ≤ ((n : ℕ) : ℝ)} : ℝ) / (n : ℝ) ≤ dedekindZeta_residue K + 1 := by
      have := ht.eventually (Iio_mem_nhds (lt_add_one (dedekindZeta_residue K)))
      filter_upwards [this] with n hn using hn.le
    refine Asymptotics.IsBigO.of_bound (dedekindZeta_residue K + 1) ?_
    filter_upwards [hb, Filter.eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity),
      abs_of_nonneg hn0'.le]
    have he : (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ ((n : ℕ) : ℝ)} : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ) := by
      rw [← Nat.cast_sum, ← card_le_eq_sum]
      congr 1
      exact Nat.card_congr (Equiv.subtypeEquivRight fun I => by
        rw [Nat.cast_le])
    rw [he] at hn
    rwa [div_le_iff₀ hn0'] at hn
  have hs := LSeriesSummable_of_sum_norm_bigO_and_nonneg (s := (c : ℂ)) hO (fun _ => by positivity)
    zero_le_one (by simpa using hc)
  have : Summable (LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ)) (c : ℂ)) := by
    exact hs
  exact this.norm

private lemma aux_div (a z P u : ℂ) (hu : u ≠ 0) : a * z / P = a * (u * z) / (u * P) := by
  rw [mul_left_comm, mul_div_mul_left _ _ hu]

end P246iKernel

open P246iKernel in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_kernel (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) :
    ∃ (Z₀ : ℝ) (F : ℝ → ℝ),
      |Z₀| ≤ Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K ∧
      (∀ w : ℝ, 0 < w → |F w| ≤ ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) *
          |(discr K : ℝ)| ^ (1 + 1 / (2 * (n : ℝ))) * w ^ ((n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ)))) ∧
      (∀ w z : ℝ, 0 < z → z ≤ w →
        |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * F (w + (l : ℝ) * z)| ≤
          ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) * z ^ n * |(discr K : ℝ)| ^ (1 / (2 * (n : ℝ))) *
            w ^ (1 / 2 - 1 / (2 * (n : ℝ)))) ∧
      (∀ y : ℝ, 0 < y →
        Summable (fun m : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m + 1} : ℝ) /
            ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y)) ∧
        ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) *
            (y - (m : ℝ)) ^ n / (n.factorial : ℝ) =
          dedekindZeta_residue K * y ^ (n + 1) / ((n + 1).factorial : ℝ) + Z₀ * y ^ n / (n.factorial : ℝ) +
            ∑' m : ℕ, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m + 1} : ℝ) /
              ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y)) := by
  obtain ⟨R, hRd, hR1, hRz, hFE, hR0, hR0im⟩ := LarsenShiftedCarmichael.p246i_contin K
  obtain ⟨C, hC⟩ := LarsenShiftedCarmichael.p246i_growth K n hn R hRd hRz
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |(discr K : ℝ)| := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; exact abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
  rw [← hD] at hFE
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ → ℂ, ∀ t, S t = ((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I := ⟨_, fun _ => rfl⟩
  have hSre : ∀ t, (S t).re = -1 / 4 := fun t => by rw [hSdef]; simp
  have hSc : Continuous S := by
    rw [show S = fun t : ℝ => ((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I from funext hSdef]; fun_prop
  obtain ⟨Gm, hGm⟩ : ∃ Gm : ℝ → ℂ, ∀ t, Gm t =
      (Complex.Gammaℝ (1 - S t) ^ nrRealPlaces K * Complex.Gammaℂ (1 - S t) ^ nrComplexPlaces K) /
        ((Complex.Gammaℝ (S t) ^ nrRealPlaces K * Complex.Gammaℂ (S t) ^ nrComplexPlaces K) *
          ∏ j ∈ Finset.range (n + 1), (S t + (j : ℂ))) := ⟨_, fun _ => rfl⟩
  have hGi : Integrable Gm := by
    have h := LarsenShiftedCarmichael.p246i_gint K n hn
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [hGm, hSdef]
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ → ℂ, ∀ w : ℝ, Kc w = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (w : ℂ) ^ (S t + (n : ℂ)) * (D : ℂ) ^ ((1 / 2 : ℂ) - S t) * Gm t := ⟨_, fun _ => rfl⟩
  obtain ⟨hb1, hb2⟩ := LarsenShiftedCarmichael.p246i_kbound K n hn hn2 Kc (fun w => by
    rw [hKc w, hD]; simp only [hGm, hSdef])
  refine ⟨-(R 0).re, fun w => (Kc w).re, ?_, hb1, hb2, ?_⟩
  · rw [abs_neg]; exact (abs_re_le_norm _).trans hR0
  intro y hy
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  set τ' : ℕ → ℂ := fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ) with hτ'
  -- the terms of the expansion on the line `Re s = -1/4`
  obtain ⟨Fm, hFm⟩ : ∃ Fm : ℕ → ℝ → ℂ, ∀ m t, Fm m t = (LSeries.term τ' (1 - S t) m *
      ((y : ℂ) ^ (S t + (n : ℂ)) * (D : ℂ) ^ ((1 / 2 : ℂ) - S t))) * Gm t := ⟨_, fun _ _ => rfl⟩
  have hpt : ∀ t : ℝ, (y : ℂ) ^ (((-1 / 4 : ℝ) : ℂ) + (n : ℂ) + (t : ℂ) * I) *
      R (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) / ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I - 1) *
        ∏ j ∈ Finset.range (n + 1), (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I + (j : ℂ))) = ∑' m, Fm m t := by
    intro t
    have hst : ((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I = S t := (hSdef t).symm
    rw [show ((-1 / 4 : ℝ) : ℂ) + (n : ℂ) + (t : ℂ) * I = S t + n by rw [hSdef]; ring, hst]
    have hs0 : S t ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [hSre] at this; norm_num at this
    have hs1 : (S t).re < 1 := by rw [hSre]; norm_num
    have h1s : 1 < (1 - S t).re := by rw [Complex.sub_re, hSre, Complex.one_re]; norm_num
    have hζ : R (1 - S t) / (-S t) = dedekindZeta K (1 - S t) := by
      rw [hRz _ h1s, show 1 - S t - 1 = -S t by ring, mul_div_cancel_left₀ _ (neg_ne_zero.mpr hs0)]
    have hsplit : (y : ℂ) ^ (S t + n) * R (S t) / ((S t - 1) * ∏ j ∈ Finset.range (n + 1), (S t + (j : ℂ))) =
        (y : ℂ) ^ (S t + n) * (R (S t) / (S t - 1)) / ∏ j ∈ Finset.range (n + 1), (S t + (j : ℂ)) := by
      rw [← div_div, mul_div_assoc]
    rw [hsplit, hFE _ hs0 hs1, hζ]
    have hz : dedekindZeta K (1 - S t) = ∑' m, LSeries.term τ' (1 - S t) m := rfl
    have hR' : ∑' m, Fm m t = (∑' m, LSeries.term τ' (1 - S t) m) *
        ((y : ℂ) ^ (S t + n) * (D : ℂ) ^ ((1 / 2 : ℂ) - S t) * Gm t) := by
      rw [← tsum_mul_right]; congr 1; funext m; rw [hFm]; ring
    rw [hz, hR', hGm]
    ring
  -- domination
  have hAcont : ∀ m, Continuous (fun t => LSeries.term τ' (1 - S t) m *
      ((y : ℂ) ^ (S t + (n : ℂ)) * (D : ℂ) ^ ((1 / 2 : ℂ) - S t))) := by
    intro m
    refine Continuous.mul ?_ (Continuous.mul ((hSc.add continuous_const).const_cpow (Or.inl hy0))
      ((continuous_const.sub hSc).const_cpow (Or.inl hD0)))
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [LSeries.term_zero]; exact continuous_const
    · have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      simp only [LSeries.term_of_ne_zero hm.ne']
      exact continuous_const.div ((continuous_const.sub hSc).const_cpow (Or.inl hm'))
        (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hm'))
  have hAnorm : ∀ m t, ‖LSeries.term τ' (1 - S t) m *
      ((y : ℂ) ^ (S t + (n : ℂ)) * (D : ℂ) ^ ((1 / 2 : ℂ) - S t))‖ =
      ‖LSeries.term τ' ((5 / 4 : ℝ) : ℂ) m‖ * (y ^ ((-1 / 4 : ℝ) + n) * D ^ (3 / 4 : ℝ)) := by
    intro m t
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
      Complex.norm_cpow_eq_rpow_re_of_pos hDpos, LSeries.norm_term_eq, LSeries.norm_term_eq]
    have e1 : (1 - S t).re = ((5 / 4 : ℝ) : ℂ).re := by
      rw [Complex.sub_re, hSre, Complex.one_re, Complex.ofReal_re]; norm_num
    have e2 : (S t + (n : ℂ)).re = (-1 / 4 : ℝ) + n := by
      rw [Complex.add_re, hSre, Complex.natCast_re]
    have e3 : ((1 / 2 : ℂ) - S t).re = 3 / 4 := by
      rw [Complex.sub_re, hSre]; norm_num
    rw [e1, e2, e3]
  have hFint : ∀ m, Integrable (Fm m) := fun m =>
    (hGi.bdd_mul (hAcont m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (hAnorm m t).le)).congr
      (Filter.Eventually.of_forall fun t => (hFm m t).symm)
  have hFnorm : ∀ m, ∫ t, ‖Fm m t‖ = (‖LSeries.term τ' ((5 / 4 : ℝ) : ℂ) m‖ *
      (y ^ ((-1 / 4 : ℝ) + n) * D ^ (3 / 4 : ℝ))) * ∫ t, ‖Gm t‖ := by
    intro m
    rw [← integral_const_mul]
    congr 1; funext t; rw [hFm, norm_mul, hAnorm]
  have hFsum : Summable fun m => ∫ t, ‖Fm m t‖ := by
    have hs := ((summable_tau K (by norm_num : (1 : ℝ) < 5 / 4)).mul_right
      (y ^ ((-1 / 4 : ℝ) + n) * D ^ (3 / 4 : ℝ))).mul_right (∫ t, ‖Gm t‖)
    exact hs.congr fun m => (hFnorm m).symm
  -- each integral
  have hFmI : ∀ m : ℕ, ∫ t, Fm m t = if m = 0 then 0 else
      τ' m / (m : ℂ) ^ (n + 1) * (((2 * Real.pi : ℝ) : ℂ) * Kc ((m : ℝ) * y)) := by
    intro m
    split_ifs with hm
    · subst hm; simp [hFm, LSeries.term_zero]
    · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hpt2 : ∀ t, Fm m t = τ' m / (m : ℂ) ^ (n + 1) *
          ((((m : ℝ) * y : ℝ) : ℂ) ^ (S t + (n : ℂ)) * (D : ℂ) ^ ((1 / 2 : ℂ) - S t) * Gm t) := by
        intro t
        rw [hFm, LSeries.term_of_ne_zero hm, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hmpos.le hy.le, Complex.ofReal_natCast]
        have hc : (m : ℂ) ^ (S t + (n : ℂ)) = ((m : ℂ) ^ (1 - S t))⁻¹ * (m : ℂ) ^ (n + 1) := by
          rw [show S t + (n : ℂ) = -(1 - S t) + ((n + 1 : ℕ) : ℂ) by push_cast; ring,
            Complex.cpow_add _ _ hm', Complex.cpow_neg, Complex.cpow_natCast]
        rw [hc]
        have hP : (m : ℂ) ^ (1 - S t) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hm')
        have hQ : (m : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hm'
        field_simp
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt2), integral_const_mul, hKc]
      congr 1
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel (by positivity), Complex.ofReal_one,
        one_mul]
  -- Perron, then the shift
  have hP := LarsenShiftedCarmichael.p246i_perron K n (by omega) 2 (by norm_num) y hy
  have e2 : (∫ t : ℝ, (y : ℂ) ^ (((2 : ℝ) : ℂ) + (n : ℂ) + (t : ℂ) * I) *
      dedekindZeta K (((2 : ℝ) : ℂ) + (t : ℂ) * I) /
        ∏ j ∈ Finset.range (n + 1), (((2 : ℝ) : ℂ) + (t : ℂ) * I + (j : ℂ))) =
      ∫ t : ℝ, (y : ℂ) ^ ((2 : ℂ) + (n : ℂ) + (t : ℂ) * I) * R (2 + (t : ℂ) * I) /
        ((2 + (t : ℂ) * I - 1) * ∏ j ∈ Finset.range (n + 1), (2 + (t : ℂ) * I + (j : ℂ))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Complex.ofReal_ofNat]
    have hre : 1 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
    have hne : (2 : ℂ) + (t : ℂ) * I - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [hRz _ hre]
    exact aux_div _ _ _ _ hne
  have hSh := LarsenShiftedCarmichael.p246i_shift n R hRd (-1 / 4) (by norm_num) (by norm_num) C
    ((n : ℝ) + 3 / 4) (by linarith) hC y hy
  have hcl : (∫ t : ℝ, (y : ℂ) ^ (((-1 / 4 : ℝ) : ℂ) + (n : ℂ) + (t : ℂ) * I) *
      R (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) / ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I - 1) *
        ∏ j ∈ Finset.range (n + 1), (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I + (j : ℂ)))) =
      ∑' m, ∫ t, Fm m t := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_tsum_of_summable_integral_norm hFint hFsum]
  rw [e2, hSh, hcl] at hP
  -- the series, re-indexed from `m + 1`
  have hsumF : Summable fun m => ∫ t, Fm m t :=
    Summable.of_norm_bounded hFsum (fun m => norm_integral_le_integral_norm _)
  obtain ⟨cs, hcs⟩ : ∃ cs : ℕ → ℂ, ∀ m, cs m =
      (((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m + 1} : ℝ) / ((m : ℝ) + 1) ^ (n + 1) : ℝ) : ℂ) *
        Kc (((m : ℝ) + 1) * y) := ⟨_, fun _ => rfl⟩
  have hFcs : ∀ m, ∫ t, Fm (m + 1) t = ((2 * Real.pi : ℝ) : ℂ) * cs m := by
    intro m
    rw [hFmI, if_neg (Nat.succ_ne_zero m), hcs]
    simp only [hτ']
    push_cast
    ring
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hsc : Summable cs := by
    have h1 := ((summable_nat_add_iff 1).mpr hsumF).mul_left (((2 * Real.pi : ℝ) : ℂ))⁻¹
    refine h1.congr fun m => ?_
    rw [hFcs, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  have htsum : ∑' m, ∫ t, Fm m t = ((2 * Real.pi : ℝ) : ℂ) * ∑' m, cs m := by
    rw [hsumF.tsum_eq_zero_add, hFmI 0, if_pos rfl, zero_add, ← tsum_mul_left]
    exact tsum_congr hFcs
  rw [htsum] at hP
  -- real parts
  have hR0r : R 0 = (((R 0).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hR0im])
  have hcre : ∀ m, (cs m).re = (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m + 1} : ℝ) /
      ((m : ℝ) + 1) ^ (n + 1) * (Kc (((m : ℝ) + 1) * y)).re := fun m => by
    rw [hcs, Complex.re_ofReal_mul]
  refine ⟨(Complex.hasSum_re hsc.hasSum).summable.congr hcre, ?_⟩
  have hmain : ((∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) *
      (y - (m : ℝ)) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) =
      (((dedekindZeta_residue K * y ^ (n + 1) / ((n + 1).factorial : ℝ) -
        (R 0).re * y ^ n / (n.factorial : ℝ) : ℝ)) : ℂ) + ∑' m, cs m := by
    rw [hP, hR1]
    conv_lhs => rw [hR0r]
    push_cast
    field_simp
  have hre := congrArg Complex.re hmain
  rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.re_tsum hsc] at hre
  rw [hre, tsum_congr hcre]
  ring
