/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_koscmu`, Prove2Me theorem 04cf810d-5c34-5cab-95a2-2a5029eeb481
  https://prove2.me/theorems/04cf810d-5c34-5cab-95a2-2a5029eeb481
Submission 011883e2-1143-42b6-9e4a-95b814403381 by vincentmele,
  submitted 2026-12-30 09:23 UTC, accepted 2026-12-30 10:58 UTC.
Statement by vincentmele, published 2026-12-30 08:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 10:58 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_koscmu`;
  15 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246i_vdc
import Theorems.Thm_LarsenShiftedCarmichael_p246i_stirmu
import Theorems.Thm_LarsenShiftedCarmichael_p246i_gsmallmu

/-!
# Uniform bound for the oscillatory gamma integral on `Re s = μ = -1/2 - 1/(2n)`

With `k(t)` the kernel at `σ + it`, `t₁ = 4(n+1)²`, `a = (n+1)^{4(n+1)}`, `b = M = (n+1)^{6(n+1)}`:
* `|t| ≤ t₁`: `|k| ≤ M` (`p246i_gsmallmu`), so this part contributes at most `2 t₁ M`;
* `t ≥ t₁`: `e^{iλt} k(t) = e^{iΦ(t)} h(t)` with `Φ(t) = (λ + n log 2π) t - n (t log t - t)`,
  `h(t) = k(t) e^{i n (t log(t/2π) - t)}`, `|h| ≤ a t^{-1/2}`, `|h'| = |k' + i n log(t/2π) k| ≤ b t^{-3/2}`
  (`p246i_stirmu`), so `p246i_vdc` bounds this part by `1000 (a + b)`;
* `t ≤ -t₁`: `k(-t) = conj k(t)`, so this part is the conjugate of the previous one.
Finally `2 t₁ M + 2000 (a + b) ≤ (n+1)^{12(n+1)}`.
-/

open Complex MeasureTheory Set Filter Topology NumberField NumberField.InfinitePlace ComplexConjugate

namespace P246iKosc

private lemma GR_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have hπ : ((Real.pi : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  congr 1
  · rw [show -conj s / 2 = conj (-s / 2) by simp [map_div₀, map_ofNat], Complex.cpow_conj _ _ hπ, Complex.conj_ofReal]
  · congr 1; simp [map_div₀, map_ofNat]

private lemma GC_conj (s : ℂ) : Gammaℂ (conj s) = conj (Gammaℂ s) := by
  have h2π : ((2 * Real.pi : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne
  rw [Gammaℂ_def, Gammaℂ_def, map_mul, map_mul, ← Complex.Gamma_conj]
  congr 1
  congr 1
  · exact (map_ofNat (starRingEnd ℂ) 2).symm
  · have e : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [e, show -conj s = conj (-s) by simp, Complex.cpow_conj _ _ h2π, Complex.conj_ofReal]

/-- The kernel. -/
private noncomputable def Kf (K : Type) [Field K] [NumberField K] (n : ℕ) (s : ℂ) : ℂ :=
  (Gammaℝ (1 - s) ^ nrRealPlaces K * Gammaℂ (1 - s) ^ nrComplexPlaces K) /
    ((Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))

private lemma Kf_conj (K : Type) [Field K] [NumberField K] (n : ℕ) (s : ℂ) : Kf K n (conj s) = conj (Kf K n s) := by
  unfold Kf
  simp only [map_div₀, map_mul, map_pow, map_prod, map_add, map_natCast, ← GR_conj, ← GC_conj, map_sub, map_one]

private lemma intervalIntegral_conj {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, conj (f x) = conj (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, integral_conj]

/-- `2 t₁ M + 2000 (a + b) ≤ N^{12N}` for `N = n + 1 ≥ 3`. -/
private lemma const_ok (N : ℝ) (hN : 3 ≤ N) :
    2 * (4 * N ^ 2) * N ^ (6 * N) + 1000 * (N ^ (4 * N) + N ^ (6 * N)) +
      1000 * (N ^ (4 * N) + N ^ (6 * N)) ≤ N ^ (12 * N) := by
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have h46 : N ^ (4 * N) ≤ N ^ (6 * N) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h18 : N ^ (18 : ℝ) ≤ N ^ (6 * N) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h18' : N ^ (18 : ℝ) = N ^ (18 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  have hbig : 8 * N ^ 2 + 4000 ≤ N ^ (18 : ℕ) := by
    have h3 : (3 : ℝ) ^ 16 ≤ N ^ 16 := pow_le_pow_left₀ (by norm_num) hN 16
    have h9 : (9 : ℝ) ≤ N ^ 2 := by nlinarith
    calc 8 * N ^ 2 + 4000 ≤ 3 ^ 16 * N ^ 2 := by nlinarith
      _ ≤ N ^ 16 * N ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = N ^ (18 : ℕ) := by ring
  have h6 : 0 ≤ N ^ (6 * N) := Real.rpow_nonneg (by linarith) _
  have h12 : N ^ (12 * N) = N ^ (6 * N) * N ^ (6 * N) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  rw [h12]
  have hge : 8 * N ^ 2 + 4000 ≤ N ^ (6 * N) := by rw [← h18'] at hbig; linarith
  nlinarith [mul_le_mul_of_nonneg_left hge h6, mul_le_mul_of_nonneg_left h46 (by norm_num : (0:ℝ) ≤ 2000)]

/-- A complex number with real part in `(-1, 0)` is not a pole of `Γ`. -/
private lemma not_pole {w : ℂ} (h0 : w.re < 0) (h1 : -1 < w.re) : ∀ m : ℕ, w ≠ -m := by
  intro m hm
  have := congrArg Complex.re hm
  simp at this
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp at this; linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    linarith

private lemma two_pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')

private lemma GR_ne_strip {s : ℂ} (h0 : s.re < 0) (h1 : -1 < s.re) : Gammaℝ s ≠ 0 := by
  rw [Gammaℝ_def]
  refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_pos.ne'))) ?_
  exact Complex.Gamma_ne_zero (not_pole (by simp; linarith) (by simp; linarith))

private lemma GC_ne_strip {s : ℂ} (h0 : s.re < 0) (h1 : -1 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl two_pi_ne)))
    (Complex.Gamma_ne_zero (not_pole h0 h1))

private lemma GC_ne_pos {s : ℂ} (h : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl two_pi_ne)))
    (Complex.Gamma_ne_zero_of_re_pos h)

private lemma prod_ne_strip (n : ℕ) {s : ℂ} (h0 : s.re < 0) (h1 : -1 < s.re) :
    ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j _ h
  have := congrArg Complex.re h
  simp at this
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; simp at this; linarith
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith

/-- Differentiability of `s ↦ Γf (f s)` for a gamma factor with entire inverse, where it does not vanish. -/
private lemma gdiff {Γf : ℂ → ℂ} (hd : Differentiable ℂ (fun s => (Γf s)⁻¹)) {f : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f s) (hne : Γf (f s) ≠ 0) : DifferentiableAt ℂ (fun s => Γf (f s)) s := by
  have := ((hd (f s)).comp s hf).inv (inv_ne_zero hne)
  exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp)

private lemma Kf_diffAt (K : Type) [Field K] [NumberField K] (n : ℕ) {s : ℂ} (h0 : s.re < 0) (h1 : -1 < s.re) :
    DifferentiableAt ℂ (Kf K n) s := by
  have h1s : 0 < (1 - s).re := by simp; linarith
  have hnum : DifferentiableAt ℂ (fun s : ℂ => Gammaℝ (1 - s) ^ nrRealPlaces K *
      Gammaℂ (1 - s) ^ nrComplexPlaces K) s :=
    ((gdiff differentiable_Gammaℝ_inv (f := fun s => 1 - s) (by fun_prop)
        (Gammaℝ_ne_zero_of_re_pos h1s)).pow _).mul
      ((gdiff differentiable_Gammaℂ_inv (f := fun s => 1 - s) (by fun_prop) (GC_ne_pos h1s)).pow _)
  have hden : DifferentiableAt ℂ (fun s : ℂ => (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) *
      ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) s :=
    (((gdiff differentiable_Gammaℝ_inv (f := id) differentiableAt_id (GR_ne_strip h0 h1)).pow _).mul
      ((gdiff differentiable_Gammaℂ_inv (f := id) differentiableAt_id (GC_ne_strip h0 h1)).pow _)).mul
      (by fun_prop)
  exact hnum.div hden (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (GR_ne_strip h0 h1))
    (pow_ne_zero _ (GC_ne_strip h0 h1))) (prod_ne_strip n h0 h1))


private lemma norm_cexp_line (lam t : ℝ) : ‖Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
  rw [show (lam : ℂ) * (t : ℂ) * Complex.I = ((lam * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

end P246iKosc

open P246iKosc in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_koscmu (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (lam T : ℝ) :
    ‖∫ t in (-T)..T, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) *
        ((Complex.Gammaℝ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))‖ ≤
      ((n : ℝ) + 1) ^ (12 * ((n : ℝ) + 1)) := by
  -- reduce to `T ≥ 0`
  wlog hT : 0 ≤ T generalizing T
  · have h := this (-T) (by linarith)
    rw [neg_neg, intervalIntegral.integral_symm] at h
    rwa [norm_neg] at h
  set N : ℝ := (n : ℝ) + 1 with hNdef
  have hN : 3 ≤ N := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
                        linarith
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℂ, ∀ t : ℝ, k t = Kf K n (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := ⟨_, fun _ => rfl⟩
  have hkS := LarsenShiftedCarmichael.p246i_stirmu K n hn hn2 k (fun t => by rw [hk]; rfl)
  obtain ⟨hcont, hst⟩ := hkS
  have hsm : ∀ t : ℝ, |t| ≤ 4 * N ^ 2 → ‖k t‖ ≤ N ^ (6 * N) := fun t ht => by
    rw [hk]; exact LarsenShiftedCarmichael.p246i_gsmallmu K n hn hn2 t ht
  have hkneg : ∀ t : ℝ, k (-t) = conj (k t) := by
    intro t
    rw [hk, hk, ← Kf_conj]
    congr 1
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hgoal : ∀ t : ℝ, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) *
      Kf K n (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) = Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t :=
    fun t => by rw [hk]
  -- continuity of the kernel on the line
  have hkc : Continuous k := by
    have hre : ∀ t : ℝ, (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = -1 / 2 - 1 / (2 * (n : ℝ)) :=
      fun t => by simp
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hinv : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hinv0 : 0 < 1 / (2 * (n : ℝ)) := by positivity
    rw [show k = fun t : ℝ => Kf K n (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) from funext hk]
    exact continuous_iff_continuousAt.2 fun t => (Kf_diffAt K n (by rw [hre]; linarith) (by rw [hre]; linarith)).continuousAt.comp
      (by fun_prop : Continuous fun t : ℝ => ((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I).continuousAt
  set t₁ : ℝ := 4 * N ^ 2 with ht₁
  have ht₁1 : 1 ≤ t₁ := by rw [ht₁]; nlinarith
  have hfc : Continuous fun t : ℝ => Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t := by
    exact (by fun_prop : Continuous fun t : ℝ => Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I)).mul hkc
  have hM0 : 0 ≤ N ^ (6 * N) := Real.rpow_nonneg (by linarith) _
  have ha0 : 0 ≤ N ^ (4 * N) := Real.rpow_nonneg (by linarith) _
  show ‖∫ t in (-T)..T, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * Kf K n (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ _
  rw [intervalIntegral.integral_congr (fun t _ => hgoal t)]
  have hconst := const_ok N hN
  by_cases hTs : T ≤ t₁
  · have hb : ∀ t ∈ Set.uIoc (-T) T, ‖Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t‖ ≤ N ^ (6 * N) := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [norm_mul, norm_cexp_line, one_mul]
      exact hsm t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    rw [show |T - -T| = 2 * T by rw [abs_of_nonneg (by linarith)]; ring]
    have h1 : 2 * T * N ^ (6 * N) ≤ 2 * (4 * N ^ 2) * N ^ (6 * N) :=
      mul_le_mul_of_nonneg_right (by linarith) hM0
    have h2 : 0 ≤ 1000 * (N ^ (4 * N) + N ^ (6 * N)) := by positivity
    linarith
  push Not at hTs
  -- the piece `[t₁, T]` through `p246i_vdc`
  obtain ⟨lam', hlam'⟩ : ∃ l : ℝ, l = lam + (n : ℝ) * Real.log (2 * Real.pi) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ t, ψ t = (n : ℝ) * (t * Real.log (t / (2 * Real.pi)) - t) := ⟨_, fun _ => rfl⟩
  obtain ⟨hf, hhf⟩ : ∃ hf : ℝ → ℂ, ∀ t, hf t = k t * Complex.exp ((ψ t : ℂ) * Complex.I) := ⟨_, fun _ => rfl⟩
  obtain ⟨hf', hhf'⟩ : ∃ hf' : ℝ → ℂ, ∀ t, hf' t = (deriv k t + Complex.I * (n : ℂ) *
      ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * k t) * Complex.exp ((ψ t : ℂ) * Complex.I) := ⟨_, fun _ => rfl⟩
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hψd : ∀ t : ℝ, 0 < t → HasDerivAt ψ ((n : ℝ) * Real.log (t / (2 * Real.pi))) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => Real.log (t / (2 * Real.pi))) (1 / t) t := by
      have := ((hasDerivAt_id' t).div_const (2 * Real.pi)).log (ne_of_gt (by positivity))
      convert this using 1; field_simp
    have h2 := (((hasDerivAt_id' t).mul hl).sub (hasDerivAt_id' t)).const_mul (n : ℝ)
    rw [show ψ = fun t => (n : ℝ) * (t * Real.log (t / (2 * Real.pi)) - t) from funext hψ]
    have ht0 : t ≠ 0 := ht.ne'
    refine h2.congr_deriv ?_
    rw [mul_one_div_cancel ht0]; ring
  have hpt : ∀ t : ℝ, 0 < t → Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t =
      Complex.exp ((((lam' * t - (n : ℝ) * (t * Real.log t - t)) : ℝ) : ℂ) * Complex.I) * hf t := by
    intro t ht
    rw [hhf, hψ]
    have e : Complex.exp ((((lam' * t - (n : ℝ) * (t * Real.log t - t)) : ℝ) : ℂ) * Complex.I) *
        (k t * Complex.exp ((((n : ℝ) * (t * Real.log (t / (2 * Real.pi)) - t) : ℝ) : ℂ) * Complex.I)) =
        k t * Complex.exp ((((lam' * t - (n : ℝ) * (t * Real.log t - t)) : ℝ) : ℂ) * Complex.I +
          (((n : ℝ) * (t * Real.log (t / (2 * Real.pi)) - t) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_add]; ring
    rw [e, mul_comm (Complex.exp _) (k t)]
    congr 2
    rw [Real.log_div ht.ne' h2π.ne', hlam']; push_cast; ring
  have hvdc := LarsenShiftedCarmichael.p246i_vdc n (by omega) lam' (N ^ (4 * N)) (N ^ (6 * N)) t₁ T ht₁1 hTs.le hf hf'
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have hkd := (hst t ht.1).1
      have hcd : HasDerivAt (fun t => Complex.exp ((ψ t : ℂ) * Complex.I))
          (Complex.exp ((ψ t : ℂ) * Complex.I) * (((n : ℝ) * Real.log (t / (2 * Real.pi)) : ℝ) * Complex.I)) t :=
        (((hψd t ht0).ofReal_comp).mul_const Complex.I).cexp
      rw [show hf = fun t => k t * Complex.exp ((ψ t : ℂ) * Complex.I) from funext hhf]
      refine (hkd.mul hcd).congr_deriv ?_
      rw [hhf']; push_cast; ring)
    (by
      rw [show hf' = fun t => (deriv k t + Complex.I * (n : ℂ) * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * k t) *
        Complex.exp ((ψ t : ℂ) * Complex.I) from funext hhf']
      refine ContinuousOn.mul (ContinuousOn.add (hcont.mono (fun t ht => Set.mem_Ici.mpr ht.1)) ?_) ?_
      · refine (continuousOn_const.mul ?_).mul hkc.continuousOn
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine (Real.continuousOn_log.comp (continuousOn_id.div_const _) ?_)
        intro t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, id]
        have : 0 < t := by linarith [ht.1]
        positivity
      · refine (Complex.continuous_exp.comp_continuousOn ?_)
        refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const
        intro t ht
        exact (hψd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [hhf, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact (hst t ht.1).2.1)
    (fun t ht => by
      rw [hhf', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact (hst t ht.1).2.2)
  have hR : ‖∫ t in t₁..T, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t‖ ≤
      1000 * (N ^ (4 * N) + N ^ (6 * N)) := by
    rw [intervalIntegral.integral_congr (fun t ht => hpt t (by
      rw [Set.uIcc_of_le hTs.le] at ht; linarith [ht.1]))]
    exact hvdc
  -- the piece `[-T, -t₁]` by conjugation
  have hL : ‖∫ t in (-T)..(-t₁), Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t‖ ≤
      1000 * (N ^ (4 * N) + N ^ (6 * N)) := by
    have hneg := intervalIntegral.integral_comp_neg (a := t₁) (b := T)
      (fun t : ℝ => Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t)
    rw [← hneg]
    have hc : ∀ t : ℝ, Complex.exp ((lam : ℂ) * ((-t : ℝ) : ℂ) * Complex.I) * k (-t) =
        conj (Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t) := by
      intro t
      rw [map_mul, hkneg, ← Complex.exp_conj]
      congr 2
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    simp only [hc]
    rw [intervalIntegral_conj hTs.le, Complex.norm_conj]
    exact hR
  -- the middle piece
  have hMid : ‖∫ t in (-t₁)..t₁, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t‖ ≤ 2 * (4 * N ^ 2) * N ^ (6 * N) := by
    have hb : ∀ t ∈ Set.uIoc (-t₁) t₁, ‖Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t‖ ≤ N ^ (6 * N) := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [norm_mul, norm_cexp_line, one_mul]
      exact hsm t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    rw [show |t₁ - -t₁| = 2 * t₁ by rw [abs_of_nonneg (by linarith)]; ring, ht₁]; ring
  have hsplit : ∫ t in (-T)..T, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t =
      (∫ t in (-T)..(-t₁), Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t) +
      (∫ t in (-t₁)..t₁, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t) +
      ∫ t in t₁..T, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
  rw [hsplit]
  calc _ ≤ ‖∫ t in (-T)..(-t₁), Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t‖ +
        ‖∫ t in (-t₁)..t₁, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t‖ +
        ‖∫ t in t₁..T, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) * k t‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 1000 * (N ^ (4 * N) + N ^ (6 * N)) + 2 * (4 * N ^ 2) * N ^ (6 * N) + 1000 * (N ^ (4 * N) + N ^ (6 * N)) :=
        add_le_add (add_le_add hL hMid) hR
    _ ≤ _ := by linarith
