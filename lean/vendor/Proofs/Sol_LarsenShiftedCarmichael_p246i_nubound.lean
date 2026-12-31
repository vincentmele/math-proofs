/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_nubound`, Prove2Me theorem 8f55d354-ba48-5580-a2ca-c103ee94085b
  https://prove2.me/theorems/8f55d354-ba48-5580-a2ca-c103ee94085b
Submission c5f5ec82-8aa0-4eee-90d2-46671357f122 by vincentmele,
  submitted 2026-12-30 08:43 UTC, accepted 2026-12-30 08:44 UTC.
Statement by vincentmele, published 2026-12-30 08:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 08:44 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_nubound`;
  14 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

/-!
# Bound for the truncated integral of the `n`-th difference on `Re s = ν = 1/2 - 1/(2n)`

With `f_b(u) = u^b` (for `u ≥ w`), the forward difference satisfies `Δ_z f_b(v) = ∫_0^z b f_{b-1}(v+x) dx`
(fundamental theorem of calculus), so by induction
`Δ_z^k f_b(u) = (∏_{j<k} (b - j)) J_k(b - k, u)` with `J_0(a, u) = u^a`, `J_{k+1}(a, u) = ∫_0^z J_k(a, u+x) dx`.
For `b = s + n` this gives `Ξ(s) = (s+n)⋯(s+1) J_n(s, w)`, and `(s+1)⋯(s+n) G(s) = H(s)`.
Then, by induction on `k` with one exchange of interval integrals per step,
`|∫_{-T}^{T} J_k(s, u) D^{1/2-s} H(s) dt| ≤ A z^k (u + kz)^ν D^{1/2-ν}`; the case `k = 0` is the hypothesis with
`λ = log(u/D)`.
-/

open Complex MeasureTheory Set Filter Topology NumberField NumberField.InfinitePlace

namespace P246iNubound

/-- `u ↦ (max u w)^b`, equal to `u^b` for `u ≥ w`. -/
private noncomputable def fp (w : ℝ) (b : ℂ) (u : ℝ) : ℂ := ((max u w : ℝ) : ℂ) ^ b

/-- Iterated averages over `[0, z]`. -/
private noncomputable def J (w z : ℝ) : ℕ → ℂ → ℝ → ℂ
  | 0, a, u => fp w a u
  | k + 1, a, u => ∫ x in (0 : ℝ)..z, J w z k a (u + x)

private lemma fp_of_le {w : ℝ} (b : ℂ) {u : ℝ} (h : w ≤ u) : fp w b u = (u : ℂ) ^ b := by
  simp [fp, max_eq_left h]

private lemma fp_cont {w : ℝ} (hw : 0 < w) (b : ℂ) : Continuous (fp w b) := by
  unfold fp
  exact (continuous_ofReal.comp (continuous_id.max continuous_const)).cpow continuous_const
    (fun u => Complex.ofReal_mem_slitPlane.2 (lt_of_lt_of_le hw (le_max_right _ _)))

private lemma J_cont {w : ℝ} (hw : 0 < w) (z : ℝ) {S : ℝ → ℂ} (hS : Continuous S) :
    ∀ k : ℕ, Continuous (fun p : ℝ × ℝ => J w z k (S p.1) p.2)
  | 0 => by
    show Continuous fun p : ℝ × ℝ => ((max p.2 w : ℝ) : ℂ) ^ (S p.1)
    exact (continuous_ofReal.comp (continuous_snd.max continuous_const)).cpow (hS.comp continuous_fst)
      (fun p => Complex.ofReal_mem_slitPlane.2 (lt_of_lt_of_le hw (le_max_right _ _)))
  | k + 1 => by
    show Continuous fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..z, J w z k (S p.1) (p.2 + x)
    have h := J_cont hw z hS k
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (x : ℝ) => J w z k (S p.1) (p.2 + x)) ?_ 0 z
    exact h.comp (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd))

/-- Iterated differences only see `[u, ∞)`. -/
private lemma iter_congr {w z : ℝ} (hz : 0 ≤ z) {F G : ℝ → ℂ} (h : ∀ v, w ≤ v → F v = G v) (k : ℕ) {u : ℝ}
    (hu : w ≤ u) : (fwdDiff z)^[k] F u = (fwdDiff z)^[k] G u := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h]
  rw [nsmul_eq_mul]
  have : (0 : ℝ) ≤ (l : ℝ) * z := mul_nonneg (Nat.cast_nonneg l) hz
  linarith

/-- Iterated differences commute with averaging over `[0, z]`. -/
private lemma iter_integral {z : ℝ} {φ : ℝ → ℂ} (hφ : Continuous φ) (k : ℕ) (u : ℝ) :
    (fwdDiff z)^[k] (fun v => ∫ x in (0 : ℝ)..z, φ (v + x)) u =
      ∫ x in (0 : ℝ)..z, (fwdDiff z)^[k] φ (u + x) := by
  simp_rw [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul]
  rw [intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x
    rw [add_right_comm]
  · intro l _
    exact (continuous_const.mul (hφ.comp ((continuous_const.add continuous_id).add continuous_const))).intervalIntegrable _ _

private lemma ftc {w : ℝ} (hw : 0 < w) {z : ℝ} (hz : 0 ≤ z) (b : ℂ) {v : ℝ} (hv : w ≤ v) :
    fwdDiff z (fp w b) v = ∫ x in (0 : ℝ)..z, b * fp w (b - 1) (v + x) := by
  rw [intervalIntegral.integral_comp_add_left (fun y => b * fp w (b - 1) y) v, add_zero]
  show fp w b (v + z) - fp w b v = _
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by linarith) (fp_cont hw b).continuousOn
  · intro y hy
    have hy0 : w < y := lt_of_le_of_lt hv hy.1
    have hev : fp w b =ᶠ[𝓝 y] fun y : ℝ => (y : ℂ) ^ b := by
      filter_upwards [Ioi_mem_nhds hy0] with y' hy' using fp_of_le b (le_of_lt hy')
    have hval : b * fp w (b - 1) y = b * (y : ℂ) ^ (b - 1) := by rw [fp_of_le _ hy0.le]
    rw [hval]
    rcases eq_or_ne b 0 with hb | hb
    · subst hb
      have hc : (fun y : ℝ => (y : ℂ) ^ (0 : ℂ)) = fun _ => 1 := by funext; simp
      rw [hc] at hev
      simpa using ((hasDerivAt_const y (1 : ℂ)).congr_of_eventuallyEq hev).hasDerivWithinAt
    · exact ((hasDerivAt_ofReal_cpow_const (by linarith) hb).congr_of_eventuallyEq hev).hasDerivWithinAt
  · exact (continuous_const.mul (fp_cont hw (b - 1))).intervalIntegrable _ _

/-- `Δ_z^k f_b(u) = (∏_{j<k} (b - j)) J_k(b - k, u)` for `u ≥ w`. -/
private lemma rep {w : ℝ} (hw : 0 < w) {z : ℝ} (hz : 0 ≤ z) :
    ∀ (k : ℕ) (b : ℂ) (u : ℝ), w ≤ u →
      (fwdDiff z)^[k] (fp w b) u = (∏ j ∈ Finset.range k, (b - (j : ℂ))) * J w z k (b - (k : ℂ)) u := by
  intro k
  induction k with
  | zero => intro b u _; simp [J]
  | succ k ih =>
    intro b u hu
    rw [Function.iterate_succ_apply]
    rw [iter_congr hz (G := fun v => ∫ x in (0 : ℝ)..z, b * fp w (b - 1) (v + x))
      (fun v hv => ftc hw hz b hv) k hu]
    rw [iter_integral (φ := fun y => b * fp w (b - 1) y) (continuous_const.mul (fp_cont hw _)) k u]
    have hsm : (fun y => b * fp w (b - 1) y) = b • fp w (b - 1) := by funext y; simp
    rw [hsm, fwdDiff_iter_const_smul]
    have hx : ∀ x ∈ Set.uIcc (0 : ℝ) z, (b • (fwdDiff z)^[k] (fp w (b - 1))) (u + x) =
        b * ((∏ j ∈ Finset.range k, (b - 1 - (j : ℂ))) * J w z k (b - 1 - (k : ℂ)) (u + x)) := by
      intro x hx
      rw [Set.uIcc_of_le hz] at hx
      rw [Pi.smul_apply, smul_eq_mul, ih (b - 1) (u + x) (by linarith [hx.1])]
    rw [intervalIntegral.integral_congr hx, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hJ : J w z (k + 1) (b - ((k + 1 : ℕ) : ℂ)) u = ∫ x in (0 : ℝ)..z, J w z k (b - 1 - (k : ℂ)) (u + x) := by
      show (∫ x in (0 : ℝ)..z, J w z k (b - ((k + 1 : ℕ) : ℂ)) (u + x)) = _
      congr 2; push_cast; ring
    rw [hJ, Finset.prod_range_succ']
    have hp : ∏ j ∈ Finset.range k, (b - ((j + 1 : ℕ) : ℂ)) = ∏ j ∈ Finset.range k, (b - 1 - (j : ℂ)) :=
      Finset.prod_congr rfl fun j _ => by push_cast; ring
    rw [hp]; push_cast; ring

private lemma prod_rev (s : ℂ) : ∀ m : ℕ, ∏ j ∈ Finset.range m, (s + (m : ℂ) - (j : ℂ)) =
    ∏ j ∈ Finset.range m, (s + ((j : ℂ) + 1))
  | 0 => by simp
  | m + 1 => by
    rw [Finset.prod_range_succ', Finset.prod_range_succ]
    have h := prod_rev s m
    have e : ∏ j ∈ Finset.range m, (s + ((m + 1 : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ)) =
        ∏ j ∈ Finset.range m, (s + (m : ℂ) - (j : ℂ)) :=
      Finset.prod_congr rfl fun j _ => by push_cast; ring
    rw [e, h]; push_cast; ring

/-- `cexp`-form of the cpow factors on `Re s = ν`. -/
private lemma cpow_line {u D ν t : ℝ} (hu : 0 < u) (hD : 0 < D) :
    (u : ℂ) ^ ((ν : ℂ) + (t : ℂ) * I) * (D : ℂ) ^ ((1 / 2 : ℂ) - ((ν : ℂ) + (t : ℂ) * I)) =
      ((u ^ ν * D ^ (1 / 2 - ν) : ℝ) : ℂ) * Complex.exp (((Real.log u - Real.log D : ℝ) : ℂ) * (t : ℂ) * I) := by
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [Complex.cpow_add _ _ hu0, show (1 / 2 : ℂ) - ((ν : ℂ) + (t : ℂ) * I) = ((1 / 2 - ν : ℝ) : ℂ) + -((t : ℂ) * I)
    by push_cast; ring, Complex.cpow_add _ _ hD0, Complex.cpow_def_of_ne_zero hu0 ((t : ℂ) * I),
    Complex.cpow_def_of_ne_zero hD0 (-((t : ℂ) * I)), ← Complex.ofReal_log hu.le, ← Complex.ofReal_log hD.le,
    Complex.ofReal_mul, Complex.ofReal_cpow hu.le, Complex.ofReal_cpow hD.le]
  have e3 : Complex.exp (((Real.log u : ℝ) : ℂ) * ((t : ℂ) * I)) *
      Complex.exp (((Real.log D : ℝ) : ℂ) * (-((t : ℂ) * I))) =
      Complex.exp (((Real.log u - Real.log D : ℝ) : ℂ) * (t : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← e3]; ring

private lemma GR_ne_pos {s : ℂ} (h : 0 < s.re) : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h

private lemma GC_ne_pos {s : ℂ} (h : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  have h2π0 : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2π0)))
    (Complex.Gamma_ne_zero_of_re_pos h)

private lemma cont_of_inv {Γf : ℂ → ℂ} (hd : Differentiable ℂ (fun s => (Γf s)⁻¹)) {f : ℝ → ℂ}
    (hf : Continuous f) (hne : ∀ t, Γf (f t) ≠ 0) : Continuous (fun t => Γf (f t)) := by
  have := (hd.continuous.comp hf).inv₀ (fun t => inv_ne_zero (hne t))
  exact this.congr (fun t => by simp)

end P246iNubound

open P246iNubound in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_nubound (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (A : ℝ)
    (hA : ∀ lam T : ℝ, ‖∫ t in (-T)..T, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) *
        ((Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) * (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)))‖ ≤ A)
    (w z T : ℝ) (hw : 0 < w) (hz : 0 < z) :
    ‖∫ t in (-T)..T,
      (∑ l ∈ Finset.range (n + 1), (((-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) : ℝ) : ℂ) *
          (((w + (l : ℝ) * z : ℝ)) : ℂ) ^ ((((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ))) *
        ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))‖ ≤
      A * z ^ n * (w + (n : ℝ) * z) ^ (1 / 2 - 1 / (2 * (n : ℝ))) * |(discr K : ℝ)| ^ (1 / (2 * (n : ℝ))) := by
  set r₁ := nrRealPlaces K
  set r₂ := nrComplexPlaces K
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = 1 / 2 - 1 / (2 * (n : ℝ)) := ⟨_, rfl⟩
  have hinv : 0 < 1 / (2 * (n : ℝ)) ∧ 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hν0 : 0 < ν := by rw [hν]; linarith [hinv.2]
  have hν1 : ν < 1 := by rw [hν]; linarith [hinv.1]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |(discr K : ℝ)| := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; exact abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hA0 : 0 ≤ A := by
    have := hA 0 0
    simpa using (norm_nonneg _).trans this
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℂ, ∀ t, S t = (ν : ℂ) + (t : ℂ) * I := ⟨_, fun _ => rfl⟩
  have hSc : Continuous S := by rw [show S = fun t : ℝ => (ν : ℂ) + (t : ℂ) * I from funext hS]; fun_prop
  have hSre : ∀ t, (S t).re = ν := fun t => by rw [hS]; simp
  -- the kernel `H` on the line, and the factor `D^{1/2-s} H(s)`
  obtain ⟨Hf, hHf⟩ : ∃ Hf : ℝ → ℂ, ∀ t, Hf t = (Gammaℝ (1 - S t) ^ r₁ * Gammaℂ (1 - S t) ^ r₂) /
      ((Gammaℝ (S t) ^ r₁ * Gammaℂ (S t) ^ r₂) * S t) := ⟨_, fun _ => rfl⟩
  have h1S : ∀ t, 0 < (1 - S t).re := fun t => by rw [Complex.sub_re, Complex.one_re, hSre]; linarith
  have hS0 : ∀ t, 0 < (S t).re := fun t => by rw [hSre]; exact hν0
  have hHc : Continuous Hf := by
    have hL1 : Continuous fun t => 1 - S t := continuous_const.sub hSc
    have hnum : Continuous fun t => Gammaℝ (1 - S t) ^ r₁ * Gammaℂ (1 - S t) ^ r₂ :=
      ((cont_of_inv differentiable_Gammaℝ_inv hL1 fun t => GR_ne_pos (h1S t)).pow _).mul
        ((cont_of_inv differentiable_Gammaℂ_inv hL1 fun t => GC_ne_pos (h1S t)).pow _)
    have hden : Continuous fun t => (Gammaℝ (S t) ^ r₁ * Gammaℂ (S t) ^ r₂) * S t :=
      (((cont_of_inv differentiable_Gammaℝ_inv hSc fun t => GR_ne_pos (hS0 t)).pow _).mul
        ((cont_of_inv differentiable_Gammaℂ_inv hSc fun t => GC_ne_pos (hS0 t)).pow _)).mul hSc
    refine (hnum.div hden fun t => ?_).congr (fun t => (hHf t).symm)
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (GR_ne_pos (hS0 t))) (pow_ne_zero _ (GC_ne_pos (hS0 t)))) ?_
    intro h; have := hS0 t; rw [h] at this; simp at this
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℂ, ∀ t, Ψ t = (D : ℂ) ^ ((1 / 2 : ℂ) - S t) * Hf t := ⟨_, fun _ => rfl⟩
  have hΨc : Continuous Ψ := by
    rw [show Ψ = fun t => (D : ℂ) ^ ((1 / 2 : ℂ) - S t) * Hf t from funext hΨ]
    exact ((continuous_const.sub hSc).const_cpow (Or.inl hD0)).mul hHc
  -- the bound by induction
  have hbnd : ∀ k : ℕ, ∀ u : ℝ, w ≤ u → ∀ T : ℝ,
      ‖∫ t in (-T)..T, J w z k (S t) u * Ψ t‖ ≤ A * z ^ k * (u + (k : ℝ) * z) ^ ν * D ^ (1 / 2 - ν) := by
    intro k
    induction k with
    | zero =>
      intro u hu T
      have hu0 : 0 < u := lt_of_lt_of_le hw hu
      have hpt : ∀ t : ℝ, J w z 0 (S t) u * Ψ t = ((u ^ ν * D ^ (1 / 2 - ν) : ℝ) : ℂ) *
          (Complex.exp (((Real.log u - Real.log D : ℝ) : ℂ) * (t : ℂ) * I) * Hf t) := by
        intro t
        show fp w (S t) u * Ψ t = _
        rw [fp_of_le _ hu, hΨ, ← mul_assoc, hS, cpow_line hu0 hDpos, mul_assoc]
      rw [intervalIntegral.integral_congr (fun t _ => hpt t), intervalIntegral.integral_const_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h := hA (Real.log u - Real.log D) T
      have h' : ‖∫ t in (-T)..T, Complex.exp (((Real.log u - Real.log D : ℝ) : ℂ) * (t : ℂ) * I) * Hf t‖ ≤ A := by
        simpa only [hHf, hS, hν] using h
      simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
      calc u ^ ν * D ^ (1 / 2 - ν) * ‖∫ t in (-T)..T, Complex.exp (((Real.log u - Real.log D : ℝ) : ℂ) *
            (t : ℂ) * I) * Hf t‖ ≤ u ^ ν * D ^ (1 / 2 - ν) * A := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = _ := by ring
    | succ k ih =>
      intro u hu T
      have hJc := J_cont hw z hSc k
      have hcont : Continuous (Function.uncurry fun (t x : ℝ) => J w z k (S t) (u + x) * Ψ t) := by
        have : (Function.uncurry fun (t x : ℝ) => J w z k (S t) (u + x) * Ψ t) =
            fun p : ℝ × ℝ => J w z k (S p.1) (u + p.2) * Ψ p.1 := by funext p; rfl
        rw [this]
        exact (hJc.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))).mul
          (hΨc.comp continuous_fst)
      have hint : IntegrableOn (Function.uncurry fun (t x : ℝ) => J w z k (S t) (u + x) * Ψ t)
          (Set.uIoc (-T) T ×ˢ Set.uIoc 0 z) :=
        (hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
      have e1 : ∫ t in (-T)..T, J w z (k + 1) (S t) u * Ψ t =
          ∫ t in (-T)..T, ∫ x in (0 : ℝ)..z, J w z k (S t) (u + x) * Ψ t := by
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        show (∫ x in (0 : ℝ)..z, J w z k (S t) (u + x)) * Ψ t = _
        rw [intervalIntegral.integral_mul_const]
      rw [e1, intervalIntegral_intervalIntegral_swap hint]
      have hb : ∀ x ∈ Set.uIoc (0 : ℝ) z, ‖∫ t in (-T)..T, J w z k (S t) (u + x) * Ψ t‖ ≤
          A * z ^ k * (u + ((k + 1 : ℕ) : ℝ) * z) ^ ν * D ^ (1 / 2 - ν) := by
        intro x hx
        rw [Set.uIoc_of_le hz.le] at hx
        refine (ih (u + x) (by linarith [hx.1]) T).trans ?_
        have hmono : (u + x + (k : ℝ) * z) ^ ν ≤ (u + ((k + 1 : ℕ) : ℝ) * z) ^ ν := by
          apply Real.rpow_le_rpow (by nlinarith [hx.1, Nat.cast_nonneg (α := ℝ) k]) _ hν0.le
          push_cast; nlinarith [hx.2]
        have hc : 0 ≤ A * z ^ k := mul_nonneg hA0 (pow_nonneg hz.le _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hc) (by positivity)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
      rw [sub_zero, abs_of_pos hz, pow_succ]
      apply le_of_eq; ring
  -- the integrand of the statement through `J`
  have hpt : ∀ t : ℝ, (∑ l ∈ Finset.range (n + 1), (((-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) : ℝ) : ℂ) *
        (((w + (l : ℝ) * z : ℝ)) : ℂ) ^ ((((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ))) *
      ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
      ((Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
          Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
        ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
            Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
          ∏ j ∈ Finset.range (n + 1), ((((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ)))) =
      J w z n (S t) w * Ψ t := by
    intro t
    have hpS : (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) = S t := by rw [hS, hν]
    rw [hpS, ← hD]
    have hsum : (∑ l ∈ Finset.range (n + 1), (((-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) : ℝ) : ℂ) *
        (((w + (l : ℝ) * z : ℝ)) : ℂ) ^ (S t + (n : ℂ))) = (fwdDiff z)^[n] (fp w (S t + (n : ℂ))) w := by
      rw [fwdDiff_iter_eq_sum_shift]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [zsmul_eq_mul, nsmul_eq_mul, fp_of_le _ (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hz.le; linarith)]
      push_cast; ring
    rw [hsum, rep hw hz.le n _ w le_rfl, show S t + (n : ℂ) - (n : ℂ) = S t by ring, prod_rev, hΨ, hHf]
    have hSt0 : S t ≠ 0 := by intro h; have := hS0 t; rw [h] at this; simp at this
    have hP : ∏ j ∈ Finset.range n, (S t + ((j : ℂ) + 1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro j _ h
      have := congrArg Complex.re h; simp [hSre] at this
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hprod : ∏ j ∈ Finset.range (n + 1), (S t + (j : ℂ)) = S t * ∏ j ∈ Finset.range n, (S t + ((j : ℂ) + 1)) := by
      rw [Finset.prod_range_succ', mul_comm]; push_cast; simp only [add_zero]
    rw [hprod]
    have hG0 : Gammaℝ (S t) ^ r₁ * Gammaℂ (S t) ^ r₂ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (GR_ne_pos (hS0 t))) (pow_ne_zero _ (GC_ne_pos (hS0 t)))
    field_simp
    rfl
  rw [intervalIntegral.integral_congr (fun t _ => hpt t)]
  have hfin := hbnd n w le_rfl T
  have hexp : (1 / 2 : ℝ) - ν = 1 / (2 * (n : ℝ)) := by rw [hν]; ring
  rw [hexp, hD, hν] at hfin
  exact hfin
