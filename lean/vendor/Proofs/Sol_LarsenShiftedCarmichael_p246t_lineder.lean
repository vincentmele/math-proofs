/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246t_lineder`, Prove2Me theorem 88259c82-af12-5eed-84f6-e62d9c70c91c
  https://prove2.me/theorems/88259c82-af12-5eed-84f6-e62d9c70c91c
Submission 58c9a04c-426b-4d0b-a00f-2952224433c2 by vincentmele,
  submitted 2026-12-30 10:34 UTC, accepted 2026-12-30 10:37 UTC.
Statement by vincentmele, published 2026-12-30 10:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 10:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246t_lineder`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246t_refl

/-!
# The derivative of the gamma kernel along a vertical line

By the reflection identity `p246t_refl`, `f(t) = Φ(σ + it)` with
`Φ(z) = e^{cz} Q(z)^n Γ(z+m)^{-n} (2cos(πz/2))^{-r₁} (2 sin πz)^{-r₂} P(z)^{-1}`,
`c = n log 2π`, `Q(z) = ∏_{j<m} (z+j)`, `P(z) = ∏_{j<k} (z+j)`. Each factor has an explicit logarithmic
derivative (`Γ' = Γψ` by the definition of the digamma function); their sum is `L`, and `d/dt = i d/dz`.
Continuity of `t ↦ f(t) i L(t)`: `Γ` is holomorphic on `Re z > 0`, so `Γ'` and `ψ = Γ'/Γ` are continuous there;
the other terms have nonvanishing denominators on the line.
-/

open Complex

namespace P246tLineder

private lemma ld_mul {u v : ℂ → ℂ} {a b z : ℂ} (hu : HasDerivAt u (u z * a) z) (hv : HasDerivAt v (v z * b) z) :
    HasDerivAt (fun w => u w * v w) (u z * v z * (a + b)) z :=
  (hu.mul hv).congr_deriv (by ring)

private lemma ld_inv {u : ℂ → ℂ} {a z : ℂ} (hu : HasDerivAt u (u z * a) z) (h0 : u z ≠ 0) :
    HasDerivAt (fun w => (u w)⁻¹) ((u z)⁻¹ * (-a)) z :=
  (hu.inv h0).congr_deriv (by field_simp)

private lemma ld_pow {u : ℂ → ℂ} {a z : ℂ} (hu : HasDerivAt u (u z * a) z) (k : ℕ) :
    HasDerivAt (fun w => u w ^ k) (u z ^ k * ((k : ℂ) * a)) z := by
  refine (hu.pow k).congr_deriv ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma ld_prod {ι : Type*} (S : Finset ι) (u : ι → ℂ → ℂ) (a : ι → ℂ) {z : ℂ}
    (hu : ∀ i ∈ S, HasDerivAt (u i) (u i z * a i) z) :
    HasDerivAt (fun w => ∏ i ∈ S, u i w) ((∏ i ∈ S, u i z) * ∑ i ∈ S, a i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const z (1 : ℂ)
  | insert j S hj ih =>
    have h1 := hu j (Finset.mem_insert_self j S)
    have h2 := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
    have := ld_mul h1 h2
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    exact this.congr_deriv (by ring)

private lemma ld_lin (z : ℂ) (j : ℂ) (h : z + j ≠ 0) :
    HasDerivAt (fun w => w + j) ((z + j) * (1 / (z + j))) z :=
  ((hasDerivAt_id z).add_const j).congr_deriv (by field_simp)

/-- The logarithmic derivative of the reflected kernel. -/
private theorem hasDerivAt_Phi (n r1 r2 m k : ℕ) (c z : ℂ) (hzj : ∀ j : ℕ, z + (j : ℂ) ≠ 0)
    (hre : 0 < (z + (m : ℂ)).re) (hcos0 : Complex.cos ((Real.pi : ℂ) * z / 2) ≠ 0)
    (hsin0 : Complex.sin ((Real.pi : ℂ) * z) ≠ 0) :
    HasDerivAt (fun w => Complex.exp (c * w) * (∏ j ∈ Finset.range m, (w + (j : ℂ))) ^ n *
        ((Complex.Gamma (w + (m : ℂ)) ^ n)⁻¹ * ((2 * Complex.cos ((Real.pi : ℂ) * w / 2)) ^ r1)⁻¹ *
          ((2 * Complex.sin ((Real.pi : ℂ) * w)) ^ r2)⁻¹ * (∏ j ∈ Finset.range k, (w + (j : ℂ)))⁻¹))
      ((Complex.exp (c * z) * (∏ j ∈ Finset.range m, (z + (j : ℂ))) ^ n *
        ((Complex.Gamma (z + (m : ℂ)) ^ n)⁻¹ * ((2 * Complex.cos ((Real.pi : ℂ) * z / 2)) ^ r1)⁻¹ *
          ((2 * Complex.sin ((Real.pi : ℂ) * z)) ^ r2)⁻¹ * (∏ j ∈ Finset.range k, (z + (j : ℂ)))⁻¹)) *
        (c - (n : ℂ) * Complex.digamma (z + (m : ℂ))
          + (r1 : ℂ) * ((Real.pi : ℂ) / 2) *
              (Complex.sin ((Real.pi : ℂ) * z / 2) / Complex.cos ((Real.pi : ℂ) * z / 2))
          - (r2 : ℂ) * (Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z))
          + (n : ℂ) * ∑ j ∈ Finset.range m, 1 / (z + (j : ℂ))
          - ∑ j ∈ Finset.range k, 1 / (z + (j : ℂ)))) z := by
  have hΓ0 : Complex.Gamma (z + (m : ℂ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
  have hpole : ∀ j : ℕ, z + (m : ℂ) ≠ -(j : ℂ) := by
    intro j h
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have dE : HasDerivAt (fun w => Complex.exp (c * w)) (Complex.exp (c * z) * c) z := by
    have := ((hasDerivAt_id z).const_mul c).cexp
    simpa using this
  have dQ := ld_prod (Finset.range m) (fun j w => w + (j : ℂ)) (fun j => 1 / (z + (j : ℂ)))
    (fun j _ => ld_lin z j (hzj j))
  have dQn := ld_pow dQ n
  have dΓ : HasDerivAt (fun w => Complex.Gamma (w + (m : ℂ)))
      (Complex.Gamma (z + (m : ℂ)) * Complex.digamma (z + (m : ℂ))) z := by
    have hd := (Complex.differentiableAt_Gamma (z + (m : ℂ)) hpole).hasDerivAt
    refine (hd.comp_add_const z (m : ℂ)).congr_deriv ?_
    rw [Complex.digamma_def, logDeriv_apply]; field_simp
  have dΓn := ld_inv (ld_pow dΓ n) (pow_ne_zero _ hΓ0)
  have dC : HasDerivAt (fun w => 2 * Complex.cos ((Real.pi : ℂ) * w / 2))
      ((2 * Complex.cos ((Real.pi : ℂ) * z / 2)) *
        (-((Real.pi : ℂ) / 2) * (Complex.sin ((Real.pi : ℂ) * z / 2) / Complex.cos ((Real.pi : ℂ) * z / 2)))) z := by
    have h1 : HasDerivAt (fun w => (Real.pi : ℂ) * w / 2) ((Real.pi : ℂ) / 2) z := by
      have := ((hasDerivAt_id z).const_mul (Real.pi : ℂ)).div_const 2
      simpa using this
    refine (h1.ccos.const_mul 2).congr_deriv ?_
    field_simp
  have dCr := ld_inv (ld_pow dC r1) (pow_ne_zero _ (mul_ne_zero two_ne_zero hcos0))
  have dS : HasDerivAt (fun w => 2 * Complex.sin ((Real.pi : ℂ) * w))
      ((2 * Complex.sin ((Real.pi : ℂ) * z)) *
        ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z)))) z := by
    have h1 : HasDerivAt (fun w => (Real.pi : ℂ) * w) (Real.pi : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (Real.pi : ℂ)
    refine (h1.csin.const_mul 2).congr_deriv ?_
    field_simp
  have dSr := ld_inv (ld_pow dS r2) (pow_ne_zero _ (mul_ne_zero two_ne_zero hsin0))
  have dP := ld_prod (Finset.range k) (fun j w => w + (j : ℂ)) (fun j => 1 / (z + (j : ℂ)))
    (fun j _ => ld_lin z j (hzj j))
  have dPinv := ld_inv dP (Finset.prod_ne_zero_iff.mpr (fun j _ => hzj j))
  have key := ld_mul (ld_mul dE dQn) (ld_mul (ld_mul (ld_mul dΓn dCr) dSr) dPinv)
  refine key.congr_deriv ?_
  ring

private theorem lineder (n r1 r2 m k : ℕ) (hn : r1 + 2 * r2 = n) (σ : ℝ)
    (hσ : ∀ j : ℤ, σ ≠ (j : ℝ)) (hm : 0 < σ + (m : ℝ)) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, f t =
      (Complex.Gammaℝ (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ r1 *
          Complex.Gammaℂ (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ r2) /
        ((Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I) ^ r1 *
            Complex.Gammaℂ ((σ : ℂ) + (t : ℂ) * Complex.I) ^ r2) *
          ∏ j ∈ Finset.range k, (((σ : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))
    (L : ℝ → ℂ)
    (hL : ∀ t : ℝ, L t =
      (n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ)
        - (n : ℂ) * Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))
        + (r1 : ℂ) * ((Real.pi : ℂ) / 2) *
            (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2) /
              Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2))
        - (r2 : ℂ) * (Real.pi : ℂ) *
            (Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) /
              Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))
        + (n : ℂ) * ∑ j ∈ Finset.range m, 1 / ((σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))
        - ∑ j ∈ Finset.range k, 1 / ((σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))) :
    (∀ t : ℝ, HasDerivAt f (f t * (Complex.I * L t)) t) ∧
      Continuous (fun t : ℝ => f t * (Complex.I * L t)) := by
  set c : ℂ := (n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) with hc
  have hpi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- facts on the line
  have hline : ∀ t : ℝ, ∀ kk : ℤ, (σ : ℂ) + (t : ℂ) * I ≠ (kk : ℂ) := by
    intro t kk h
    have := congrArg Complex.re h
    simp at this
    exact hσ kk this
  have hzj : ∀ t : ℝ, ∀ j : ℕ, (σ : ℂ) + (t : ℂ) * I + (j : ℂ) ≠ 0 := by
    intro t j h
    exact hline t (-(j : ℤ)) (by push_cast; linear_combination h)
  have hre : ∀ t : ℝ, 0 < ((σ : ℂ) + (t : ℂ) * I + (m : ℂ)).re := by
    intro t; simpa using hm
  have hcos0 : ∀ t : ℝ, Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) / 2) ≠ 0 := by
    intro t h; rw [Complex.cos_eq_zero_iff] at h
    obtain ⟨kk, hk⟩ := h
    exact hline t (2 * kk + 1) (mul_left_cancel₀ hpi0 (by push_cast; linear_combination 2 * hk))
  have hsin0 : ∀ t : ℝ, Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) ≠ 0 := by
    intro t h; rw [Complex.sin_eq_zero_iff] at h
    obtain ⟨kk, hk⟩ := h
    exact hline t kk (mul_left_cancel₀ hpi0 (by rw [hk]; ring))
  -- f is the reflected kernel on the line
  set Φ : ℂ → ℂ := fun w => Complex.exp (c * w) * (∏ j ∈ Finset.range m, (w + (j : ℂ))) ^ n *
        ((Complex.Gamma (w + (m : ℂ)) ^ n)⁻¹ * ((2 * Complex.cos ((Real.pi : ℂ) * w / 2)) ^ r1)⁻¹ *
          ((2 * Complex.sin ((Real.pi : ℂ) * w)) ^ r2)⁻¹ * (∏ j ∈ Finset.range k, (w + (j : ℂ)))⁻¹)
    with hΦ
  have hfΦ : ∀ t : ℝ, f t = Φ ((σ : ℂ) + (t : ℂ) * I) := by
    intro t
    rw [hf t, div_mul_eq_div_div, LarsenShiftedCarmichael.p246t_refl n r1 r2 m hn _ (hline t), hΦ, hc]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hfeq : f = fun t : ℝ => Φ ((σ : ℂ) + (t : ℂ) * I) := funext hfΦ
  have hLt : ∀ t : ℝ, L t = c - (n : ℂ) * Complex.digamma ((σ : ℂ) + (t : ℂ) * I + (m : ℂ))
          + (r1 : ℂ) * ((Real.pi : ℂ) / 2) *
              (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) / 2) /
                Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) / 2))
          - (r2 : ℂ) * (Real.pi : ℂ) *
              (Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) /
                Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))
          + (n : ℂ) * ∑ j ∈ Finset.range m, 1 / ((σ : ℂ) + (t : ℂ) * I + (j : ℂ))
          - ∑ j ∈ Finset.range k, 1 / ((σ : ℂ) + (t : ℂ) * I + (j : ℂ)) := by
    intro t; rw [hL t]
  -- the derivative
  have hderiv : ∀ t : ℝ, HasDerivAt f (f t * (Complex.I * L t)) t := by
    intro t
    have hP := hasDerivAt_Phi n r1 r2 m k c ((σ : ℂ) + (t : ℂ) * I) (hzj t) (hre t) (hcos0 t) (hsin0 t)
    have hlin : HasDerivAt (fun w : ℂ => (σ : ℂ) + w * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (σ : ℂ)
    have hcomp := (hP.comp (t : ℂ) hlin).comp_ofReal
    rw [hfeq]
    refine hcomp.congr_deriv ?_
    rw [hLt t]
    simp only [hΦ]
    ring
  refine ⟨hderiv, ?_⟩
  -- continuity
  have hlc : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)
  -- digamma is continuous on the right half-plane
  set U : Set ℂ := {w : ℂ | 0 < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hΓU : DifferentiableOn ℂ Complex.Gamma U := by
    intro w hw
    refine (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
    intro j h
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    have hw' : 0 < w.re := hw
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hψU : ContinuousOn Complex.digamma U := by
    have h1 := (hΓU.deriv hUo).continuousOn
    have h2 := hΓU.continuousOn
    refine (h1.div h2 (fun w hw => Complex.Gamma_ne_zero_of_re_pos hw)).congr ?_
    intro w _; rw [Complex.digamma_def, logDeriv_apply]; rfl
  have hψc : Continuous (fun t : ℝ => Complex.digamma ((σ : ℂ) + (t : ℂ) * I + (m : ℂ))) :=
    hψU.comp_continuous (hlc.add continuous_const) (fun t => hre t)
  have hsum : ∀ kk : ℕ, Continuous (fun t : ℝ => ∑ j ∈ Finset.range kk, 1 / ((σ : ℂ) + (t : ℂ) * I + (j : ℂ))) := by
    intro kk
    refine continuous_finsetSum _ (fun j _ => ?_)
    exact continuous_const.div (hlc.add continuous_const) (fun t => hzj t j)
  have hcosc : Continuous (fun t : ℝ => Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) / 2)) :=
    Complex.continuous_cos.comp ((continuous_const.mul hlc).div_const 2)
  have hsinc2 : Continuous (fun t : ℝ => Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) / 2)) :=
    Complex.continuous_sin.comp ((continuous_const.mul hlc).div_const 2)
  have hcosc1 : Continuous (fun t : ℝ => Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I))) :=
    Complex.continuous_cos.comp (continuous_const.mul hlc)
  have hsinc1 : Continuous (fun t : ℝ => Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I))) :=
    Complex.continuous_sin.comp (continuous_const.mul hlc)
  have hLc : Continuous L := by
    have : L = fun t : ℝ => c - (n : ℂ) * Complex.digamma ((σ : ℂ) + (t : ℂ) * I + (m : ℂ))
          + (r1 : ℂ) * ((Real.pi : ℂ) / 2) *
              (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) / 2) /
                Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) / 2))
          - (r2 : ℂ) * (Real.pi : ℂ) *
              (Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) /
                Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))
          + (n : ℂ) * ∑ j ∈ Finset.range m, 1 / ((σ : ℂ) + (t : ℂ) * I + (j : ℂ))
          - ∑ j ∈ Finset.range k, 1 / ((σ : ℂ) + (t : ℂ) * I + (j : ℂ)) := funext hLt
    rw [this]
    refine ((((continuous_const.sub (continuous_const.mul hψc)).add
      (continuous_const.mul (hsinc2.div hcosc hcos0))).sub
      (continuous_const.mul (hcosc1.div hsinc1 hsin0))).add
      (continuous_const.mul (hsum m))).sub (hsum k)
  exact hfc.mul (continuous_const.mul hLc)

end P246tLineder

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246t_lineder (n r1 r2 m k : ℕ) (hn : r1 + 2 * r2 = n) (σ : ℝ)
    (hσ : ∀ j : ℤ, σ ≠ (j : ℝ)) (hm : 0 < σ + (m : ℝ)) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, f t =
      (Complex.Gammaℝ (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ r1 *
          Complex.Gammaℂ (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) ^ r2) /
        ((Complex.Gammaℝ ((σ : ℂ) + (t : ℂ) * Complex.I) ^ r1 *
            Complex.Gammaℂ ((σ : ℂ) + (t : ℂ) * Complex.I) ^ r2) *
          ∏ j ∈ Finset.range k, (((σ : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))
    (L : ℝ → ℂ)
    (hL : ∀ t : ℝ, L t =
      (n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ)
        - (n : ℂ) * Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))
        + (r1 : ℂ) * ((Real.pi : ℂ) / 2) *
            (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2) /
              Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2))
        - (r2 : ℂ) * (Real.pi : ℂ) *
            (Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) /
              Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))
        + (n : ℂ) * ∑ j ∈ Finset.range m, 1 / ((σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))
        - ∑ j ∈ Finset.range k, 1 / ((σ : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))) :
    (∀ t : ℝ, HasDerivAt f (f t * (Complex.I * L t)) t) ∧
      Continuous (fun t : ℝ => f t * (Complex.I * L t)) :=
  P246tLineder.lineder n r1 r2 m k hn σ hσ hm f hf L hL
