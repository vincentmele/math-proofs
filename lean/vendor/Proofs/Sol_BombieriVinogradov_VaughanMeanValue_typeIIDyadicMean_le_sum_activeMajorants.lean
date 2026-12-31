/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `BombieriVinogradov.VaughanMeanValue.typeIIDyadicMean_le_sum_activeMajorants`, Prove2Me theorem d6c0f9fe-7cbb-55bf-9081-459f968177bd
  https://prove2.me/theorems/d6c0f9fe-7cbb-55bf-9081-459f968177bd
Submission fcb297b8-979a-4fd6-a8d9-5276fab24082 by bm,
  submitted 2026-12-23 08:25 UTC, accepted 2026-12-23 08:27 UTC.
Statement by bm, published 2026-12-23 08:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 08:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_typeIIDyadicMean_le_sum_activeMajorants`;
  96 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_FourierBridge
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_MaximalIntegral
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIIBlock
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIIDyadic
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIISum
import Definitions.Def_TPB_Submission_BombieriVinogradov_Definitions_CharacterSums
import Definitions.Def_TPB_Submission_BombieriVinogradov_Definitions_VaughanIdentity
import Definitions.Def_TPB_Submission_BombieriVinogradov_Definitions_VaughanMeanValue
import Definitions.Def_TPB_Submission_BombieriVinogradov_Helpers_LogCutoff_Integer
import Definitions.Def_TPB_Submission_BombieriVinogradov_Helpers_LogCutoff_IntervalBox
import Definitions.Def_TPB_Submission_BombieriVinogradov_Helpers_LogCutoff_Trapezoid
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.Thm_BombieriVinogradov_VaughanMeanValue_nonmaximalBilinearLargeSieve

section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
private theorem sum_divisorsAntidiagonal_Icc_eq_hyperbola
    {A : Type*} [AddCommMonoid A] (F : Nat -> Nat -> A) (y : Nat) :
    ∑ n ∈ Icc 1 y, ∑ pair ∈ Nat.divisorsAntidiagonal n,
        F pair.1 pair.2 =
      ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m), F m k := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij
    (fun x _ => Sigma.mk x.2.1 x.2.2)
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hn, hp⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hprod, hn0⟩
    have hm0 : Ne x.2.1 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have hk0 : Ne x.2.2 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hm0, by
        calc
          x.2.1 <= x.2.1 * x.2.2 :=
            Nat.le_mul_of_pos_right x.2.1 (Nat.pos_of_ne_zero hk0)
          _ = x.1 := hprod
          _ <= y := (Finset.mem_Icc.mp hn).2⟩
    · apply Finset.mem_Icc.mpr
      constructor
      · exact Nat.one_le_iff_ne_zero.mpr hk0
      · apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm0)).mpr
        simpa [Nat.mul_comm, hprod] using (Finset.mem_Icc.mp hn).2
  · intro x hx z hz heq
    rcases x with ⟨n, ⟨m, k⟩⟩
    rcases z with ⟨n', ⟨m', k'⟩⟩
    simp only [Sigma.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hxprod := (Nat.mem_divisorsAntidiagonal.mp
      (Finset.mem_sigma.mp hx).2).1
    have hzprod := (Nat.mem_divisorsAntidiagonal.mp
      (Finset.mem_sigma.mp hz).2).1
    have hnn : n = n' := hxprod.symm.trans hzprod
    cases hnn
    rfl
  · intro z hz
    rcases z with ⟨m, k⟩
    rcases Finset.mem_sigma.mp hz with ⟨hm, hk⟩
    have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hprod : m * k <= y :=
      (by
        have := (Nat.le_div_iff_mul_le hmpos).mp (Finset.mem_Icc.mp hk).2
        simpa [Nat.mul_comm] using this)
    refine ⟨Sigma.mk (m * k) (m, k), ?_, ?_⟩
    · apply Finset.mem_sigma.mpr
      constructor
      · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hmpos hkpos, hprod⟩
      · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,
          (Nat.mul_pos hmpos hkpos).ne'⟩
    · rfl
  · intro x hx
    rfl
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
open Complex MeasureTheory Real Set
open scoped FourierTransform Interval
namespace BombieriVinogradov.LogCutoff
private theorem intervalBox_integrable (a b : Real) : Integrable (intervalBox a b) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
private theorem integral_intervalBox (a b : Real) (hab : a <= b) :
    ∫ x : Real, intervalBox a b x = (b - a : Complex) := by
  rw [intervalBox, integral_indicator measurableSet_Icc]
  simp [hab]
private theorem intervalBox_fourier_eq_intervalIntegral (a b xi : Real) (hab : a <= b) :
    𝓕 (intervalBox a b) xi =
      ∫ x in a..b, Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * x) := by
  rw [Real.fourier_eq]
  simp only [intervalBox, Circle.smul_def, Real.fourierChar_apply]
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc a b
  · simp only [indicator_of_mem hx, smul_eq_mul, mul_one]
    congr 1
    push_cast
    simp
    ring
  · simp [hx]
private theorem intervalBox_fourier_of_ne (a b xi : Real) (hab : a <= b) (hxi : Ne xi 0) :
    𝓕 (intervalBox a b) xi =
      (Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * b) -
          Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * a)) /
        (-2 * Real.pi * Complex.I * (xi : Complex)) := by
  rw [intervalBox_fourier_eq_intervalIntegral a b xi hab]
  have hc : Ne (-2 * Real.pi * Complex.I * (xi : Complex)) 0 := by
    norm_num [hxi, Real.pi_ne_zero]
  simpa using
    (integral_exp_mul_complex (a := a) (b := b) hc)
private theorem intervalBox_fourier_norm_le_inv (a b xi : Real) (hab : a <= b)
    (hxi : Ne xi 0) :
    ‖𝓕 (intervalBox a b) xi‖ <= 1 / (Real.pi * |xi|) := by
  rw [intervalBox_fourier_of_ne a b xi hab hxi, norm_div]
  have hnum :
      ‖Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * b) -
          Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * a)‖ <= 2 := by
    calc
      _ <= ‖Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * b)‖ +
          ‖Complex.exp ((-2 * Real.pi * Complex.I * (xi : Complex)) * a)‖ :=
        norm_sub_le _ _
      _ = 2 := by
        simp [Complex.norm_exp]
        norm_num
  have hden :
      ‖-2 * Real.pi * Complex.I * (xi : Complex)‖ = 2 * Real.pi * |xi| := by
    simp [abs_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  rw [hden]
  calc
    _ <= 2 / (2 * Real.pi * |xi|) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (Real.pi * |xi|) := by
      field_simp
private theorem intervalBox_fourier_norm_le_length (a b xi : Real) (hab : a <= b) :
    ‖𝓕 (intervalBox a b) xi‖ <= b - a := by
  calc
    ‖𝓕 (intervalBox a b) xi‖ <= ∫ x : Real, ‖intervalBox a b x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm
        Real.fourierChar volume (innerₗ Real) (intervalBox a b) xi
    _ = b - a := by
      simp only [intervalBox, norm_indicator_eq_indicator_norm, norm_one]
      rw [integral_indicator measurableSet_Icc]
      simp [hab]
end BombieriVinogradov.LogCutoff
end
end

section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
private theorem log_sub_lambdaHead_mul_zeta (u : Nat) :
    ArithmeticFunction.log - lambdaHead u * ArithmeticFunction.zeta =
      (ArithmeticFunction.vonMangoldt - lambdaHead u) * ArithmeticFunction.zeta := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  ring
/-- Explicit Type II coefficient: the von Mangoldt tail is paired with the
Moebius tail, so this kernel enters the corrected identity with a plus sign. -/
private theorem typeIIKernel_apply (u v n : Nat) :
    typeIIKernel u v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        (∑ factors ∈ Nat.divisorsAntidiagonal pair.1,
          (if factors.1 <= u then 0 else ArithmeticFunction.vonMangoldt factors.1) *
            ((ArithmeticFunction.zeta : ArithmeticFunction Real) factors.2)) *
          (if pair.2 <= v then 0 else
            ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2)) := by
  rw [typeIIKernel, log_sub_lambdaHead_mul_zeta]
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro pair hpair
  have hleft :
      ((ArithmeticFunction.vonMangoldt - lambdaHead u) *
          ArithmeticFunction.zeta) pair.1 =
        ∑ factors ∈ Nat.divisorsAntidiagonal pair.1,
          (if factors.1 <= u then 0 else ArithmeticFunction.vonMangoldt factors.1) *
            ((ArithmeticFunction.zeta : ArithmeticFunction Real) factors.2) := by
    rw [ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro factors hfactors
    have htail :
        (ArithmeticFunction.vonMangoldt - lambdaHead u) factors.1 =
          if factors.1 <= u then 0 else ArithmeticFunction.vonMangoldt factors.1 := by
      change ArithmeticFunction.vonMangoldt factors.1 -
        (if factors.1 <= u then ArithmeticFunction.vonMangoldt factors.1 else 0) = _
      by_cases hle : factors.1 <= u <;> simp [hle]
    rw [htail]
  have hright :
      ((ArithmeticFunction.moebius : ArithmeticFunction Real) - moebiusHead v) pair.2 =
        if pair.2 <= v then 0 else
          ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2) := by
    change ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2) -
      (if pair.2 <= v then
        ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2) else 0) = _
    by_cases hle : pair.2 <= v <;> simp [hle]
  rw [hleft, hright]
end BombieriVinogradov.VaughanIdentity
end
end

section
set_option autoImplicit false
noncomputable section
open Complex MeasureTheory Real Set
open scoped Convolution FourierTransform Interval
namespace BombieriVinogradov.LogCutoff
private theorem logTrapezoid_integrable (eps L : Real) : Integrable (logTrapezoid eps L) := by
  have h := (intervalBox_integrable 0 eps).integrable_convolution
    (ContinuousLinearMap.mul Complex Complex)
    (intervalBox_integrable (-2 * eps) (L + eps))
  change Integrable (fun x : Real => (eps : Complex)⁻¹ *
    (intervalBox 0 eps ⋆[ContinuousLinearMap.mul Complex Complex]
      intervalBox (-2 * eps) (L + eps)) x)
  exact h.const_mul ((eps : Complex)⁻¹)
private theorem fourier_logTrapezoid (eps L xi : Real) :
    𝓕 (logTrapezoid eps L) xi =
      (eps : Complex)⁻¹ * 𝓕 (intervalBox 0 eps) xi *
        𝓕 (intervalBox (-2 * eps) (L + eps)) xi := by
  rw [logTrapezoid]
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Real)
      ((eps : Complex)⁻¹ •
        (intervalBox 0 eps ⋆[ContinuousLinearMap.mul Complex Complex]
          intervalBox (-2 * eps) (L + eps))) xi = _
  rw [VectorFourier.fourierIntegral_const_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hconv := Real.fourier_mul_convolution_eq
    (intervalBox_integrable 0 eps)
    (intervalBox_integrable (-2 * eps) (L + eps)) xi
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Real)
      (intervalBox 0 eps ⋆[ContinuousLinearMap.mul Complex Complex]
        intervalBox (-2 * eps) (L + eps)) xi = _ at hconv
  rw [hconv]
  ring
private theorem norm_fourier_logTrapezoid_le_length (eps L xi : Real)
    (heps : 0 < eps) (hL : 0 <= L) :
    ‖𝓕 (logTrapezoid eps L) xi‖ <= L + 3 * eps := by
  have horder : -2 * eps <= L + eps := by linarith
  have hsmall : ‖𝓕 (intervalBox 0 eps) xi‖ <= eps := by
    simpa using intervalBox_fourier_norm_le_length 0 eps xi heps.le
  have hlarge : ‖𝓕 (intervalBox (-2 * eps) (L + eps)) xi‖ <= L + 3 * eps := by
    convert intervalBox_fourier_norm_le_length (-2 * eps) (L + eps) xi horder using 1
    ring
  have hinv : ‖(eps : Complex)⁻¹‖ = eps⁻¹ := by
    simp [abs_of_pos heps]
  rw [fourier_logTrapezoid, norm_mul, norm_mul, hinv]
  calc
    eps⁻¹ * ‖𝓕 (intervalBox 0 eps) xi‖ *
        ‖𝓕 (intervalBox (-2 * eps) (L + eps)) xi‖ <=
      eps⁻¹ * eps * (L + 3 * eps) := by gcongr
    _ = L + 3 * eps := by field_simp [heps.ne']
private theorem norm_fourier_logTrapezoid_le_inv (eps L xi : Real)
    (heps : 0 < eps) (hL : 0 <= L) (hxi : Ne xi 0) :
    ‖𝓕 (logTrapezoid eps L) xi‖ <= 1 / (Real.pi * |xi|) := by
  have horder : -2 * eps <= L + eps := by linarith
  have hsmall : ‖𝓕 (intervalBox 0 eps) xi‖ <= eps := by
    simpa using intervalBox_fourier_norm_le_length 0 eps xi heps.le
  have hlarge := intervalBox_fourier_norm_le_inv
    (-2 * eps) (L + eps) xi horder hxi
  have hinv : ‖(eps : Complex)⁻¹‖ = eps⁻¹ := by
    simp [abs_of_pos heps]
  rw [fourier_logTrapezoid, norm_mul, norm_mul, hinv]
  calc
    eps⁻¹ * ‖𝓕 (intervalBox 0 eps) xi‖ *
        ‖𝓕 (intervalBox (-2 * eps) (L + eps)) xi‖ <=
      eps⁻¹ * eps * (1 / (Real.pi * |xi|)) := by gcongr
    _ = 1 / (Real.pi * |xi|) := by field_simp [heps.ne']
private theorem norm_fourier_logTrapezoid_le_inv_sq (eps L xi : Real)
    (heps : 0 < eps) (hL : 0 <= L) (hxi : Ne xi 0) :
    ‖𝓕 (logTrapezoid eps L) xi‖ <=
      1 / (eps * Real.pi ^ 2 * |xi| ^ 2) := by
  have horder : -2 * eps <= L + eps := by linarith
  have hsmall := intervalBox_fourier_norm_le_inv 0 eps xi heps.le hxi
  have hlarge := intervalBox_fourier_norm_le_inv
    (-2 * eps) (L + eps) xi horder hxi
  have hinv : ‖(eps : Complex)⁻¹‖ = eps⁻¹ := by
    simp [abs_of_pos heps]
  rw [fourier_logTrapezoid, norm_mul, norm_mul, hinv]
  calc
    eps⁻¹ * ‖𝓕 (intervalBox 0 eps) xi‖ *
        ‖𝓕 (intervalBox (-2 * eps) (L + eps)) xi‖ <=
      eps⁻¹ * (1 / (Real.pi * |xi|)) *
        (1 / (Real.pi * |xi|)) := by gcongr
    _ = 1 / (eps * Real.pi ^ 2 * |xi| ^ 2) := by
      field_simp [heps.ne', Real.pi_ne_zero, abs_ne_zero.mpr hxi]
private theorem centerMajorant_integrable (A : Real) : Integrable (centerMajorant A) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
private theorem middleMajorant_integrable (A eps : Real) (hA : 0 < A) :
    Integrable (middleMajorant A eps) := by
  have hcontinuous : ContinuousOn (fun x : Real => x⁻¹) (Icc A⁻¹ eps⁻¹) :=
    continuousOn_inv₀.mono fun x hx => ne_of_gt ((inv_pos.mpr hA).trans_le hx.1)
  exact IntegrableOn.integrable_indicator
    (hcontinuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
private theorem tailMajorant_integrable (eps : Real) (heps : 0 < eps) :
    Integrable (tailMajorant eps) := by
  have htail := integrableOn_Ioi_rpow_of_lt (a := (-2 : Real)) (by norm_num)
    (inv_pos.mpr heps)
  exact IntegrableOn.integrable_indicator (htail.const_mul eps⁻¹) measurableSet_Ioi
private theorem positiveSpectralMajorant_integrable (A eps : Real)
    (hA : 0 < A) (heps : 0 < eps) :
    Integrable (positiveSpectralMajorant A eps) := by
  exact ((centerMajorant_integrable A).add (middleMajorant_integrable A eps hA)).add
    (tailMajorant_integrable eps heps)
private theorem integral_centerMajorant (A : Real) (hA : 0 < A) :
    ∫ x : Real, centerMajorant A x = 1 := by
  rw [centerMajorant, integral_indicator measurableSet_Icc]
  simp only [integral_const, Measure.real, smul_eq_mul]
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp only [sub_zero, ENNReal.toReal_ofReal (inv_nonneg.mpr hA.le)]
  field_simp [hA.ne']
private theorem integral_middleMajorant (A eps : Real) (hA : 0 < A)
    (heps : 0 < eps) (hepsA : eps <= A) :
    ∫ x : Real, middleMajorant A eps x = Real.log (A / eps) := by
  have hinvle : A⁻¹ <= eps⁻¹ := (inv_le_inv₀ hA heps).2 hepsA
  rw [middleMajorant, integral_indicator measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le hinvle]
  rw [integral_inv_of_pos (inv_pos.mpr hA) (inv_pos.mpr heps)]
  congr 1
  field_simp [hA.ne', heps.ne']
private theorem integral_tailMajorant (eps : Real) (heps : 0 < eps) :
    ∫ x : Real, tailMajorant eps x = 1 := by
  rw [tailMajorant, integral_indicator measurableSet_Ioi]
  rw [integral_const_mul]
  rw [integral_Ioi_rpow_of_lt (a := (-2 : Real)) (by norm_num) (inv_pos.mpr heps)]
  norm_num [Real.rpow_neg_one, heps.ne']
private theorem integral_positiveSpectralMajorant (A eps : Real) (hA : 0 < A)
    (heps : 0 < eps) (hepsA : eps <= A) :
    ∫ x : Real, positiveSpectralMajorant A eps x = 2 + Real.log (A / eps) := by
  have hc := centerMajorant_integrable A
  have hm := middleMajorant_integrable A eps hA
  have ht := tailMajorant_integrable eps heps
  change ∫ x : Real, (centerMajorant A x + middleMajorant A eps x) +
    tailMajorant eps x = _
  calc
    _ = (∫ x : Real, centerMajorant A x + middleMajorant A eps x) +
        ∫ x : Real, tailMajorant eps x := integral_add (hc.add hm) ht
    _ = ((∫ x : Real, centerMajorant A x) +
          ∫ x : Real, middleMajorant A eps x) +
        ∫ x : Real, tailMajorant eps x := by rw [integral_add hc hm]
    _ = 2 + Real.log (A / eps) := by
      rw [integral_centerMajorant A hA,
        integral_middleMajorant A eps hA heps hepsA,
        integral_tailMajorant eps heps]
      ring
private theorem positiveSpectralMajorant_eq_zero_of_nonpos (A eps x : Real)
    (hA : 0 < A) (heps : 0 < eps) (hx : x < 0) :
    positiveSpectralMajorant A eps x = 0 := by
  have hAinv : 0 < A⁻¹ := inv_pos.mpr hA
  have hepsinv : 0 < eps⁻¹ := inv_pos.mpr heps
  have hnotcenter : x ∉ Icc (0 : Real) A⁻¹ := fun hmem =>
    (not_le_of_gt hx) hmem.1
  have hnotmiddle : x ∉ Ioc A⁻¹ eps⁻¹ := fun hmem =>
    (not_lt_of_ge hAinv.le) (hmem.1.trans hx)
  have hnottail : x ∉ Ioi eps⁻¹ := fun hmem =>
    (not_lt_of_ge hepsinv.le) (hmem.trans hx)
  simp [positiveSpectralMajorant, centerMajorant, middleMajorant,
    tailMajorant, hnotcenter, hnotmiddle, hnottail]
private theorem spectralMajorant_integrable (A eps : Real) (hA : 0 < A)
    (heps : 0 < eps) : Integrable (spectralMajorant A eps) := by
  have hpositive := positiveSpectralMajorant_integrable A eps hA heps
  have hright : IntegrableOn (spectralMajorant A eps) (Ioi (0 : Real)) := by
    refine hpositive.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x hx
    rw [spectralMajorant, abs_of_pos (mem_Ioi.mp hx)]
  change IntegrableOn (fun x : Real => positiveSpectralMajorant A eps |x|)
    (Ioi (0 : Real)) at hright
  have hleft : IntegrableOn (spectralMajorant A eps) (Iic (0 : Real)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure Real)]
    let m : MeasurableEmbedding fun x : Real => -x := (Homeomorph.neg Real).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simpa only [Function.comp_def, spectralMajorant, abs_neg, neg_preimage,
      neg_Iic, neg_zero] using
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hright)
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hleft.union hright
private theorem integral_spectralMajorant (A eps : Real) (hA : 0 < A)
    (heps : 0 < eps) (hepsA : eps <= A) :
    ∫ x : Real, spectralMajorant A eps x =
      4 + 2 * Real.log (A / eps) := by
  change ∫ x : Real, positiveSpectralMajorant A eps |x| = _
  rw [integral_comp_abs]
  have hrestrict :
      ∫ x : Real in Ioi 0, positiveSpectralMajorant A eps x =
        ∫ x : Real, positiveSpectralMajorant A eps x := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [(volume : Measure Real).ae_ne 0] with x hxzero
    by_cases hx : x ∈ Ioi (0 : Real)
    · simp [hx]
    · simp only [Set.indicator_apply, if_neg hx]
      exact (positiveSpectralMajorant_eq_zero_of_nonpos A eps x hA heps
        (lt_of_le_of_ne (not_lt.mp hx) hxzero)).symm
  rw [hrestrict, integral_positiveSpectralMajorant A eps hA heps hepsA]
  ring
private theorem norm_fourier_logTrapezoid_le_spectralMajorant (eps L xi : Real)
    (heps : 0 < eps) (hL : 0 <= L) :
    ‖𝓕 (logTrapezoid eps L) xi‖ <= spectralMajorant (L + 3 * eps) eps xi := by
  let A : Real := L + 3 * eps
  have hA : 0 < A := by dsimp [A]; linarith
  have hepsA : eps <= A := by dsimp [A]; linarith
  have hinvle : A⁻¹ <= eps⁻¹ := (inv_le_inv₀ hA heps).2 hepsA
  have hpi : 1 <= Real.pi := by nlinarith [Real.one_le_pi_div_two]
  change ‖𝓕 (logTrapezoid eps L) xi‖ <= spectralMajorant A eps xi
  by_cases hcenter : |xi| <= A⁻¹
  · have hcenterMem : |xi| ∈ Icc (0 : Real) A⁻¹ := ⟨abs_nonneg xi, hcenter⟩
    have hmiddleNot : |xi| ∉ Ioc A⁻¹ eps⁻¹ := fun hmem =>
      (not_lt_of_ge hcenter) hmem.1
    have htailNot : |xi| ∉ Ioi eps⁻¹ := fun hmem =>
      (not_lt_of_ge (hcenter.trans hinvle)) hmem
    have hbound : ‖𝓕 (logTrapezoid eps L) xi‖ <= A := by
      simpa [A] using norm_fourier_logTrapezoid_le_length eps L xi heps hL
    rw [spectralMajorant]
    simpa [positiveSpectralMajorant, centerMajorant, middleMajorant,
      tailMajorant, hcenterMem, hmiddleNot, htailNot] using hbound
  · have hAxi : A⁻¹ < |xi| := lt_of_not_ge hcenter
    by_cases hmiddle : |xi| <= eps⁻¹
    · have hmiddleMem : |xi| ∈ Ioc A⁻¹ eps⁻¹ := ⟨hAxi, hmiddle⟩
      have hcenterNot : |xi| ∉ Icc (0 : Real) A⁻¹ := fun hmem =>
        (not_lt_of_ge hmem.2) hAxi
      have htailNot : |xi| ∉ Ioi eps⁻¹ := fun hmem =>
        (not_lt_of_ge hmiddle) hmem
      have hy : 0 < |xi| := (inv_pos.mpr hA).trans hAxi
      have hxi : Ne xi 0 := abs_pos.mp hy
      have hpiBound : 1 / (Real.pi * |xi|) <= |xi|⁻¹ := by
        have hyMul : |xi| <= Real.pi * |xi| := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi hy.le
        simpa only [one_div] using one_div_le_one_div_of_le hy hyMul
      have hbound := (norm_fourier_logTrapezoid_le_inv eps L xi heps hL hxi).trans
        hpiBound
      rw [spectralMajorant]
      simpa [positiveSpectralMajorant, centerMajorant, middleMajorant,
        tailMajorant, hcenterNot, hmiddleMem, htailNot] using hbound
    · have htail : eps⁻¹ < |xi| := lt_of_not_ge hmiddle
      have htailMem : |xi| ∈ Ioi eps⁻¹ := htail
      have hcenterNot : |xi| ∉ Icc (0 : Real) A⁻¹ := fun hmem =>
        (not_lt_of_ge hmem.2) hAxi
      have hmiddleNot : |xi| ∉ Ioc A⁻¹ eps⁻¹ := fun hmem =>
        (not_lt_of_ge hmem.2) htail
      have hy : 0 < |xi| := (inv_pos.mpr heps).trans htail
      have hxi : Ne xi 0 := abs_pos.mp hy
      have hpiSq : 1 <= Real.pi ^ 2 := by nlinarith
      have hden : eps * |xi| ^ 2 <= eps * Real.pi ^ 2 * |xi| ^ 2 := by
        calc
          eps * |xi| ^ 2 = (eps * |xi| ^ 2) * 1 := by ring
          _ <= (eps * |xi| ^ 2) * Real.pi ^ 2 :=
            mul_le_mul_of_nonneg_left hpiSq (mul_nonneg heps.le (sq_nonneg _))
          _ = eps * Real.pi ^ 2 * |xi| ^ 2 := by ring
      have hdenPos : 0 < eps * |xi| ^ 2 := mul_pos heps (sq_pos_of_pos hy)
      have hpiBound :
          1 / (eps * Real.pi ^ 2 * |xi| ^ 2) <= 1 / (eps * |xi| ^ 2) := by
        exact one_div_le_one_div_of_le hdenPos hden
      have hrpow : |xi| ^ (-2 : Real) = (|xi| ^ 2)⁻¹ := by
        calc
          |xi| ^ (-2 : Real) = |xi| ^ (-2 : Int) :=
            Real.rpow_neg_natCast |xi| 2
          _ = (|xi| ^ 2)⁻¹ := by norm_num [zpow_neg]
      have halgebra : 1 / (eps * |xi| ^ 2) = eps⁻¹ * |xi| ^ (-2 : Real) := by
        rw [hrpow]
        field_simp [heps.ne', abs_ne_zero.mpr hxi]
      have hbound := (norm_fourier_logTrapezoid_le_inv_sq eps L xi heps hL hxi).trans
        hpiBound
      rw [spectralMajorant]
      simpa [positiveSpectralMajorant, centerMajorant, middleMajorant,
        tailMajorant, hcenterNot, hmiddleNot, htailMem, halgebra, mul_comm] using hbound
private theorem fourier_logTrapezoid_integrable (eps L : Real)
    (heps : 0 < eps) (hL : 0 <= L) : Integrable (𝓕 (logTrapezoid eps L)) := by
  have hA : 0 < L + 3 * eps := by linarith
  have hmajorant := spectralMajorant_integrable (L + 3 * eps) eps hA heps
  have hcontinuous : Continuous (𝓕 (logTrapezoid eps L)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL Real).continuous₂ (logTrapezoid_integrable eps L)
  exact hmajorant.mono' hcontinuous.aestronglyMeasurable
    (ae_of_all volume fun xi =>
      norm_fourier_logTrapezoid_le_spectralMajorant eps L xi heps hL)
private theorem logTrapezoid_eq_one (eps L x : Real) (heps : 0 < eps)
    (hxlow : -eps <= x) (hxhigh : x <= L + eps) :
    logTrapezoid eps L x = 1 := by
  have hintegrand :
      (fun t : Real => intervalBox 0 eps t *
        intervalBox (-2 * eps) (L + eps) (x - t)) = intervalBox 0 eps := by
    funext t
    by_cases ht : t ∈ Icc (0 : Real) eps
    · have hxtlow : -2 * eps <= x - t := by
        rcases ht with ⟨htlow, hthigh⟩
        linarith
      have hxthigh : x - t <= L + eps := by
        rcases ht with ⟨htlow, hthigh⟩
        linarith
      have hxt : x - t ∈ Icc (-2 * eps) (L + eps) := ⟨hxtlow, hxthigh⟩
      simp only [intervalBox, Set.indicator_apply, if_pos ht, if_pos hxt, one_mul]
    · simp only [intervalBox, Set.indicator_apply, if_neg ht, zero_mul]
  change (eps : Complex)⁻¹ *
      (∫ t : Real, intervalBox 0 eps t *
        intervalBox (-2 * eps) (L + eps) (x - t)) = 1
  rw [hintegrand, integral_intervalBox 0 eps heps.le]
  norm_num [heps.ne']
private theorem logTrapezoid_eq_zero_of_gt (eps L x : Real)
    (hx : L + 2 * eps < x) : logTrapezoid eps L x = 0 := by
  have hintegrand :
      (fun t : Real => intervalBox 0 eps t *
        intervalBox (-2 * eps) (L + eps) (x - t)) = 0 := by
    funext t
    by_cases ht : t ∈ Icc (0 : Real) eps
    · have hxt : L + eps < x - t := by
        rcases ht with ⟨htlow, hthigh⟩
        linarith
      have hnot : x - t ∉ Icc (-2 * eps) (L + eps) := fun hmem =>
        (not_le_of_gt hxt) hmem.2
      simp only [intervalBox, Set.indicator_apply, if_pos ht, if_neg hnot, mul_zero]
      rfl
    · simp only [intervalBox, Set.indicator_apply, if_neg ht, zero_mul]
      rfl
  change (eps : Complex)⁻¹ *
      (∫ t : Real, intervalBox 0 eps t *
        intervalBox (-2 * eps) (L + eps) (x - t)) = 0
  rw [hintegrand]
  simp
private theorem continuousAt_logTrapezoid_of_mem_plateau (eps L x : Real)
    (heps : 0 < eps) (hxlow : -eps < x) (hxhigh : x < L + eps) :
    ContinuousAt (logTrapezoid eps L) x := by
  apply (continuousAt_const : ContinuousAt (fun _ : Real => (1 : Complex)) x).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hxlow, hxhigh⟩] with y hy
  exact logTrapezoid_eq_one eps L y heps hy.1.le hy.2.le
private theorem continuousAt_logTrapezoid_of_gt (eps L x : Real)
    (hx : L + 2 * eps < x) : ContinuousAt (logTrapezoid eps L) x := by
  apply (continuousAt_const : ContinuousAt (fun _ : Real => (0 : Complex)) x).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact logTrapezoid_eq_zero_of_gt eps L y hy
private theorem logTrapezoid_fourier_inversion (eps L x : Real)
    (heps : 0 < eps) (hL : 0 <= L)
    (hcontinuous : ContinuousAt (logTrapezoid eps L) x) :
    logTrapezoid eps L x =
      ∫ xi : Real, Real.fourierChar (xi * x) • 𝓕 (logTrapezoid eps L) xi := by
  have hinversion := (logTrapezoid_integrable eps L).fourierInv_fourier_eq
    (fourier_logTrapezoid_integrable eps L heps hL) hcontinuous
  rw [Real.fourierInv_eq] at hinversion
  simpa [mul_comm] using hinversion.symm
end BombieriVinogradov.LogCutoff
end
end

section
set_option autoImplicit false
noncomputable section
open Complex MeasureTheory Real Set
open scoped FourierTransform
namespace BombieriVinogradov.LogCutoff
private theorem integerLogGap_pos (Y : Nat) (hY : 1 <= Y) : 0 < integerLogGap Y := by
  have hYpos : 0 < (Y : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hY)
  have hsuccpos : 0 < ((Y + 1 : Nat) : Real) := by positivity
  have hlt : (Y : Real) < ((Y + 1 : Nat) : Real) := by exact_mod_cast Nat.lt_succ_self Y
  exact sub_pos.mpr (Real.strictMonoOn_log hYpos hsuccpos hlt)
private theorem integerLogEpsilon_pos (Y : Nat) (hY : 1 <= Y) :
    0 < integerLogEpsilon Y := by
  exact div_pos (integerLogGap_pos Y hY) (by norm_num)
private theorem log_nat_nonneg (Y : Nat) (hY : 1 <= Y) : 0 <= Real.log (Y : Real) := by
  exact Real.log_nonneg (by exact_mod_cast hY)
private theorem integerLogCutoff_eq_one (Y k : Nat) (hY : 1 <= Y)
    (hk : 1 <= k) (hkY : k <= Y) :
    integerLogCutoff Y (Real.log (k : Real)) = 1 := by
  have heps := integerLogEpsilon_pos Y hY
  have hkpos : 0 < (k : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hYpos : 0 < (Y : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hY)
  have hlogk : 0 <= Real.log (k : Real) := Real.log_nonneg (by exact_mod_cast hk)
  have hlogle : Real.log (k : Real) <= Real.log (Y : Real) :=
    Real.strictMonoOn_log.monotoneOn hkpos hYpos (by exact_mod_cast hkY)
  apply logTrapezoid_eq_one
  · exact heps
  · linarith
  · linarith
private theorem integerLogCutoff_eq_zero (Y k : Nat) (hY : 1 <= Y)
    (hk : Y + 1 <= k) :
    integerLogCutoff Y (Real.log (k : Real)) = 0 := by
  have heps := integerLogEpsilon_pos Y hY
  have hsuccpos : 0 < ((Y + 1 : Nat) : Real) := by positivity
  have hkpos : 0 < (k : Real) := by
    exact_mod_cast (lt_of_lt_of_le (Nat.zero_lt_succ Y) hk)
  have hlogle : Real.log ((Y + 1 : Nat) : Real) <= Real.log (k : Real) :=
    Real.strictMonoOn_log.monotoneOn hsuccpos hkpos (by exact_mod_cast hk)
  apply logTrapezoid_eq_zero_of_gt
  calc
    Real.log (Y : Real) + 2 * integerLogEpsilon Y <
        Real.log (Y : Real) + 4 * integerLogEpsilon Y := by linarith
    _ = Real.log ((Y + 1 : Nat) : Real) := by
      rw [integerLogEpsilon, integerLogGap]
      ring
    _ <= Real.log (k : Real) := hlogle
private theorem continuousAt_integerLogCutoff (Y k : Nat) (hY : 1 <= Y)
    (hk : 1 <= k) :
    ContinuousAt (integerLogCutoff Y) (Real.log (k : Real)) := by
  have heps := integerLogEpsilon_pos Y hY
  have hkpos : 0 < (k : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hlogk : 0 <= Real.log (k : Real) := Real.log_nonneg (by exact_mod_cast hk)
  by_cases hkY : k <= Y
  · have hYpos : 0 < (Y : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hY)
    have hlogle : Real.log (k : Real) <= Real.log (Y : Real) :=
      Real.strictMonoOn_log.monotoneOn hkpos hYpos (by exact_mod_cast hkY)
    apply continuousAt_logTrapezoid_of_mem_plateau
    · exact heps
    · linarith
    · linarith
  · have hsucc : Y + 1 <= k := Nat.add_one_le_iff.mpr (Nat.lt_of_not_ge hkY)
    have hsuccpos : 0 < ((Y + 1 : Nat) : Real) := by positivity
    have hlogle : Real.log ((Y + 1 : Nat) : Real) <= Real.log (k : Real) :=
      Real.strictMonoOn_log.monotoneOn hsuccpos hkpos (by exact_mod_cast hsucc)
    apply continuousAt_logTrapezoid_of_gt
    calc
      Real.log (Y : Real) + 2 * integerLogEpsilon Y <
          Real.log (Y : Real) + 4 * integerLogEpsilon Y := by linarith
      _ = Real.log ((Y + 1 : Nat) : Real) := by
        rw [integerLogEpsilon, integerLogGap]
        ring
      _ <= Real.log (k : Real) := hlogle
private theorem integerLogCutoff_indicator (Y k : Nat) (hY : 1 <= Y)
    (hk : 1 <= k) :
    integerLogCutoff Y (Real.log (k : Real)) = if k <= Y then 1 else 0 := by
  split_ifs with hkY
  · exact integerLogCutoff_eq_one Y k hY hk hkY
  · exact integerLogCutoff_eq_zero Y k hY
      (Nat.add_one_le_iff.mpr (Nat.lt_of_not_ge hkY))
private theorem integerLogCutoff_fourier_inversion (Y k : Nat) (hY : 1 <= Y)
    (hk : 1 <= k) :
    integerLogCutoff Y (Real.log (k : Real)) =
      ∫ xi : Real, Real.fourierChar (xi * Real.log (k : Real)) •
        𝓕 (integerLogCutoff Y) xi := by
  exact logTrapezoid_fourier_inversion
    (integerLogEpsilon Y) (Real.log (Y : Real)) (Real.log (k : Real))
    (integerLogEpsilon_pos Y hY) (log_nat_nonneg Y hY)
    (continuousAt_integerLogCutoff Y k hY hk)
private theorem integerIndicator_fourier_representation (Y k : Nat) (hY : 1 <= Y)
    (hk : 1 <= k) :
    (if k <= Y then 1 else 0 : Complex) =
      ∫ xi : Real, Real.fourierChar (xi * Real.log (k : Real)) •
        𝓕 (integerLogCutoff Y) xi := by
  rw [← integerLogCutoff_fourier_inversion Y k hY hk]
  exact (integerLogCutoff_indicator Y k hY hk).symm
private theorem fourier_integerLogCutoff_integrable (Y : Nat) (hY : 1 <= Y) :
    Integrable (𝓕 (integerLogCutoff Y)) := by
  exact fourier_logTrapezoid_integrable
    (integerLogEpsilon Y) (Real.log (Y : Real))
    (integerLogEpsilon_pos Y hY) (log_nat_nonneg Y hY)
private theorem one_div_succ_le_integerLogGap (Y : Nat) (hY : 1 <= Y) :
    1 / ((Y : Real) + 1) <= integerLogGap Y := by
  have hYpos : 0 < (Y : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hY)
  have hgap : integerLogGap Y = Real.log (1 + ((Y : Real))⁻¹) := by
    rw [integerLogGap, ← Real.log_div (by positivity) hYpos.ne']
    congr 1
    push_cast
    field_simp [hYpos.ne']
  rw [hgap]
  apply (show 1 / ((Y : Real) + 1) <=
    2 * ((Y : Real))⁻¹ / (((Y : Real))⁻¹ + 2) by
      field_simp [hYpos.ne']
      nlinarith).trans
  exact Real.le_log_one_add_of_nonneg (inv_nonneg.mpr hYpos.le)
private theorem integerLogCutoff_ratio_le (Y : Nat) (hY : 1 <= Y) :
    (Real.log (Y : Real) + 3 * integerLogEpsilon Y) / integerLogEpsilon Y <=
      7 * ((Y : Real) + 1) ^ 2 := by
  let y : Real := Y
  let gap : Real := integerLogGap Y
  have hy : 1 <= y := by
    dsimp [y]
    exact_mod_cast hY
  have hypos : 0 < y := zero_lt_one.trans_le hy
  have hgap : 0 < gap := by exact integerLogGap_pos Y hY
  have hgapLower : 1 / (y + 1) <= gap := by
    simpa [y, gap] using one_div_succ_le_integerLogGap Y hY
  have hgapInv : gap⁻¹ <= y + 1 := by
    have h := (inv_le_inv₀ hgap (one_div_pos.mpr (by linarith))).2 hgapLower
    simpa [one_div] using h
  have hlogle : Real.log y <= y :=
    (Real.log_le_sub_one_of_pos hypos).trans (by linarith)
  have hproduct : Real.log y * gap⁻¹ <= y * (y + 1) := by
    exact mul_le_mul hlogle hgapInv (inv_nonneg.mpr hgap.le) hypos.le
  have hratio :
      (Real.log y + 3 * (gap / 4)) / (gap / 4) =
        4 * (Real.log y * gap⁻¹) + 3 := by
    field_simp [hgap.ne']
  change (Real.log y + 3 * (gap / 4)) / (gap / 4) <= 7 * (y + 1) ^ 2
  rw [hratio]
  nlinarith [sq_nonneg (y + 1)]
private theorem log_integerLogCutoff_ratio_le (Y : Nat) (hY : 1 <= Y) :
    Real.log ((Real.log (Y : Real) + 3 * integerLogEpsilon Y) /
      integerLogEpsilon Y) <= 6 + 2 * Real.log ((Y : Real) + 1) := by
  have heps := integerLogEpsilon_pos Y hY
  have hL := log_nat_nonneg Y hY
  have hratioPos : 0 <
      (Real.log (Y : Real) + 3 * integerLogEpsilon Y) /
        integerLogEpsilon Y := div_pos (by linarith) heps
  have htargetPos : 0 < 7 * ((Y : Real) + 1) ^ 2 := by positivity
  have hlog := Real.strictMonoOn_log.monotoneOn hratioPos htargetPos
    (integerLogCutoff_ratio_le Y hY)
  have hlogSeven : Real.log (7 : Real) <= 6 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : Real) < 7 by norm_num)
    norm_num at h ⊢
    exact h
  calc
    Real.log ((Real.log (Y : Real) + 3 * integerLogEpsilon Y) /
        integerLogEpsilon Y) <= Real.log (7 * ((Y : Real) + 1) ^ 2) := hlog
    _ = Real.log 7 + 2 * Real.log ((Y : Real) + 1) := by
      rw [Real.log_mul (by norm_num : Ne (7 : Real) 0)
        (by positivity : Ne (((Y : Real) + 1) ^ 2) 0)]
      rw [Real.log_pow]
      norm_num
    _ <= 6 + 2 * Real.log ((Y : Real) + 1) := by linarith
end BombieriVinogradov.LogCutoff
end
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset MeasureTheory Real Set
open scoped BigOperators FourierTransform
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.LogCutoff
private theorem positiveCharacterSum_eq_sum_nat (a : Nat -> Complex) (M q : Nat)
    (chi : DirichletCharacter Complex q) :
    positiveCharacterSum a M q chi =
      ∑ m ∈ Icc 1 M, a m * chi (m : ZMod q) := by
  unfold positiveCharacterSum intervalCharacterSum
  apply Finset.sum_bij (fun n _ => n.toNat)
  · intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hnpos : (0 : Int) < n := by omega
    have hnle : n <= (M : Int) := by omega
    simp only [Finset.mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr fun hzero =>
        (not_le_of_gt hnpos) (Int.toNat_eq_zero.mp hzero)
    · have hcast : (n.toNat : Int) <= (M : Int) := by
        simpa [Int.toNat_of_nonneg hnpos.le] using hnle
      exact_mod_cast hcast
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_Ioc] at hn₁ hn₂
    have hn₁pos : (0 : Int) < n₁ := by omega
    have hn₂pos : (0 : Int) < n₂ := by omega
    calc
      n₁ = (n₁.toNat : Int) := (Int.toNat_of_nonneg hn₁pos.le).symm
      _ = (n₂.toNat : Int) := by exact_mod_cast heq
      _ = n₂ := Int.toNat_of_nonneg hn₂pos.le
  · intro m hm
    refine ⟨(m : Int), ?_, ?_⟩
    · simp only [Finset.mem_Ioc]
      constructor
      · exact_mod_cast (show 0 < m from (Finset.mem_Icc.mp hm).1)
      · simpa using (show (m : Int) <= (M : Int) by
          exact_mod_cast (Finset.mem_Icc.mp hm).2)
    · simp
  · intro n hn
    have hnpos : (0 : Int) <= n := by
      have := Finset.mem_Ioc.mp hn
      omega
    rw [show n = (n.toNat : Int) by exact (Int.toNat_of_nonneg hnpos).symm]
    simp [positiveIntervalCoefficients]
private theorem positiveCoefficientMass_eq_coefficientMass (a : Nat -> Complex) (M : Nat) :
    positiveCoefficientMass a M = coefficientMass a M := by
  unfold positiveCoefficientMass coefficientMass
  apply Finset.sum_bij (fun n _ => n.toNat)
  · intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hnpos : (0 : Int) < n := by omega
    have hnle : n <= (M : Int) := by omega
    simp only [Finset.mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr fun hzero =>
        (not_le_of_gt hnpos) (Int.toNat_eq_zero.mp hzero)
    · have hcast : (n.toNat : Int) <= (M : Int) := by
        simpa [Int.toNat_of_nonneg hnpos.le] using hnle
      exact_mod_cast hcast
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_Ioc] at hn₁ hn₂
    have hn₁pos : (0 : Int) < n₁ := by omega
    have hn₂pos : (0 : Int) < n₂ := by omega
    calc
      n₁ = (n₁.toNat : Int) := (Int.toNat_of_nonneg hn₁pos.le).symm
      _ = (n₂.toNat : Int) := by exact_mod_cast heq
      _ = n₂ := Int.toNat_of_nonneg hn₂pos.le
  · intro m hm
    refine ⟨(m : Int), ?_, ?_⟩
    · simp only [Finset.mem_Ioc]
      constructor
      · exact_mod_cast (show 0 < m from (Finset.mem_Icc.mp hm).1)
      · simpa using (show (m : Int) <= (M : Int) by
          exact_mod_cast (Finset.mem_Icc.mp hm).2)
    · simp
  · intro n hn
    simp [positiveIntervalCoefficients]
private theorem norm_fourierTwist (xi : Real) (a : Nat -> Complex) (m : Nat) :
    ‖fourierTwist xi a m‖ = ‖a m‖ := by
  simp [fourierTwist, Circle.norm_smul]
private theorem coefficientMass_fourierTwist (xi : Real) (a : Nat -> Complex) (M : Nat) :
    coefficientMass (fourierTwist xi a) M = coefficientMass a M := by
  simp [coefficientMass, norm_fourierTwist]
private theorem positiveCoefficientMass_fourierTwist
    (xi : Real) (a : Nat -> Complex) (M : Nat) :
    positiveCoefficientMass (fourierTwist xi a) M = positiveCoefficientMass a M := by
  rw [positiveCoefficientMass_eq_coefficientMass,
    coefficientMass_fourierTwist,
    positiveCoefficientMass_eq_coefficientMass]
private theorem fourierChar_log_mul (xi : Real) (m n : Nat)
    (hm : 1 <= m) (hn : 1 <= n) :
    Real.fourierChar (xi * Real.log ((m * n : Nat) : Real)) =
      Real.fourierChar (xi * Real.log (m : Real)) *
        Real.fourierChar (xi * Real.log (n : Real)) := by
  have hm0 : Ne (m : Real) 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hm))
  have hn0 : Ne (n : Real) 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))
  push_cast
  rw [Real.log_mul hm0 hn0]
  rw [mul_add, AddChar.map_add_eq_mul]
private theorem bilinearCharacterProduct_fourierTwist (xi : Real)
    (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) :
    bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b) M N q chi =
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        Real.fourierChar (xi * Real.log ((m * n : Nat) : Real)) •
          (a m * b n * chi ((m * n : Nat) : ZMod q)) := by
  rw [bilinearCharacterProduct, positiveCharacterSum_eq_sum_nat,
    positiveCharacterSum_eq_sum_nat]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  have hm1 : 1 <= m := (Finset.mem_Icc.mp hm).1
  have hn1 : 1 <= n := (Finset.mem_Icc.mp hn).1
  have hchi : chi ((m * n : Nat) : ZMod q) =
      chi (m : ZMod q) * chi (n : ZMod q) := by
    rw [show ((m * n : Nat) : ZMod q) = (m : ZMod q) * (n : ZMod q) by
      push_cast
      rfl]
    exact map_mul chi _ _
  rw [fourierChar_log_mul xi m n hm1 hn1]
  simp only [fourierTwist, Circle.smul_def, hchi, Circle.coe_mul]
  ring
private theorem fourierCutoffTerm_integrable (Y k : Nat) (hY : 1 <= Y)
    (c : Complex) :
    Integrable (fun xi : Real =>
      (Real.fourierChar (xi * Real.log (k : Real)) •
        𝓕 (integerLogCutoff Y) xi) * c) := by
  have hcontinuous : Continuous (fun xi : Real =>
      Real.fourierChar (xi * Real.log (k : Real))) := by
    fun_prop
  have hfourier := fourier_integerLogCutoff_integrable Y hY
  have hproduct : Integrable (fun xi : Real =>
      Real.fourierChar (xi * Real.log (k : Real)) •
        𝓕 (integerLogCutoff Y) xi) := by
    simp_rw [← integrable_norm_iff
      (hcontinuous.aestronglyMeasurable.fun_smul hfourier.1),
      Circle.norm_smul]
    exact hfourier.norm
  exact hproduct.mul_const c
private theorem restrictedBilinearCharacterSum_fourier (a b : Nat -> Complex)
    (M N Y q : Nat) (chi : DirichletCharacter Complex q) (hY : 1 <= Y) :
    restrictedBilinearCharacterSum a b M N Y q chi =
      ∫ xi : Real, 𝓕 (integerLogCutoff Y) xi *
        bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
          M N q chi := by
  rw [restrictedBilinearCharacterSum]
  calc
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        if m * n <= Y then a m * b n * chi ((m * n : Nat) : ZMod q) else 0) =
        ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
          (if m * n <= Y then 1 else 0 : Complex) *
            (a m * b n * chi ((m * n : Nat) : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      split_ifs <;> simp
    _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
          (∫ xi : Real,
            Real.fourierChar (xi * Real.log ((m * n : Nat) : Real)) •
              𝓕 (integerLogCutoff Y) xi) *
            (a m * b n * chi ((m * n : Nat) : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      rw [integerIndicator_fourier_representation Y (m * n) hY]
      exact Nat.mul_pos (Nat.zero_lt_of_lt (Finset.mem_Icc.mp hm).1)
        (Nat.zero_lt_of_lt (Finset.mem_Icc.mp hn).1)
    _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
          ∫ xi : Real,
            (Real.fourierChar (xi * Real.log ((m * n : Nat) : Real)) •
              𝓕 (integerLogCutoff Y) xi) *
              (a m * b n * chi ((m * n : Nat) : ZMod q)) := by
      simp_rw [integral_mul_const]
    _ = ∫ xi : Real, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
          (Real.fourierChar (xi * Real.log ((m * n : Nat) : Real)) •
            𝓕 (integerLogCutoff Y) xi) *
            (a m * b n * chi ((m * n : Nat) : ZMod q)) := by
      rw [integral_finsetSum]
      · congr 1
        funext m
        rw [integral_finsetSum]
        intro n hn
        exact fourierCutoffTerm_integrable Y (m * n) hY _
      · intro m hm
        exact integrable_finsetSum (Icc 1 N) (fun n hn =>
          fourierCutoffTerm_integrable Y (m * n) hY _)
    _ = ∫ xi : Real, 𝓕 (integerLogCutoff Y) xi *
        bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
          M N q chi := by
      apply integral_congr_ae
      filter_upwards with xi
      rw [bilinearCharacterProduct_fourierTwist]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Circle.smul_def]
      ring
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset MeasureTheory Real Set
open scoped BigOperators FourierTransform
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LogCutoff
private theorem integerLogGap_eq_log_ratio (Y : Nat) (hY : 1 <= Y) :
    integerLogGap Y = Real.log (((Y + 1 : Nat) : Real) / (Y : Real)) := by
  have hY0 : Ne (Y : Real) 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hY))
  rw [integerLogGap, Real.log_div (by positivity) hY0]
private theorem integerLogEpsilon_antitone {Y X : Nat} (hY : 1 <= Y) (hYX : Y <= X) :
    integerLogEpsilon X <= integerLogEpsilon Y := by
  have hX : 1 <= X := hY.trans hYX
  have hYpos : 0 < (Y : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hY)
  have hXpos : 0 < (X : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hX)
  have hratio : (((X + 1 : Nat) : Real) / (X : Real)) <=
      (((Y + 1 : Nat) : Real) / (Y : Real)) := by
    rw [div_le_div_iff₀ hXpos hYpos]
    push_cast
    nlinarith [show (Y : Real) <= (X : Real) by exact_mod_cast hYX]
  have hratioPos : 0 < (((X + 1 : Nat) : Real) / (X : Real)) := by positivity
  have hlog := Real.log_le_log hratioPos hratio
  rw [← integerLogGap_eq_log_ratio X hX,
    ← integerLogGap_eq_log_ratio Y hY] at hlog
  unfold integerLogEpsilon
  linarith
private theorem integerLogAmplitude_monotone {Y X : Nat}
    (hY : 1 <= Y) (hYX : Y <= X) :
    Real.log (Y : Real) + 3 * integerLogEpsilon Y <=
      Real.log (X : Real) + 3 * integerLogEpsilon X := by
  have hX : 1 <= X := hY.trans hYX
  have hYpos : 0 < (Y : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hY)
  have hXpos : 0 < (X : Real) := by exact_mod_cast (Nat.zero_lt_of_lt hX)
  have hlogY : Real.log (Y : Real) <= Real.log (X : Real) :=
    Real.strictMonoOn_log.monotoneOn hYpos hXpos (by exact_mod_cast hYX)
  have hlogSucc : Real.log ((Y + 1 : Nat) : Real) <=
      Real.log ((X + 1 : Nat) : Real) := by
    exact Real.strictMonoOn_log.monotoneOn
      (show 0 < ((Y + 1 : Nat) : Real) by positivity)
      (show 0 < ((X + 1 : Nat) : Real) by positivity)
      (by exact_mod_cast Nat.add_le_add_right hYX 1)
  unfold integerLogEpsilon integerLogGap
  linarith
private theorem norm_fourier_integerLogCutoff_le_commonSpectralMajorant
    {Y X : Nat} (hY : 1 <= Y) (hYX : Y <= X) (xi : Real) :
    ‖𝓕 (integerLogCutoff Y) xi‖ <=
      spectralMajorant
        (Real.log (X : Real) + 3 * integerLogEpsilon X)
        (integerLogEpsilon X) xi := by
  let A : Real := Real.log (X : Real) + 3 * integerLogEpsilon X
  let eps : Real := integerLogEpsilon X
  have hX : 1 <= X := hY.trans hYX
  have hepsY := integerLogEpsilon_pos Y hY
  have heps : 0 < eps := by simpa [eps] using integerLogEpsilon_pos X hX
  have hLY := log_nat_nonneg Y hY
  have hA : 0 < A := by
    dsimp [A, eps]
    linarith [integerLogEpsilon_pos X hX, log_nat_nonneg X hX]
  have hepsA : eps <= A := by
    dsimp [A, eps]
    linarith [integerLogEpsilon_pos X hX, log_nat_nonneg X hX]
  have hAmplitude : Real.log (Y : Real) + 3 * integerLogEpsilon Y <= A := by
    simpa [A] using integerLogAmplitude_monotone hY hYX
  have hepsOrder : eps <= integerLogEpsilon Y := by
    simpa [eps] using integerLogEpsilon_antitone hY hYX
  have hinvle : A⁻¹ <= eps⁻¹ := (inv_le_inv₀ hA heps).2 hepsA
  have hpi : 1 <= Real.pi := by nlinarith [Real.one_le_pi_div_two]
  change ‖𝓕 (logTrapezoid (integerLogEpsilon Y)
    (Real.log (Y : Real))) xi‖ <= spectralMajorant A eps xi
  by_cases hcenter : |xi| <= A⁻¹
  · have hcenterMem : |xi| ∈ Icc (0 : Real) A⁻¹ := ⟨abs_nonneg xi, hcenter⟩
    have hmiddleNot : |xi| ∉ Ioc A⁻¹ eps⁻¹ := fun hmem =>
      (not_lt_of_ge hcenter) hmem.1
    have htailNot : |xi| ∉ Ioi eps⁻¹ := fun hmem =>
      (not_lt_of_ge (hcenter.trans hinvle)) hmem
    have hbound := norm_fourier_logTrapezoid_le_length
      (integerLogEpsilon Y) (Real.log (Y : Real)) xi hepsY hLY
    rw [spectralMajorant]
    simpa [positiveSpectralMajorant, centerMajorant, middleMajorant,
      tailMajorant, hcenterMem, hmiddleNot, htailNot] using hbound.trans hAmplitude
  · have hAxi : A⁻¹ < |xi| := lt_of_not_ge hcenter
    by_cases hmiddle : |xi| <= eps⁻¹
    · have hmiddleMem : |xi| ∈ Ioc A⁻¹ eps⁻¹ := ⟨hAxi, hmiddle⟩
      have hcenterNot : |xi| ∉ Icc (0 : Real) A⁻¹ := fun hmem =>
        (not_lt_of_ge hmem.2) hAxi
      have htailNot : |xi| ∉ Ioi eps⁻¹ := fun hmem =>
        (not_lt_of_ge hmiddle) hmem
      have hy : 0 < |xi| := (inv_pos.mpr hA).trans hAxi
      have hxi : Ne xi 0 := abs_pos.mp hy
      have hpiBound : 1 / (Real.pi * |xi|) <= |xi|⁻¹ := by
        have hyMul : |xi| <= Real.pi * |xi| := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi hy.le
        simpa only [one_div] using one_div_le_one_div_of_le hy hyMul
      have hbound := (norm_fourier_logTrapezoid_le_inv
        (integerLogEpsilon Y) (Real.log (Y : Real)) xi hepsY hLY hxi).trans hpiBound
      rw [spectralMajorant]
      simpa [positiveSpectralMajorant, centerMajorant, middleMajorant,
        tailMajorant, hcenterNot, hmiddleMem, htailNot] using hbound
    · have htail : eps⁻¹ < |xi| := lt_of_not_ge hmiddle
      have htailMem : |xi| ∈ Ioi eps⁻¹ := htail
      have hcenterNot : |xi| ∉ Icc (0 : Real) A⁻¹ := fun hmem =>
        (not_lt_of_ge hmem.2) hAxi
      have hmiddleNot : |xi| ∉ Ioc A⁻¹ eps⁻¹ := fun hmem =>
        (not_lt_of_ge hmem.2) htail
      have hy : 0 < |xi| := (inv_pos.mpr heps).trans htail
      have hxi : Ne xi 0 := abs_pos.mp hy
      have hpiSq : 1 <= Real.pi ^ 2 := by nlinarith
      have hden : eps * |xi| ^ 2 <=
          integerLogEpsilon Y * Real.pi ^ 2 * |xi| ^ 2 := by
        calc
          eps * |xi| ^ 2 <= integerLogEpsilon Y * |xi| ^ 2 :=
            mul_le_mul_of_nonneg_right hepsOrder (sq_nonneg _)
          _ = (integerLogEpsilon Y * |xi| ^ 2) * 1 := by ring
          _ <= (integerLogEpsilon Y * |xi| ^ 2) * Real.pi ^ 2 :=
            mul_le_mul_of_nonneg_left hpiSq
              (mul_nonneg hepsY.le (sq_nonneg _))
          _ = integerLogEpsilon Y * Real.pi ^ 2 * |xi| ^ 2 := by ring
      have hdenPos : 0 < eps * |xi| ^ 2 := mul_pos heps (sq_pos_of_pos hy)
      have hpiBound :
          1 / (integerLogEpsilon Y * Real.pi ^ 2 * |xi| ^ 2) <=
            1 / (eps * |xi| ^ 2) := by
        exact one_div_le_one_div_of_le hdenPos hden
      have hrpow : |xi| ^ (-2 : Real) = (|xi| ^ 2)⁻¹ := by
        calc
          |xi| ^ (-2 : Real) = |xi| ^ (-2 : Int) :=
            Real.rpow_neg_natCast |xi| 2
          _ = (|xi| ^ 2)⁻¹ := by norm_num [zpow_neg]
      have halgebra : 1 / (eps * |xi| ^ 2) =
          eps⁻¹ * |xi| ^ (-2 : Real) := by
        rw [hrpow]
        field_simp [heps.ne', abs_ne_zero.mpr hxi]
      have hbound := (norm_fourier_logTrapezoid_le_inv_sq
        (integerLogEpsilon Y) (Real.log (Y : Real)) xi hepsY hLY hxi).trans hpiBound
      rw [spectralMajorant]
      simpa [positiveSpectralMajorant, centerMajorant, middleMajorant,
        tailMajorant, hcenterNot, hmiddleNot, htailMem, halgebra, mul_comm] using hbound
private theorem spectralMajorant_nonneg (A eps xi : Real)
    (hA : 0 <= A) (heps : 0 <= eps) :
    0 <= spectralMajorant A eps xi := by
  rw [spectralMajorant, positiveSpectralMajorant, centerMajorant,
    middleMajorant, tailMajorant]
  simp only [Pi.add_apply, Set.indicator_apply]
  split_ifs <;> positivity
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset MeasureTheory Real Set
open scoped BigOperators FourierTransform
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.LogCutoff
private theorem norm_positiveCharacterSum_fourierTwist_le (xi : Real)
    (a : Nat -> Complex) (M q : Nat) (chi : DirichletCharacter Complex q) :
    ‖positiveCharacterSum (fourierTwist xi a) M q chi‖ <=
      ∑ m ∈ Icc 1 M, ‖a m‖ := by
  rw [positiveCharacterSum_eq_sum_nat]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [norm_mul, norm_fourierTwist]
  exact mul_le_of_le_one_right (norm_nonneg _) (chi.norm_le_one _)
private theorem norm_bilinearCharacterProduct_fourierTwist_le (xi : Real)
    (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) :
    ‖bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
      M N q chi‖ <=
      (∑ m ∈ Icc 1 M, ‖a m‖) * (∑ n ∈ Icc 1 N, ‖b n‖) := by
  rw [bilinearCharacterProduct, norm_mul]
  exact mul_le_mul
    (norm_positiveCharacterSum_fourierTwist_le xi a M q chi)
    (norm_positiveCharacterSum_fourierTwist_le xi b N q chi)
    (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
private theorem continuous_bilinearCharacterProduct_fourierTwist
    (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) :
    Continuous (fun xi : Real =>
      bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
        M N q chi) := by
  rw [show (fun xi : Real =>
      bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
        M N q chi) = fun xi : Real =>
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        Real.fourierChar (xi * Real.log ((m * n : Nat) : Real)) •
          (a m * b n * chi ((m * n : Nat) : ZMod q)) by
    funext xi
    exact bilinearCharacterProduct_fourierTwist xi a b M N q chi]
  fun_prop
private theorem commonSpectralBilinearIntegrable (X : Nat) (hX : 1 <= X)
    (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) :
    Integrable (fun xi : Real =>
      spectralMajorant
          (Real.log (X : Real) + 3 * integerLogEpsilon X)
          (integerLogEpsilon X) xi *
        ‖bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
          M N q chi‖) := by
  have heps := integerLogEpsilon_pos X hX
  have hA : 0 < Real.log (X : Real) + 3 * integerLogEpsilon X := by
    linarith [log_nat_nonneg X hX]
  have hmajorant := spectralMajorant_integrable
    (Real.log (X : Real) + 3 * integerLogEpsilon X)
    (integerLogEpsilon X) hA heps
  have hmeas : AEStronglyMeasurable (fun xi : Real =>
      ‖bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
        M N q chi‖) :=
    (continuous_bilinearCharacterProduct_fourierTwist a b M N q chi).norm
      |>.aestronglyMeasurable
  exact hmajorant.mul_bdd hmeas (Filter.Eventually.of_forall fun xi =>
    by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        norm_bilinearCharacterProduct_fourierTwist_le xi a b M N q chi)
private theorem fourierBilinearIntegrable (Y : Nat) (hY : 1 <= Y)
    (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) :
    Integrable (fun xi : Real =>
      𝓕 (integerLogCutoff Y) xi *
        bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
          M N q chi) := by
  have hfourier := fourier_integerLogCutoff_integrable Y hY
  have hmeas : AEStronglyMeasurable (fun xi : Real =>
      bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
        M N q chi) :=
    (continuous_bilinearCharacterProduct_fourierTwist a b M N q chi)
      |>.aestronglyMeasurable
  exact hfourier.mul_bdd hmeas (Filter.Eventually.of_forall fun xi =>
    norm_bilinearCharacterProduct_fourierTwist_le xi a b M N q chi)
private theorem maximalBilinearNorm_le_commonIntegral
    (X M N : Nat) (a b : Nat -> Complex) (q : Nat)
    (chi : DirichletCharacter Complex q) (hX : 2 <= X) :
    maximalBilinearNorm a b M N X chi <=
      ∫ xi : Real,
        spectralMajorant
            (Real.log (X : Real) + 3 * integerLogEpsilon X)
            (integerLogEpsilon X) xi *
          ‖bilinearCharacterProduct (fourierTwist xi a) (fourierTwist xi b)
            M N q chi‖ := by
  have hX1 : 1 <= X := le_trans (by norm_num) hX
  have hepsX := integerLogEpsilon_pos X hX1
  have hAX : 0 <= Real.log (X : Real) + 3 * integerLogEpsilon X := by
    have := log_nat_nonneg X hX1
    positivity
  unfold maximalBilinearNorm
  apply Finset.sup'_le (by simp) _
  intro Y hYrange
  have hYX : Y <= X := Nat.le_of_lt_succ (Finset.mem_range.mp hYrange)
  by_cases hYzero : Y = 0
  · subst Y
    have hrestricted : restrictedBilinearCharacterSum a b M N 0 q chi = 0 := by
      rw [restrictedBilinearCharacterSum]
      apply Finset.sum_eq_zero
      intro m hm
      apply Finset.sum_eq_zero
      intro n hn
      have hmpos : 0 < m := Nat.zero_lt_of_lt (Finset.mem_Icc.mp hm).1
      have hnpos : 0 < n := Nat.zero_lt_of_lt (Finset.mem_Icc.mp hn).1
      simp [Nat.not_le_of_lt (Nat.mul_pos hmpos hnpos)]
    rw [hrestricted, norm_zero]
    apply integral_nonneg
    intro xi
    exact mul_nonneg (spectralMajorant_nonneg _ _ _ hAX hepsX.le) (norm_nonneg _)
  · have hY1 : 1 <= Y := Nat.one_le_iff_ne_zero.mpr hYzero
    rw [restrictedBilinearCharacterSum_fourier a b M N Y q chi hY1]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono
      (fourierBilinearIntegrable Y hY1 a b M N q chi).norm
      (commonSpectralBilinearIntegrable X hX1 a b M N q chi)
    intro xi
    simpa only [norm_mul] using
      mul_le_mul_of_nonneg_right
        (norm_fourier_integerLogCutoff_le_commonSpectralMajorant hY1 hYX xi)
        (norm_nonneg (bilinearCharacterProduct
          (fourierTwist xi a) (fourierTwist xi b) M N q chi))
private theorem commonSpectralTwistedMeanIntegrable (X M N Q : Nat)
    (a b : Nat -> Complex) (hX : 1 <= X) :
    Integrable (fun xi : Real =>
      spectralMajorant
          (Real.log (X : Real) + 3 * integerLogEpsilon X)
          (integerLogEpsilon X) xi *
        twistedBilinearMean xi a b M N Q) := by
  unfold twistedBilinearMean
  simpa only [Finset.mul_sum] using
    integrable_finsetSum (Icc 1 Q) (fun q hq => by
      exact integrable_finsetSum (primitiveCharacters q) (fun chi hchi => by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          (commonSpectralBilinearIntegrable X hX a b M N q chi).const_mul
            ((q : Real) / (q.totient : Real))))
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset MeasureTheory Real Set
open scoped BigOperators FourierTransform
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.LogCutoff
private theorem weightedMaximalBilinear_le_commonIntegral
    (X M N Q : Nat) (a b : Nat -> Complex) (hX : 2 <= X) :
    ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          maximalBilinearNorm a b M N X chi <=
      ∫ xi : Real,
        spectralMajorant
            (Real.log (X : Real) + 3 * integerLogEpsilon X)
            (integerLogEpsilon X) xi *
          twistedBilinearMean xi a b M N Q := by
  calc
    (∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          maximalBilinearNorm a b M N X chi) <=
        ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q,
            ∫ xi : Real,
              spectralMajorant
                  (Real.log (X : Real) + 3 * integerLogEpsilon X)
                  (integerLogEpsilon X) xi *
                ‖bilinearCharacterProduct
                  (fourierTwist xi a) (fourierTwist xi b) M N q chi‖ := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum
        intro chi hchi
        exact maximalBilinearNorm_le_commonIntegral X M N a b q chi hX
      · positivity
    _ = ∫ xi : Real,
        spectralMajorant
            (Real.log (X : Real) + 3 * integerLogEpsilon X)
            (integerLogEpsilon X) xi *
          twistedBilinearMean xi a b M N Q := by
      unfold twistedBilinearMean
      symm
      calc
        (∫ xi : Real,
            spectralMajorant
                (Real.log (X : Real) + 3 * integerLogEpsilon X)
                (integerLogEpsilon X) xi *
              ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
                ∑ chi ∈ primitiveCharacters q,
                  ‖bilinearCharacterProduct
                    (fourierTwist xi a) (fourierTwist xi b) M N q chi‖) =
            ∫ xi : Real,
              ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
                ∑ chi ∈ primitiveCharacters q,
                  spectralMajorant
                      (Real.log (X : Real) + 3 * integerLogEpsilon X)
                      (integerLogEpsilon X) xi *
                    ‖bilinearCharacterProduct
                      (fourierTwist xi a) (fourierTwist xi b) M N q chi‖ := by
          apply integral_congr_ae
          filter_upwards with xi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q hq
          rw [← Finset.mul_sum]
          ring
        _ = ∑ q ∈ Icc 1 Q,
              ∫ xi : Real, ((q : Real) / (q.totient : Real)) *
                ∑ chi ∈ primitiveCharacters q,
                  spectralMajorant
                      (Real.log (X : Real) + 3 * integerLogEpsilon X)
                      (integerLogEpsilon X) xi *
                    ‖bilinearCharacterProduct
                      (fourierTwist xi a) (fourierTwist xi b) M N q chi‖ := by
          rw [integral_finsetSum]
          intro q hq
          exact (integrable_finsetSum (primitiveCharacters q) (fun chi hchi =>
            commonSpectralBilinearIntegrable X
              (le_trans (by norm_num) hX) a b M N q chi)).const_mul _
        _ = ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
              ∑ chi ∈ primitiveCharacters q,
                ∫ xi : Real,
                  spectralMajorant
                      (Real.log (X : Real) + 3 * integerLogEpsilon X)
                      (integerLogEpsilon X) xi *
                    ‖bilinearCharacterProduct
                      (fourierTwist xi a) (fourierTwist xi b) M N q chi‖ := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [integral_const_mul]
          rw [integral_finsetSum]
          intro chi hchi
          exact commonSpectralBilinearIntegrable X
            (le_trans (by norm_num) hX) a b M N q chi
private theorem weightedMaximalBilinear_le_cutoffFactor
    (X M N Q : Nat) (a b : Nat -> Complex)
    (hX : 2 <= X) (hQ : 1 <= Q) :
    ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          maximalBilinearNorm a b M N X chi <=
      (16 + 4 * Real.log ((X : Real) + 1)) *
        (Real.sqrt (36 * ((M : Real) + (Q : Real) ^ 2) *
            positiveCoefficientMass a M) *
          Real.sqrt (36 * ((N : Real) + (Q : Real) ^ 2) *
            positiveCoefficientMass b N)) := by
  let A : Real := Real.log (X : Real) + 3 * integerLogEpsilon X
  let eps : Real := integerLogEpsilon X
  let K : Real :=
    Real.sqrt (36 * ((M : Real) + (Q : Real) ^ 2) *
        positiveCoefficientMass a M) *
      Real.sqrt (36 * ((N : Real) + (Q : Real) ^ 2) *
        positiveCoefficientMass b N)
  have hX1 : 1 <= X := le_trans (by norm_num) hX
  have heps : 0 < eps := by simpa [eps] using integerLogEpsilon_pos X hX1
  have hA : 0 < A := by
    dsimp [A]
    linarith [log_nat_nonneg X hX1, integerLogEpsilon_pos X hX1]
  have hepsA : eps <= A := by
    dsimp [A, eps]
    linarith [log_nat_nonneg X hX1, integerLogEpsilon_pos X hX1]
  have hK : 0 <= K := by dsimp [K]; positivity
  have hnonmax (xi : Real) : twistedBilinearMean xi a b M N Q <= K := by
    unfold twistedBilinearMean
    simpa only [positiveCoefficientMass_fourierTwist] using
      nonmaximalBilinearLargeSieve M N Q
        (fourierTwist xi a) (fourierTwist xi b) hQ
  have hmajorant := spectralMajorant_integrable A eps hA heps
  have hintegral : ∫ xi : Real, spectralMajorant A eps xi <=
      16 + 4 * Real.log ((X : Real) + 1) := by
    calc
      (∫ xi : Real, spectralMajorant A eps xi) =
          4 + 2 * Real.log (A / eps) :=
        integral_spectralMajorant A eps hA heps hepsA
      _ <= 16 + 4 * Real.log ((X : Real) + 1) := by
        dsimp [A, eps]
        linarith [log_integerLogCutoff_ratio_le X hX1]
  calc
    (∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          maximalBilinearNorm a b M N X chi) <=
        ∫ xi : Real, spectralMajorant A eps xi *
          twistedBilinearMean xi a b M N Q := by
      simpa [A, eps] using
        weightedMaximalBilinear_le_commonIntegral X M N Q a b hX
    _ <= ∫ xi : Real, spectralMajorant A eps xi * K := by
      apply integral_mono
        (by simpa [A, eps] using
          commonSpectralTwistedMeanIntegrable X M N Q a b hX1)
        (hmajorant.mul_const K)
      intro xi
      exact mul_le_mul_of_nonneg_left (hnonmax xi)
        (spectralMajorant_nonneg A eps xi hA.le heps.le)
    _ = (∫ xi : Real, spectralMajorant A eps xi) * K :=
      integral_mul_const K _
    _ <= (16 + 4 * Real.log ((X : Real) + 1)) * K :=
      mul_le_mul_of_nonneg_right hintegral hK
    _ = (16 + 4 * Real.log ((X : Real) + 1)) *
        (Real.sqrt (36 * ((M : Real) + (Q : Real) ^ 2) *
            positiveCoefficientMass a M) *
          Real.sqrt (36 * ((N : Real) + (Q : Real) ^ 2) *
            positiveCoefficientMass b N)) := by rfl
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanIdentity
private theorem typeIILeftKernelCoefficient_nonneg (u m : Nat) :
    0 <= typeIILeftKernelCoefficient u m := by
  unfold typeIILeftKernelCoefficient
  apply Finset.sum_nonneg
  intro factors hfactors
  have hright : Ne factors.2 0 :=
    Nat.right_ne_zero_of_mem_divisorsAntidiagonal hfactors
  by_cases hcutoff : factors.1 <= u
  · simp [hcutoff]
  · simp [hcutoff, ArithmeticFunction.zeta_apply_ne hright,
      ArithmeticFunction.vonMangoldt_nonneg]
private theorem typeIILeftKernelCoefficient_le_log (u m : Nat) :
    typeIILeftKernelCoefficient u m <= Real.log (m : Real) := by
  calc
    typeIILeftKernelCoefficient u m <=
        ∑ factors ∈ Nat.divisorsAntidiagonal m,
          ArithmeticFunction.vonMangoldt factors.1 *
            ((ArithmeticFunction.zeta : ArithmeticFunction Real) factors.2) := by
      unfold typeIILeftKernelCoefficient
      apply Finset.sum_le_sum
      intro factors hfactors
      have hright : Ne factors.2 0 :=
        Nat.right_ne_zero_of_mem_divisorsAntidiagonal hfactors
      by_cases hcutoff : factors.1 <= u
      · simp [hcutoff, ArithmeticFunction.zeta_apply_ne hright,
          ArithmeticFunction.vonMangoldt_nonneg]
      · simp [hcutoff]
    _ = (ArithmeticFunction.vonMangoldt *
        (ArithmeticFunction.zeta : ArithmeticFunction Real)) m := by
      rw [ArithmeticFunction.mul_apply]
    _ = Real.log (m : Real) := by
      rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      rfl
private theorem typeIIKernel_apply_coefficients (u v n : Nat) :
    typeIIKernel u v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        typeIILeftKernelCoefficient u pair.1 *
          (if pair.2 <= v then 0 else
            ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2)) := by
  rw [typeIIKernel_apply]
  rfl
private theorem vaughanS3_eq_typeIICharacterSum (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) :
    vaughanS3 u v Y (fun n => chi (n : ZMod q)) =
      typeIICharacterSum u v Y q chi := by
  unfold vaughanS3 weightedKernelSum
  simp_rw [typeIIKernel_apply_coefficients]
  push_cast
  simp_rw [Finset.sum_mul]
  have hreindex :
      (∑ k ∈ Icc 1 Y, ∑ pair ∈ Nat.divisorsAntidiagonal k,
        (typeIILeftKernelCoefficient u pair.1 : Complex) *
          (((if pair.2 <= v then 0 else
            ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2)) : Real) : Complex) *
              chi (k : ZMod q)) =
        ∑ k ∈ Icc 1 Y, ∑ pair ∈ Nat.divisorsAntidiagonal k,
          (typeIILeftKernelCoefficient u pair.1 : Complex) *
            (((if pair.2 <= v then 0 else
              ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.2)) : Real) : Complex) *
                chi ((pair.1 * pair.2 : Nat) : ZMod q) := by
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro pair hpair
    rw [(Nat.mem_divisorsAntidiagonal.mp hpair).1]
  rw [hreindex]
  have hhyper := sum_divisorsAntidiagonal_Icc_eq_hyperbola
    (fun m n =>
      (typeIILeftKernelCoefficient u m : Complex) *
        (((if n <= v then 0 else
          ((ArithmeticFunction.moebius : ArithmeticFunction Real) n)) : Real) : Complex) *
            chi ((m * n : Nat) : ZMod q)) Y
  rw [hhyper]
  unfold typeIICharacterSum typeIIRightCoefficient
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hcutoff : n <= v <;> simp [hcutoff]
private theorem norm_typeIIBlockLeftCoefficient_le (u M m : Nat) :
    ‖typeIIBlockLeftCoefficient u M m‖ <= Real.log ((2 * M : Nat) : Real) := by
  by_cases hsupport : M < m ∧ m <= 2 * M
  · rw [typeIIBlockLeftCoefficient, if_pos hsupport]
    have hnonneg := typeIILeftKernelCoefficient_nonneg u m
    have hlog := typeIILeftKernelCoefficient_le_log u m
    have hlogMono : Real.log (m : Real) <= Real.log ((2 * M : Nat) : Real) := by
      apply Real.log_le_log
      · exact_mod_cast (show 0 < m by omega)
      · exact_mod_cast hsupport.2
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hlog.trans hlogMono
  · rw [typeIIBlockLeftCoefficient, if_neg hsupport, norm_zero]
    simpa using Real.log_natCast_nonneg (2 * M)
private theorem typeIIBlockLeftCoefficient_mass_le (u M : Nat) :
    coefficientMass (typeIIBlockLeftCoefficient u M) (2 * M) <=
      (2 * M : Nat) * Real.log ((2 * M : Nat) : Real) ^ 2 := by
  unfold coefficientMass
  have hlog : 0 <= Real.log ((2 * M : Nat) : Real) :=
    Real.log_natCast_nonneg (2 * M)
  calc
    ∑ m ∈ Icc 1 (2 * M), ‖typeIIBlockLeftCoefficient u M m‖ ^ 2 <=
        ∑ m ∈ Icc 1 (2 * M),
          Real.log ((2 * M : Nat) : Real) ^ 2 := by
      apply Finset.sum_le_sum
      intro m hm
      nlinarith [norm_nonneg (typeIIBlockLeftCoefficient u M m),
        norm_typeIIBlockLeftCoefficient_le u M m]
    _ = (2 * M : Nat) * Real.log ((2 * M : Nat) : Real) ^ 2 := by simp
private theorem norm_typeIIRightCoefficient_le_one (v n : Nat) :
    ‖typeIIRightCoefficient v n‖ <= 1 := by
  by_cases hcutoff : n <= v
  · simp [typeIIRightCoefficient, hcutoff]
  · rw [typeIIRightCoefficient, if_neg hcutoff]
    rcases ArithmeticFunction.moebius_eq_or n with hzero | hone | hneg
    · simp [hzero]
    · simp [hone]
    · simp [hneg]
private theorem typeIIRightCoefficient_mass_le (v N : Nat) :
    coefficientMass (typeIIRightCoefficient v) N <= (N : Real) := by
  unfold coefficientMass
  calc
    ∑ n ∈ Icc 1 N, ‖typeIIRightCoefficient v n‖ ^ 2 <=
        ∑ n ∈ Icc 1 N, (1 : Real) := by
      apply Finset.sum_le_sum
      intro n hn
      nlinarith [norm_nonneg (typeIIRightCoefficient v n),
        norm_typeIIRightCoefficient_le_one v n]
    _ = (N : Real) := by simp
private theorem typeIIBlockMean_le (u v M N X Q : Nat)
    (hX : 2 <= X) (hQ : 1 <= Q) :
    typeIIBlockMean u v M N X Q <=
      (16 + 4 * Real.log ((X : Real) + 1)) *
        (Real.sqrt (36 * (((2 * M : Nat) : Real) + (Q : Real) ^ 2) *
            (((2 * M : Nat) : Real) * Real.log ((2 * M : Nat) : Real) ^ 2)) *
          Real.sqrt (36 * ((N : Real) + (Q : Real) ^ 2) * (N : Real))) := by
  have hraw := weightedMaximalBilinear_le_cutoffFactor
    X (2 * M) N Q
      (typeIIBlockLeftCoefficient u M) (typeIIRightCoefficient v) hX hQ
  rw [positiveCoefficientMass_eq_coefficientMass,
    positiveCoefficientMass_eq_coefficientMass] at hraw
  unfold typeIIBlockMean
  apply hraw.trans
  have hleft := typeIIBlockLeftCoefficient_mass_le u M
  have hright := typeIIRightCoefficient_mass_le v N
  have hleftFactor : 0 <=
      36 * (((2 * M : Nat) : Real) + (Q : Real) ^ 2) := by positivity
  have hrightFactor : 0 <= 36 * ((N : Real) + (Q : Real) ^ 2) := by positivity
  have hcutoff : 0 <= 16 + 4 * Real.log ((X : Real) + 1) := by
    have : 0 <= Real.log ((X : Real) + 1) := by
      apply Real.log_nonneg
      have hnat : 1 <= X + 1 := by omega
      exact_mod_cast hnat
    positivity
  have hsqrtLeft :
      Real.sqrt (36 * (((2 * M : Nat) : Real) + (Q : Real) ^ 2) *
          coefficientMass (typeIIBlockLeftCoefficient u M) (2 * M)) <=
        Real.sqrt (36 * (((2 * M : Nat) : Real) + (Q : Real) ^ 2) *
          (((2 * M : Nat) : Real) * Real.log ((2 * M : Nat) : Real) ^ 2)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hleft hleftFactor
  have hsqrtRight :
      Real.sqrt (36 * ((N : Real) + (Q : Real) ^ 2) *
          coefficientMass (typeIIRightCoefficient v) N) <=
        Real.sqrt (36 * ((N : Real) + (Q : Real) ^ 2) * (N : Real)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hright hrightFactor
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hsqrtLeft hsqrtRight (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hcutoff
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanIdentity
private theorem dyadicExponent_mem_for {m X : Nat} (hm : 2 <= m) (hmX : m <= X) :
    let k := Nat.log 2 (m - 1)
    k ∈ dyadicExponentSet X ∧ 2 ^ k < m ∧ m <= 2 * 2 ^ k := by
  let k := Nat.log 2 (m - 1)
  have hmSub : Ne (m - 1) 0 := by omega
  have hpowLower : 2 ^ k <= m - 1 := by
    exact Nat.pow_log_le_self 2 hmSub
  have hpowUpper : m - 1 < 2 ^ (k + 1) := by
    simpa [k] using Nat.lt_pow_succ_log_self Nat.one_lt_two (m - 1)
  have hlogMono : k <= Nat.log 2 X := by
    apply Nat.log_mono_right
    omega
  have hsubLt : m - 1 < m := Nat.sub_lt (by omega) (by omega)
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hlogMono), ?_, ?_⟩
  · exact hpowLower.trans_lt hsubLt
  · have hmEq : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    have hmle : m <= 2 ^ (k + 1) := by
      rw [← hmEq]
      exact Nat.succ_le_iff.mpr hpowUpper
    simpa [pow_succ, mul_comm] using hmle
private theorem dyadicExponent_unique {k m : Nat}
    (hblock : 2 ^ k < m ∧ m <= 2 * 2 ^ k) :
    Nat.log 2 (m - 1) = k := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · have hsubLt : m - 1 < m := Nat.sub_lt (by omega) (by omega)
    simpa [pow_succ, mul_comm] using hsubLt.trans_le hblock.2
private theorem typeIILeftKernelCoefficient_eq_zero_of_le {u m : Nat} (hmu : m <= u) :
    typeIILeftKernelCoefficient u m = 0 := by
  unfold typeIILeftKernelCoefficient
  apply Finset.sum_eq_zero
  intro factors hfactors
  have hright : 0 < factors.2 := Nat.pos_of_ne_zero
    (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hfactors)
  have hproduct := (Nat.mem_divisorsAntidiagonal.mp hfactors).1
  have hleft : factors.1 <= m := by
    calc
      factors.1 <= factors.1 * factors.2 :=
        Nat.le_mul_of_pos_right factors.1 hright
      _ = m := hproduct
  simp [hleft.trans hmu]
private theorem sum_typeIIBlockLeftCoefficient_eq (u X m : Nat)
    (hu : 1 <= u) (hmX : m <= X) :
    ∑ k ∈ dyadicExponentSet X, typeIIBlockLeftCoefficient u (2 ^ k) m =
      (typeIILeftKernelCoefficient u m : Complex) := by
  by_cases hmu : m <= u
  · have hzero := typeIILeftKernelCoefficient_eq_zero_of_le hmu
    simp [typeIIBlockLeftCoefficient, hzero]
  · have hm : 2 <= m := by omega
    let k₀ := Nat.log 2 (m - 1)
    have hk₀Data := dyadicExponent_mem_for hm hmX
    change k₀ ∈ dyadicExponentSet X ∧ 2 ^ k₀ < m ∧ m <= 2 * 2 ^ k₀ at hk₀Data
    rw [Finset.sum_eq_single k₀]
    · rw [typeIIBlockLeftCoefficient, if_pos hk₀Data.2]
    · intro k hk hne
      rw [typeIIBlockLeftCoefficient, if_neg]
      intro hblock
      apply hne
      exact (dyadicExponent_unique hblock).symm
    · intro hknot
      exact (hknot hk₀Data.1).elim
private theorem Icc_one_div_eq_filter (Y m : Nat) (hm : 1 <= m) :
    Icc 1 (Y / m) = (Icc 1 Y).filter fun n => m * n <= Y := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_filter]
  constructor
  · intro hn
    have hproduct : m * n <= Y := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hn.2
      simpa [Nat.mul_comm] using this
    exact ⟨⟨hn.1, (Nat.le_mul_of_pos_left n (by omega)).trans hproduct⟩, hproduct⟩
  · intro hn
    refine ⟨hn.1.1, ?_⟩
    apply (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr
    simpa [Nat.mul_comm] using hn.2
private theorem typeIICharacterSum_eq_restricted (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) :
    typeIICharacterSum u v Y q chi =
      restrictedBilinearCharacterSum
        (fun m => (typeIILeftKernelCoefficient u m : Complex))
        (typeIIRightCoefficient v) Y Y Y q chi := by
  unfold typeIICharacterSum restrictedBilinearCharacterSum
  apply Finset.sum_congr rfl
  intro m hm
  rw [Icc_one_div_eq_filter Y m (Finset.mem_Icc.mp hm).1]
  rw [Finset.sum_filter]
private theorem typeIICharacterSum_eq_sum_dyadicGlobalBlocks
    (u v X Y q : Nat) (chi : DirichletCharacter Complex q)
    (hu : 1 <= u) (hYX : Y <= X) :
    typeIICharacterSum u v Y q chi =
      ∑ k ∈ dyadicExponentSet X, typeIIDyadicGlobalBlockSum u v Y q k chi := by
  rw [typeIICharacterSum_eq_restricted]
  unfold typeIIDyadicGlobalBlockSum restrictedBilinearCharacterSum
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hproduct : m * n <= Y
  · simp only [hproduct, if_true]
    rw [← Finset.sum_mul]
    rw [← Finset.sum_mul]
    rw [sum_typeIIBlockLeftCoefficient_eq u X m hu
      ((Finset.mem_Icc.mp hm).2.trans hYX)]
  · simp [hproduct]
private theorem restricted_typeIIBlock_eq_pairSum
    (u v M A B Y q : Nat) (chi : DirichletCharacter Complex q) :
    restrictedBilinearCharacterSum
        (typeIIBlockLeftCoefficient u M) (typeIIRightCoefficient v)
        A B Y q chi = typeIIBlockPairSum u v M A B Y q chi := by
  unfold restrictedBilinearCharacterSum typeIIBlockPairSum typeIIBlockPairSet
  rw [← Finset.sum_product']
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro pair hpair
  by_cases hsupport : M < pair.1 ∧ pair.1 <= 2 * M
  · by_cases hproduct : pair.1 * pair.2 <= Y
    · simp [hsupport, hproduct, typeIIBlockLeftCoefficient]
    · simp [hsupport, hproduct]
  · rw [typeIIBlockLeftCoefficient, if_neg hsupport]
    have hall : ¬(M < pair.1 ∧ pair.1 <= 2 * M ∧ pair.1 * pair.2 <= Y) := by
      intro h
      exact hsupport ⟨h.1, h.2.1⟩
    simp [hall]
private theorem typeIIBlockPairSet_global_eq_efficient
    (M X Y : Nat) (hM : 1 <= M) (hYX : Y <= X) :
    typeIIBlockPairSet M Y Y Y = typeIIBlockPairSet M (2 * M) (X / M) Y := by
  ext pair
  unfold typeIIBlockPairSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · intro hpair
    have hMn : M * pair.2 <= pair.1 * pair.2 :=
      Nat.mul_le_mul_right pair.2 hpair.2.1.le
    have hnDiv : pair.2 <= X / M := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr
      simpa [Nat.mul_comm] using hMn.trans (hpair.2.2.2.trans hYX)
    exact ⟨⟨⟨hpair.1.1.1, hpair.2.2.1⟩, ⟨hpair.1.2.1, hnDiv⟩⟩,
      hpair.2⟩
  · intro hpair
    have hmpos : 0 < pair.1 := by omega
    have hnpos : 0 < pair.2 := by omega
    have hmY : pair.1 <= Y :=
      (Nat.le_mul_of_pos_right pair.1 hnpos).trans hpair.2.2.2
    have hnY : pair.2 <= Y :=
      (Nat.le_mul_of_pos_left pair.2 hmpos).trans hpair.2.2.2
    exact ⟨⟨⟨by omega, hmY⟩, ⟨by omega, hnY⟩⟩, hpair.2⟩
private theorem typeIIDyadicGlobalBlockSum_eq_blockSum
    (u v X Y q k : Nat) (chi : DirichletCharacter Complex q)
    (hYX : Y <= X) :
    typeIIDyadicGlobalBlockSum u v Y q k chi =
      typeIIDyadicBlockSum u v X Y q k chi := by
  unfold typeIIDyadicGlobalBlockSum typeIIDyadicBlockSum
  rw [restricted_typeIIBlock_eq_pairSum, restricted_typeIIBlock_eq_pairSum]
  unfold typeIIBlockPairSum
  have hpowOne : 1 <= 2 ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k (by omega))
  rw [typeIIBlockPairSet_global_eq_efficient (2 ^ k) X Y hpowOne hYX]
private theorem vaughanS3_eq_sum_dyadicBlocks
    (u v X Y q : Nat) (chi : DirichletCharacter Complex q)
    (hu : 1 <= u) (hYX : Y <= X) :
    vaughanS3 u v Y (fun n => chi (n : ZMod q)) =
      ∑ k ∈ dyadicExponentSet X, typeIIDyadicBlockSum u v X Y q k chi := by
  rw [vaughanS3_eq_typeIICharacterSum]
  rw [typeIICharacterSum_eq_sum_dyadicGlobalBlocks u v X Y q chi hu hYX]
  apply Finset.sum_congr rfl
  intro k hk
  exact typeIIDyadicGlobalBlockSum_eq_blockSum u v X Y q k chi hYX
private theorem maximalTypeIICharacterNorm_le_sum_blocks
    (u v X q : Nat) (chi : DirichletCharacter Complex q) (hu : 1 <= u) :
    maximalTypeIICharacterNorm u v X q chi <=
      ∑ k ∈ dyadicExponentSet X,
        maximalBilinearNorm
          (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
          (2 * 2 ^ k) (X / 2 ^ k) X chi := by
  unfold maximalTypeIICharacterNorm
  apply Finset.sup'_le
  intro Y hY
  have hYX : Y <= X := by
    have := Finset.mem_range.mp hY
    omega
  rw [vaughanS3_eq_sum_dyadicBlocks u v X Y q chi hu hYX]
  calc
    ‖∑ k ∈ dyadicExponentSet X, typeIIDyadicBlockSum u v X Y q k chi‖ <=
        ∑ k ∈ dyadicExponentSet X,
          ‖typeIIDyadicBlockSum u v X Y q k chi‖ := norm_sum_le _ _
    _ <= ∑ k ∈ dyadicExponentSet X,
        maximalBilinearNorm
          (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
          (2 * 2 ^ k) (X / 2 ^ k) X chi := by
      apply Finset.sum_le_sum
      intro k hk
      unfold typeIIDyadicBlockSum maximalBilinearNorm
      exact Finset.le_sup'
        (fun Z => ‖restrictedBilinearCharacterSum
          (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
          (2 * 2 ^ k) (X / 2 ^ k) Z q chi‖) hY
private theorem typeIIDyadicMean_le_sum_blockMeans
    (u v X Q : Nat) (hu : 1 <= u) :
    typeIIDyadicMean u v X Q <=
      ∑ k ∈ dyadicExponentSet X,
        typeIIBlockMean u v (2 ^ k) (X / 2 ^ k) X Q := by
  unfold typeIIDyadicMean
  calc
    ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q, maximalTypeIICharacterNorm u v X q chi <=
      ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ∑ k ∈ dyadicExponentSet X,
            maximalBilinearNorm
              (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
              (2 * 2 ^ k) (X / 2 ^ k) X chi := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum
        intro chi hchi
        exact maximalTypeIICharacterNorm_le_sum_blocks u v X q chi hu
      · positivity
    _ = ∑ k ∈ dyadicExponentSet X,
        typeIIBlockMean u v (2 ^ k) (X / 2 ^ k) X Q := by
      unfold typeIIBlockMean
      let F : (q : Nat) -> DirichletCharacter Complex q -> Nat -> Real :=
        fun q chi k => maximalBilinearNorm
          (typeIIBlockLeftCoefficient u (2 ^ k)) (typeIIRightCoefficient v)
          (2 * 2 ^ k) (X / 2 ^ k) X chi
      change (∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q, ∑ k ∈ dyadicExponentSet X, F q chi k) =
        ∑ k ∈ dyadicExponentSet X, ∑ q ∈ Icc 1 Q,
          ((q : Real) / (q.totient : Real)) *
            ∑ chi ∈ primitiveCharacters q, F q chi k
      calc
        _ = ∑ q ∈ Icc 1 Q, ∑ chi ∈ primitiveCharacters q,
            ∑ k ∈ dyadicExponentSet X,
              ((q : Real) / (q.totient : Real)) * F q chi k := by
          simp_rw [Finset.mul_sum]
        _ = ∑ q ∈ Icc 1 Q, ∑ k ∈ dyadicExponentSet X,
            ∑ chi ∈ primitiveCharacters q,
              ((q : Real) / (q.totient : Real)) * F q chi k := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [Finset.sum_comm]
        _ = ∑ k ∈ dyadicExponentSet X, ∑ q ∈ Icc 1 Q,
            ∑ chi ∈ primitiveCharacters q,
              ((q : Real) / (q.totient : Real)) * F q chi k := by
          rw [Finset.sum_comm]
        _ = ∑ k ∈ dyadicExponentSet X, ∑ q ∈ Icc 1 Q,
            ((q : Real) / (q.totient : Real)) *
              ∑ chi ∈ primitiveCharacters q, F q chi k := by
          simp_rw [Finset.mul_sum]
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
private theorem typeIIBlockLeftCoefficient_eq_zero_of_double_le
    {u M : Nat} (hMu : 2 * M <= u) (m : Nat) :
    typeIIBlockLeftCoefficient u M m = 0 := by
  by_cases hsupport : M < m ∧ m <= 2 * M
  · rw [typeIIBlockLeftCoefficient, if_pos hsupport]
    rw [typeIILeftKernelCoefficient_eq_zero_of_le (hsupport.2.trans hMu)]
    rfl
  · simp [typeIIBlockLeftCoefficient, hsupport]
private theorem typeIIBlockMean_eq_zero_of_left
    {u v M N X Q : Nat} (hMu : 2 * M <= u) :
    typeIIBlockMean u v M N X Q = 0 := by
  have hleft : typeIIBlockLeftCoefficient u M = 0 := by
    funext m
    exact typeIIBlockLeftCoefficient_eq_zero_of_double_le hMu m
  unfold typeIIBlockMean maximalBilinearNorm restrictedBilinearCharacterSum
  rw [hleft]
  simp
private theorem restricted_typeIIBlock_eq_zero_of_right
    {u v M N Y q : Nat} (hNv : N <= v)
    (chi : DirichletCharacter Complex q) :
    restrictedBilinearCharacterSum
      (typeIIBlockLeftCoefficient u M) (typeIIRightCoefficient v)
      (2 * M) N Y q chi = 0 := by
  unfold restrictedBilinearCharacterSum
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro n hn
  have hnv : n <= v := (Finset.mem_Icc.mp hn).2.trans hNv
  simp [typeIIRightCoefficient, hnv]
private theorem typeIIBlockMean_eq_zero_of_right
    {u v M N X Q : Nat} (hNv : N <= v) :
    typeIIBlockMean u v M N X Q = 0 := by
  unfold typeIIBlockMean maximalBilinearNorm
  simp_rw [restricted_typeIIBlock_eq_zero_of_right hNv]
  simp
private theorem typeIIBlockMean_eq_zero_of_inactive
    {u v M N X Q : Nat} (hinactive : 2 * M <= u ∨ N <= v) :
    typeIIBlockMean u v M N X Q = 0 := by
  rcases hinactive with hleft | hright
  · exact typeIIBlockMean_eq_zero_of_left hleft
  · exact typeIIBlockMean_eq_zero_of_right hright
private theorem typeIIDyadicMean_le_sum_activeBlockMeans
    (u v X Q : Nat) (hu : 1 <= u) :
    typeIIDyadicMean u v X Q <=
      ∑ k ∈ activeDyadicExponentSet u v X,
        typeIIBlockMean u v (2 ^ k) (X / 2 ^ k) X Q := by
  calc
    typeIIDyadicMean u v X Q <=
        ∑ k ∈ dyadicExponentSet X,
          typeIIBlockMean u v (2 ^ k) (X / 2 ^ k) X Q :=
      typeIIDyadicMean_le_sum_blockMeans u v X Q hu
    _ = ∑ k ∈ activeDyadicExponentSet u v X,
        typeIIBlockMean u v (2 ^ k) (X / 2 ^ k) X Q := by
      symm
      unfold activeDyadicExponentSet
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hactive : u < 2 * 2 ^ k ∧ v < X / 2 ^ k
      · simp [hactive]
      · have hinactive : 2 * 2 ^ k <= u ∨ X / 2 ^ k <= v := by omega
        rw [typeIIBlockMean_eq_zero_of_inactive hinactive]
        simp [hactive]
end BombieriVinogradov.VaughanMeanValue
end
end

set_option autoImplicit false
open Complex Finset Real
open scoped BigOperators
open BombieriVinogradov
open BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve

theorem _root_.P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_typeIIDyadicMean_le_sum_activeMajorants
    (u v X Q : Nat) (hu : 1 <= u) (hX : 2 <= X) (hQ : 1 <= Q) :
    typeIIDyadicMean u v X Q <=
      ∑ k ∈ activeDyadicExponentSet u v X,
        typeIIBlockMajorant (2 ^ k) (X / 2 ^ k) X Q := by
  calc
    typeIIDyadicMean u v X Q <=
        ∑ k ∈ activeDyadicExponentSet u v X,
          typeIIBlockMean u v (2 ^ k) (X / 2 ^ k) X Q :=
      typeIIDyadicMean_le_sum_activeBlockMeans u v X Q hu
    _ <= ∑ k ∈ activeDyadicExponentSet u v X,
        typeIIBlockMajorant (2 ^ k) (X / 2 ^ k) X Q := by
      apply Finset.sum_le_sum
      intro k hk
      simpa [typeIIBlockMajorant] using
        typeIIBlockMean_le u v (2 ^ k) (X / 2 ^ k) X Q hX hQ
