/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `BombieriVinogradov.VaughanMeanValue.typeIOneMaximalMean_le`, Prove2Me theorem b8de435c-4973-5414-8f70-6f2c0ccdf6bc
  https://prove2.me/theorems/b8de435c-4973-5414-8f70-6f2c0ccdf6bc
Submission 9c639f84-dd21-40e7-9e69-aed1e95ebac3 by bm,
  submitted 2026-12-23 08:20 UTC, accepted 2026-12-23 08:22 UTC.
Statement by bm, published 2026-12-23 08:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 08:22 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_typeIOneMaximalMean_le`;
  64 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_AbelLog
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_PolyaVinogradov
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIOne
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_0e80bf1a3059
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_VaughanAssembly
import Definitions.Def_TPB_Submission_BombieriVinogradov_Definitions_CharacterSums
import Definitions.Def_TPB_Submission_BombieriVinogradov_Definitions_VaughanIdentity
import Definitions.Def_TPB_Submission_BombieriVinogradov_Definitions_VaughanMeanValue
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_AdditiveOrthogonality
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_CharacterReduction
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Farey
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Fejer
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_SmoothMajorant
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Module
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

attribute [local instance] BombieriVinogradov.LargeSieve.characterReductionUnitFintype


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
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
/-- Complex conjugation of the standard additive character negates its input. -/
private theorem star_stdAddChar_apply {q : Nat} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hq : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply hq (φ := ZMod.stdAddChar) x)
/-- Orthogonality of the standard additive character on `ZMod q`. -/
private theorem stdAddCharOrthogonality {q : Nat} [NeZero q] (x y : ZMod q) :
    (∑ a : ZMod q,
        star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)) =
      if x = y then (q : Complex) else 0 := by
  have rearrange (a : ZMod q) : -(x * a) + y * a = a * (y - x) := by
    ring
  simp_rw [star_stdAddChar_apply, ← AddChar.map_add_eq_mul, rearrange]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := ZMod q) (R' := Complex) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
/-- Complex-valued additive Parseval identity on `ZMod q`. -/
private theorem additiveParseval {q : Nat} [NeZero q] (f : ZMod q -> Complex) :
    (∑ a : ZMod q, star (additiveTransform f a) * additiveTransform f a) =
      (q : Complex) * ∑ x, star (f x) * f x := by
  classical
  unfold additiveTransform
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  have rearrange (a x y : ZMod q) :
      star (ZMod.stdAddChar (x * a)) * star (f x) *
          (f y * ZMod.stdAddChar (y * a)) =
        (star (f x) * f y) *
          (star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)) := by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [stdAddCharOrthogonality]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
end BombieriVinogradov.LargeSieve
end
end

section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
/-- Explicit first Type I coefficient: a Moebius head convolved with logarithm. -/
private theorem typeI1Kernel_apply (v n : Nat) :
    typeI1Kernel v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        (if pair.1 <= v then
          ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.1)
        else 0) * Real.log pair.2 := by
  unfold typeI1Kernel
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro pair hpair
  simp [moebiusHead, truncateLE, ArithmeticFunction.log_apply]
end BombieriVinogradov.VaughanIdentity
end
end

section
set_option autoImplicit false
namespace BombieriVinogradov.LargeSieve
/-- A unit representative is coprime to its modulus. -/
private theorem unitFraction_coprime {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    Nat.Coprime a.val.val q := by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit
end BombieriVinogradov.LargeSieve
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
@[simp]
private theorem norm_additivePhase (x : Real) : ‖additivePhase x‖ = 1 := by
  simp [additivePhase]
private theorem additivePhase_add (x y : Real) :
    additivePhase (x + y) = additivePhase x * additivePhase y := by
  simpa [additivePhase, mul_add] using
    (circleMap_zero_mul 1 1 (2 * Real.pi * x) (2 * Real.pi * y)).symm
private theorem additivePhase_nat_mul (n : Nat) (x : Real) :
    additivePhase ((n : Real) * x) = additivePhase x ^ n := by
  rw [additivePhase, additivePhase, circleMap_zero, circleMap_zero]
  norm_num
  rw [← Complex.exp_nat_mul]
  congr 1
  ring
@[simp]
private theorem additivePhase_one : additivePhase 1 = 1 := by
  simp [additivePhase, circleMap_zero, Complex.exp_two_pi_mul_I]
@[simp]
private theorem additivePhase_nat (n : Nat) : additivePhase (n : Real) = 1 := by
  calc
    additivePhase (n : Real) = additivePhase ((n : Real) * 1) := by simp
    _ = additivePhase 1 ^ n := additivePhase_nat_mul n 1
    _ = 1 := by simp
@[simp]
private theorem conj_additivePhase (x : Real) :
    conj (additivePhase x) = additivePhase (-x) := by
  rw [additivePhase, additivePhase, conj_circleMap_zero]
  congr 2
  ring
private theorem conj_phaseSum (N : Nat) (x : Real) :
    conj (phaseSum N x) = phaseSum N (-x) := by
  simp [phaseSum, conj_additivePhase]
private theorem phaseSum_one_sub (N : Nat) (x : Real) :
    phaseSum N (1 - x) = conj (phaseSum N x) := by
  rw [phaseSum, phaseSum]
  simp_rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    additivePhase ((j : Real) * (1 - x)) =
        additivePhase ((j : Real) + (-((j : Real) * x))) := by
      congr 1
      ring
    _ = additivePhase (j : Real) * additivePhase (-((j : Real) * x)) :=
      additivePhase_add _ _
    _ = 1 * conj (additivePhase ((j : Real) * x)) := by
      rw [additivePhase_nat, conj_additivePhase]
    _ = conj (additivePhase ((j : Real) * x)) := one_mul _
@[simp]
private theorem norm_phaseSum_neg (N : Nat) (x : Real) :
    ‖phaseSum N (-x)‖ = ‖phaseSum N x‖ := by
  rw [← conj_phaseSum]
  exact norm_conj _
@[simp]
private theorem norm_phaseSum_one_sub (N : Nat) (x : Real) :
    ‖phaseSum N (1 - x)‖ = ‖phaseSum N x‖ := by
  rw [phaseSum_one_sub]
  exact norm_conj _
@[simp]
private theorem norm_phaseSum_abs (N : Nat) (x : Real) :
    ‖phaseSum N |x|‖ = ‖phaseSum N x‖ := by
  by_cases hx : 0 <= x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx), norm_phaseSum_neg]
/-- The phase sum is the usual finite geometric progression. -/
private theorem phaseSum_eq_geom (N : Nat) (x : Real) :
    phaseSum N x = ∑ j ∈ range N, additivePhase x ^ j := by
  apply Finset.sum_congr rfl
  intro j hj
  exact additivePhase_nat_mul j x
/-- The exact finite geometric-series identity underlying the off-diagonal bound. -/
private theorem phaseSum_mul_sub_one (N : Nat) (x : Real) :
    phaseSum N x * (additivePhase x - 1) = additivePhase x ^ N - 1 := by
  rw [phaseSum_eq_geom]
  exact geom_sum_mul (additivePhase x) N
/-- Jordan's inequality gives a linear lower bound for the phase denominator. -/
private theorem norm_additivePhase_sub_one_lower {x : Real}
    (hx0 : 0 <= x) (hx : x <= 1 / 2) :
    4 * x <= ‖additivePhase x - 1‖ := by
  have hpix0 : 0 <= Real.pi * x := mul_nonneg Real.pi_pos.le hx0
  have hpix : |Real.pi * x| <= Real.pi / 2 := by
    rw [abs_of_nonneg hpix0]
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin hpix
  rw [abs_of_nonneg hpix0] at hsin
  rw [additivePhase, circleMap_zero]
  norm_num
  have harg : (2 : Complex) * Real.pi * x * I =
      I * ((2 * Real.pi * x : Real) : Complex) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * x) / 2 = Real.pi * x by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 2)]
  have hcancel : 2 / Real.pi * (Real.pi * x) = 2 * x := by
    field_simp [Real.pi_ne_zero]
  nlinarith [Real.pi_pos]
/-- Away from an integer, the phase sum has inverse-distance decay. -/
private theorem norm_phaseSum_le_inv {N : Nat} {x : Real}
    (hx0 : 0 < x) (hx : x <= 1 / 2) :
    ‖phaseSum N x‖ <= 1 / (2 * x) := by
  have hden := norm_additivePhase_sub_one_lower hx0.le hx
  have hgeom := congrArg norm (phaseSum_mul_sub_one N x)
  rw [norm_mul] at hgeom
  have hright : ‖additivePhase x ^ N - 1‖ <= 2 := by
    calc
      ‖additivePhase x ^ N - 1‖ <=
          ‖additivePhase x ^ N‖ + ‖(1 : Complex)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_additivePhase]
  have hprod : ‖phaseSum N x‖ * ‖additivePhase x - 1‖ <= 2 := by
    rw [hgeom]
    exact hright
  have hscaled : ‖phaseSum N x‖ * (4 * x) <= 2 := by
    calc
      ‖phaseSum N x‖ * (4 * x) <=
          ‖phaseSum N x‖ * ‖additivePhase x - 1‖ :=
        mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ <= 2 := hprod
  have htwo : ‖phaseSum N x‖ * (2 * x) <= 1 := by
    nlinarith [norm_nonneg (phaseSum N x)]
  exact (le_div_iff₀ (mul_pos (by norm_num) hx0)).2 htwo
/-- The geometric sum decays with circular distance to the nearest integer. -/
private theorem norm_phaseSum_le_phaseDistance {N : Nat} {x : Real}
    (hx0 : Ne x 0) (hx1 : |x| < 1) :
    ‖phaseSum N x‖ <= 1 / (2 * phaseDistance x) := by
  have habs0 : 0 < |x| := abs_pos.mpr hx0
  by_cases hhalf : |x| <= 1 / 2
  · have hmin : min |x| (1 - |x|) = |x| := min_eq_left (by linarith)
    calc
      ‖phaseSum N x‖ = ‖phaseSum N |x|‖ := (norm_phaseSum_abs N x).symm
      _ <= 1 / (2 * |x|) := norm_phaseSum_le_inv habs0 hhalf
      _ = 1 / (2 * phaseDistance x) := by rw [phaseDistance, hmin]
  · have hhalf' : 1 - |x| <= 1 / 2 := by linarith
    have hcomp0 : 0 < 1 - |x| := sub_pos.mpr hx1
    have hmin : min |x| (1 - |x|) = 1 - |x| := min_eq_right (by linarith)
    calc
      ‖phaseSum N x‖ = ‖phaseSum N |x|‖ := (norm_phaseSum_abs N x).symm
      _ = ‖phaseSum N (1 - |x|)‖ := (norm_phaseSum_one_sub N |x|).symm
      _ <= 1 / (2 * (1 - |x|)) := norm_phaseSum_le_inv hcomp0 hhalf'
      _ = 1 / (2 * phaseDistance x) := by rw [phaseDistance, hmin]
end BombieriVinogradov.LargeSieve
end
end

section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
/-- The squared complex character values over all residues have total mass `phi(q)`. -/
private theorem dirichletCharacterEnergy {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) :
    (∑ x : ZMod q, star (chi x) * chi x) = (q.totient : Complex) := by
  calc
    _ = ∑ x : ZMod q, (star chi * chi) x := by
      simp only [MulChar.star_apply, MulChar.mul_apply]
    _ = ∑ x : ZMod q, (1 : DirichletCharacter Complex q) x := by
      rw [MulChar.star_eq_inv]
      simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      convert ZMod.card_units_eq_totient q using 2
/-- Parseval energy of all additive shifts of a Dirichlet-character Gauss sum. -/
private theorem gaussSumShiftParseval {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) :
    (∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a)) =
      (q : Complex) * (q.totient : Complex) := by
  calc
    _ = ∑ a : ZMod q,
        star (additiveTransform (fun x => chi x) a) *
          additiveTransform (fun x => chi x) a := by
      simp only [additiveTransform, gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = (q : Complex) * ∑ x : ZMod q, star (chi x) * chi x :=
      additiveParseval (fun x => chi x)
    _ = _ := by rw [dirichletCharacterEnergy]
/-- For primitive `chi`, every shifted Gauss sum is a character multiple of `tau(chi)`. -/
private theorem gaussSumShiftEnergy_of_isPrimitive {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    (∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a)) =
      (q.totient : Complex) *
        (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) := by
  simp_rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchi]
  simp_rw [star_mul]
  have rearrange (a : ZMod q) :
      star (gaussSum chi ZMod.stdAddChar) * star (chi⁻¹ a) *
          (chi⁻¹ a * gaussSum chi ZMod.stdAddChar) =
        (star (chi⁻¹ a) * chi⁻¹ a) *
          (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) := by
    ring
  simp_rw [rearrange]
  rw [← Finset.sum_mul]
  rw [dirichletCharacterEnergy (chi := chi⁻¹)]
/-- Complex self-product form of the primitive Gauss-sum norm identity. -/
private theorem gaussSum_star_mul_self_of_isPrimitive {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar =
      (q : Complex) := by
  have htotient : (q.totient : Complex) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply mul_left_cancel₀ htotient
  calc
    (q.totient : Complex) *
        (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) =
      ∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a) :=
      (gaussSumShiftEnergy_of_isPrimitive hchi).symm
    _ = (q : Complex) * (q.totient : Complex) := gaussSumShiftParseval chi
    _ = (q.totient : Complex) * (q : Complex) := by ring
/-- For primitive `chi mod q`, the squared norm of its standard Gauss sum is `q`. -/
private theorem normSq_gaussSum_stdAddChar {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    Complex.normSq (gaussSum chi ZMod.stdAddChar) = (q : Real) := by
  apply Complex.ofReal_injective
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simpa only [RCLike.star_def] using gaussSum_star_mul_self_of_isPrimitive hchi
/-- Norm notation for the primitive Gauss-sum identity. -/
private theorem norm_gaussSum_stdAddChar_sq {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    ‖gaussSum chi ZMod.stdAddChar‖ ^ 2 = (q : Real) := by
  rw [← Complex.normSq_eq_norm_sq]
  exact normSq_gaussSum_stdAddChar hchi
end BombieriVinogradov.LargeSieve
end
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
/-- The real additive phase at an integral multiple of a reduced fraction is
Mathlib's standard additive character on the corresponding residue. -/
private theorem additivePhase_int_unitFraction {q : Nat} [NeZero q]
    (n : Int) (u : (ZMod q)ˣ) :
    additivePhase ((n : Real) * (unitFraction u : Real)) =
      ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) := by
  rw [show (n : ZMod q) * (u : ZMod q) =
    (n * u.val.val : Int) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [additivePhase, circleMap_zero]
  unfold unitFraction
  push_cast
  field_simp [NeZero.ne q]
/-- A Dirichlet-character-weighted sum over units equals the corresponding
sum over all residues, since character values vanish on nonunits. -/
private theorem sum_units_eq_sum_residues {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) (f : ZMod q -> Complex) :
    ∑ u : (ZMod q)ˣ, chi (u : ZMod q) * f u =
      ∑ x : ZMod q, chi x * f x := by
  classical
  let s : Finset (ZMod q) := Finset.univ.filter IsUnit
  have hunits : (∑ u : (ZMod q)ˣ, chi (u : ZMod q) * f u) =
      ∑ x ∈ s, chi x * f x := by
    apply Finset.sum_bij (s := (Finset.univ : Finset (ZMod q)ˣ))
      (t := s) (fun u hu => (u : ZMod q))
    · intro u hu
      simp [s, u.isUnit]
    · intro u hu v hv huv
      exact Units.ext huv
    · intro x hx
      have hxunit : IsUnit x := by simpa [s] using hx
      exact ⟨hxunit.unit, Finset.mem_univ _, hxunit.unit_spec⟩
    · intro u hu
      rfl
  rw [hunits]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hxuniv hxnot
  have hxnonunit : ¬IsUnit x := by simpa [s] using hxnot
  rw [MulChar.map_nonunit chi hxnonunit, zero_mul]
/-- Primitive Gauss-sum inversion converts one multiplicative character sum
to a character transform of additive interval samples. -/
private theorem gauss_mul_intervalCharacterSum {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi)
    (a : Int -> Complex) (M : Int) (N : Nat) :
    gaussSum chi⁻¹ ZMod.stdAddChar * intervalCharacterSum a M N q chi =
      unitCharacterSum (intervalAdditiveResidueSum a M N q) chi⁻¹ := by
  classical
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  have hshift (n : Int) :
      ∑ u : (ZMod q)ˣ,
          chi⁻¹ (u : ZMod q) *
            ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) =
        chi (n : ZMod q) * gaussSum chi⁻¹ ZMod.stdAddChar := by
    calc
      _ = ∑ x : ZMod q,
          chi⁻¹ x * ZMod.stdAddChar ((n : ZMod q) * x) :=
        sum_units_eq_sum_residues chi⁻¹ _
      _ = gaussSum chi⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) := by
        simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchiInv (n : ZMod q))
  unfold intervalCharacterSum unitCharacterSum intervalAdditiveResidueSum
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    gaussSum chi⁻¹ ZMod.stdAddChar * (a n * chi (n : ZMod q)) =
        a n * (chi (n : ZMod q) * gaussSum chi⁻¹ ZMod.stdAddChar) := by ring
    _ = a n * ∑ u : (ZMod q)ˣ,
        chi⁻¹ (u : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) := by
      rw [hshift n]
    _ = ∑ u : (ZMod q)ˣ,
        a n * (chi⁻¹ (u : ZMod q) *
          ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))) := by
      rw [Finset.mul_sum]
    _ = ∑ u : (ZMod q)ˣ,
        a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) *
          chi⁻¹ (u : ZMod q) := by
      apply Finset.sum_congr rfl
      intro u hu
      ring
/-- Reindex an integer interval of length `N` by `range N`. -/
private theorem sum_int_Ioc_eq_sum_range {R : Type*} [AddCommMonoid R]
    (f : Int -> R) (M : Int) (N : Nat) :
    ∑ n ∈ Ioc M (M + (N : Int)), f n =
      ∑ k ∈ range N, f (M + (k : Int) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hle : M <= M + (N : Int) := by omega
      rw [Nat.cast_succ]
      rw [← add_assoc]
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hle]
      rw [Finset.sum_insert]
      · rw [Finset.sum_range_succ, ih]
        simp [add_comm, add_assoc]
      · simp
/-- Translation of an additive interval sum produces only a unit-norm common
phase, followed by the Farey sample of the shifted coefficients. -/
private theorem intervalAdditiveResidueSum_eq_phase_mul_fareySample
    {Q q : Nat} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : Int -> Complex) (M : Int) (N : Nat) (u : (ZMod q)ˣ) :
    intervalAdditiveResidueSum a M N q u =
      additivePhase (((M + 1 : Int) : Real) * (unitFraction u : Real)) *
        fareyAdditiveSample (shiftedIntervalCoefficients a M) N ⟨⟨q, hq⟩, u⟩ := by
  rw [intervalAdditiveResidueSum, sum_int_Ioc_eq_sum_range]
  unfold fareyAdditiveSample shiftedIntervalCoefficients fareyValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← additivePhase_int_unitFraction (M + (k : Int) + 1) u]
  rw [show (((M + (k : Int) + 1 : Int) : Real) * (unitFraction u : Real)) =
      (((M + 1 : Int) : Real) * (unitFraction u : Real)) +
        ((k : Real) * (unitFraction u : Real)) by
    push_cast
    ring]
  rw [additivePhase_add]
  ring
/-- Norm form of interval translation, ready for the additive large sieve. -/
private theorem norm_intervalAdditiveResidueSum_eq_fareySample
    {Q q : Nat} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : Int -> Complex) (M : Int) (N : Nat) (u : (ZMod q)ˣ) :
    ‖intervalAdditiveResidueSum a M N q u‖ =
      ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N ⟨⟨q, hq⟩, u⟩‖ := by
  rw [intervalAdditiveResidueSum_eq_phase_mul_fareySample hq a M N u]
  rw [norm_mul, norm_additivePhase, one_mul]
end BombieriVinogradov.LargeSieve
end
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
private theorem norm_intervalAdditiveResidueSum_one_eq_phaseSum
    {q : Nat} [NeZero q] (M : Int) (N : Nat) (u : (ZMod q)ˣ) :
    ‖intervalAdditiveResidueSum oneIntegerCoefficient M N q u‖ =
      ‖phaseSum N (unitFraction u : Real)‖ := by
  have hq : q ∈ Finset.Icc 1 q :=
    Finset.mem_Icc.mpr ⟨NeZero.pos q, le_rfl⟩
  rw [norm_intervalAdditiveResidueSum_eq_fareySample hq
    oneIntegerCoefficient M N u]
  simp [fareyAdditiveSample, shiftedIntervalCoefficients,
    oneIntegerCoefficient, phaseSum, fareyValue]
private theorem unitValue_pos {q : Nat} [NeZero q] (hq : 1 < q) (u : (ZMod q)ˣ) :
    0 < u.val.val := by
  have hcoprime := unitFraction_coprime u
  have hne : Ne u.val.val 0 := by
    intro hzero
    have : q = 1 := by simpa [hzero] using hcoprime
    omega
  exact Nat.pos_of_ne_zero hne
private theorem norm_phaseSum_unitFraction_le (N : Nat) {q : Nat} [NeZero q]
    (hq : 1 < q) (u : (ZMod q)ˣ) :
    ‖phaseSum N (unitFraction u : Real)‖ <=
      ((q : Real) / 2) *
        (((u.val.val : Real))⁻¹ + ((q - u.val.val : Nat) : Real)⁻¹) := by
  have hqpos : 0 < (q : Real) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  have haposNat : 0 < u.val.val := unitValue_pos hq u
  have hapos : 0 < (u.val.val : Real) := by exact_mod_cast haposNat
  have haltNat : u.val.val < q := ZMod.val_lt u.val
  have haleNat : u.val.val <= q := haltNat.le
  have hbposNat : 0 < q - u.val.val := Nat.sub_pos_of_lt haltNat
  have hbpos : 0 < ((q - u.val.val : Nat) : Real) := by exact_mod_cast hbposNat
  have hfrac : (unitFraction u : Real) = (u.val.val : Real) / (q : Real) := by
    unfold unitFraction
    push_cast
    rfl
  have hfracPos : 0 < (unitFraction u : Real) := by rw [hfrac]; positivity
  have hfracLt : (unitFraction u : Real) < 1 := by
    rw [hfrac, div_lt_one hqpos]
    exact_mod_cast haltNat
  have hbase := norm_phaseSum_le_phaseDistance (N := N)
    hfracPos.ne' (by rw [abs_of_pos hfracPos]; exact hfracLt)
  apply hbase.trans
  rw [phaseDistance, abs_of_pos hfracPos]
  by_cases hside : (unitFraction u : Real) <= 1 - (unitFraction u : Real)
  · rw [min_eq_left hside, hfrac]
    have hidentity : 1 / (2 * ((u.val.val : Real) / (q : Real))) =
        ((q : Real) / 2) * (u.val.val : Real)⁻¹ := by
      field_simp [hqpos.ne', hapos.ne']
    rw [hidentity]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (inv_nonneg.mpr hbpos.le)) (by positivity)
  · rw [min_eq_right (le_of_not_ge hside), hfrac]
    have hcomplement : 1 - (u.val.val : Real) / (q : Real) =
        ((q - u.val.val : Nat) : Real) / (q : Real) := by
      rw [Nat.cast_sub haleNat]
      field_simp [hqpos.ne']
    rw [hcomplement]
    have hidentity : 1 / (2 * (((q - u.val.val : Nat) : Real) / (q : Real))) =
        ((q : Real) / 2) * ((q - u.val.val : Nat) : Real)⁻¹ := by
      field_simp [hqpos.ne', hbpos.ne']
    rw [hidentity]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (inv_nonneg.mpr hapos.le)) (by positivity)
private theorem unitValues_subset_Ico {q : Nat} [NeZero q] (hq : 1 < q) :
    unitValues q ⊆ Ico 1 q := by
  intro a ha
  rw [unitValues] at ha
  rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
  exact Finset.mem_Ico.mpr ⟨unitValue_pos hq u, ZMod.val_lt u.val⟩
private theorem sum_unit_phaseReciprocalWeight_eq {q : Nat} [NeZero q] :
    ∑ u : (ZMod q)ˣ, phaseReciprocalWeight q u.val.val =
      ∑ a ∈ unitValues q, phaseReciprocalWeight q a := by
  rw [unitValues]
  symm
  apply Finset.sum_image
  intro u hu v hv huv
  apply Units.ext
  exact ZMod.val_injective q huv
private theorem sum_phaseReciprocalWeight_Ico (q : Nat) (hq : 1 <= q) :
    ∑ a ∈ Ico 1 q, phaseReciprocalWeight q a =
      (q : Real) * (harmonic (q - 1) : Real) := by
  have hreflect :
      (∑ a ∈ Ico 1 q, ((q - a : Nat) : Real)⁻¹) =
        ∑ a ∈ Ico 1 q, (a : Real)⁻¹ := by
    simpa using
      (Finset.sum_Ico_reflect (fun a : Nat => (a : Real)⁻¹) 1
        (m := q) (n := q) (by omega))
  have hinterval : Ico 1 q = Icc 1 (q - 1) := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hharmonic :
      (∑ a ∈ Ico 1 q, (a : Real)⁻¹) =
        (harmonic (q - 1) : Real) := by
    rw [hinterval, harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  unfold phaseReciprocalWeight
  rw [← Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  rw [hreflect, hharmonic]
  ring
private theorem sum_unit_phaseSum_le_q_harmonic (M : Int) (N : Nat)
    {q : Nat} [NeZero q] (hq : 1 < q) :
    ∑ u : (ZMod q)ˣ,
        ‖intervalAdditiveResidueSum oneIntegerCoefficient M N q u‖ <=
      (q : Real) * (harmonic (q - 1) : Real) := by
  calc
    (∑ u : (ZMod q)ˣ,
        ‖intervalAdditiveResidueSum oneIntegerCoefficient M N q u‖) =
        ∑ u : (ZMod q)ˣ, ‖phaseSum N (unitFraction u : Real)‖ := by
      apply Finset.sum_congr rfl
      intro u hu
      exact norm_intervalAdditiveResidueSum_one_eq_phaseSum M N u
    _ <= ∑ u : (ZMod q)ˣ, phaseReciprocalWeight q u.val.val := by
      apply Finset.sum_le_sum
      intro u hu
      exact norm_phaseSum_unitFraction_le N hq u
    _ = ∑ a ∈ unitValues q, phaseReciprocalWeight q a :=
      sum_unit_phaseReciprocalWeight_eq
    _ <= ∑ a ∈ Ico 1 q, phaseReciprocalWeight q a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (unitValues_subset_Ico hq)
      intro a haIco haUnits
      unfold phaseReciprocalWeight
      positivity
    _ = (q : Real) * (harmonic (q - 1) : Real) :=
      sum_phaseReciprocalWeight_Ico q hq.le
private theorem harmonic_sub_one_le_two_log (q : Nat) (hq : 1 < q) :
    (harmonic (q - 1) : Real) <= 2 * Real.log (2 * (q : Real)) := by
  have hq1 : 1 <= q := hq.le
  have hsubposNat : 0 < q - 1 := Nat.sub_pos_of_lt hq
  have hsubpos : 0 < ((q - 1 : Nat) : Real) := by exact_mod_cast hsubposNat
  have hsuble : ((q - 1 : Nat) : Real) <= (q : Real) := by
    exact_mod_cast Nat.sub_le q 1
  have hlogSub : Real.log ((q - 1 : Nat) : Real) <= Real.log (q : Real) :=
    Real.log_le_log hsubpos hsuble
  have hlogq : 0 <= Real.log (q : Real) := Real.log_nonneg (by exact_mod_cast hq1)
  have hhalfLogTwo : (1 / 2 : Real) <= Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlogProduct : Real.log (2 * (q : Real)) =
      Real.log 2 + Real.log (q : Real) := by
    rw [Real.log_mul (by norm_num : Ne (2 : Real) 0)]
    exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hq))
  calc
    (harmonic (q - 1) : Real) <= 1 + Real.log ((q - 1 : Nat) : Real) :=
      harmonic_le_one_add_log (q - 1)
    _ <= 2 * Real.log (2 * (q : Real)) := by
      rw [hlogProduct]
      linarith
private theorem sum_unit_phaseSum_le_log (M : Int) (N : Nat)
    {q : Nat} [NeZero q] (hq : 1 < q) :
    ∑ u : (ZMod q)ˣ,
        ‖intervalAdditiveResidueSum oneIntegerCoefficient M N q u‖ <=
      2 * (q : Real) * Real.log (2 * (q : Real)) := by
  calc
    _ <= (q : Real) * (harmonic (q - 1) : Real) :=
      sum_unit_phaseSum_le_q_harmonic M N hq
    _ <= (q : Real) * (2 * Real.log (2 * (q : Real))) := by
      exact mul_le_mul_of_nonneg_left (harmonic_sub_one_le_two_log q hq) (by positivity)
    _ = 2 * (q : Real) * Real.log (2 * (q : Real)) := by ring
private theorem norm_unitCharacterSum_intervalOne_le_log (M : Int) (N : Nat)
    {q : Nat} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter Complex q) :
    ‖unitCharacterSum
        (intervalAdditiveResidueSum oneIntegerCoefficient M N q) chi‖ <=
      2 * (q : Real) * Real.log (2 * (q : Real)) := by
  unfold unitCharacterSum
  calc
    ‖∑ u : (ZMod q)ˣ,
        intervalAdditiveResidueSum oneIntegerCoefficient M N q u *
          chi (u : ZMod q)‖ <=
        ∑ u : (ZMod q)ˣ,
          ‖intervalAdditiveResidueSum oneIntegerCoefficient M N q u *
            chi (u : ZMod q)‖ := norm_sum_le _ _
    _ = ∑ u : (ZMod q)ˣ,
        ‖intervalAdditiveResidueSum oneIntegerCoefficient M N q u‖ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [norm_mul, DirichletCharacter.unit_norm_eq_one, mul_one]
    _ <= _ := sum_unit_phaseSum_le_log M N hq
private theorem polyaVinogradov {q : Nat} [NeZero q] (hq : 1 < q)
    {chi : DirichletCharacter Complex q}
    (hchi : DirichletCharacter.IsPrimitive chi) (M : Int) (N : Nat) :
    ‖intervalCharacterSum oneIntegerCoefficient M N q chi‖ <=
      2 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) := by
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  have hqnonneg : 0 <= (q : Real) := by positivity
  have hsqrtPos : 0 < Real.sqrt (q : Real) := Real.sqrt_pos.2 (by
    exact_mod_cast (lt_trans Nat.zero_lt_one hq))
  have hgauss : ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ = Real.sqrt (q : Real) := by
    have hsq := norm_gaussSum_stdAddChar_sq hchiInv
    nlinarith [Real.sq_sqrt hqnonneg, norm_nonneg (gaussSum chi⁻¹ ZMod.stdAddChar),
      Real.sqrt_nonneg (q : Real)]
  have hinversion := congrArg norm
    (gauss_mul_intervalCharacterSum hchi oneIntegerCoefficient M N)
  rw [norm_mul, hgauss] at hinversion
  have hunit := norm_unitCharacterSum_intervalOne_le_log M N hq chi⁻¹
  have hscaled :
      Real.sqrt (q : Real) *
          ‖intervalCharacterSum oneIntegerCoefficient M N q chi‖ <=
        Real.sqrt (q : Real) *
          (2 * Real.sqrt (q : Real) * Real.log (2 * (q : Real))) := by
    calc
      _ = ‖unitCharacterSum
          (intervalAdditiveResidueSum oneIntegerCoefficient M N q) chi⁻¹‖ := hinversion
      _ <= 2 * (q : Real) * Real.log (2 * (q : Real)) := hunit
      _ = Real.sqrt (q : Real) *
          (2 * Real.sqrt (q : Real) * Real.log (2 * (q : Real))) := by
        let L : Real := Real.log (2 * (q : Real))
        change 2 * (q : Real) * L =
          Real.sqrt (q : Real) * (2 * Real.sqrt (q : Real) * L)
        calc
          2 * (q : Real) * L =
              2 * (Real.sqrt (q : Real) * Real.sqrt (q : Real)) * L := by
            rw [Real.mul_self_sqrt hqnonneg]
          _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_left hsqrtPos).mp hscaled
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
private theorem intervalCharacterSum_one_eq_sum_range (N q : Nat)
    (chi : DirichletCharacter Complex q) :
    intervalCharacterSum oneIntegerCoefficient 0 N q chi =
      ∑ i ∈ range N, chi ((i + 1 : Nat) : ZMod q) := by
  calc
    intervalCharacterSum oneIntegerCoefficient 0 N q chi =
        positiveCharacterSum (fun _ : Nat => (1 : Complex)) N q chi := by
      rfl
    _ = ∑ n ∈ Icc 1 N, chi (n : ZMod q) := by
      rw [positiveCharacterSum_eq_sum_nat]
      simp
    _ = ∑ i ∈ range N, chi ((i + 1 : Nat) : ZMod q) := by
      apply Finset.sum_bij (fun n _ => n - 1)
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        simp only [Finset.mem_range]
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_Icc] at hn₁ hn₂
        omega
      · intro i hi
        refine ⟨i + 1, ?_, ?_⟩
        · simp only [Finset.mem_Icc, Nat.one_le_iff_ne_zero, ne_eq]
          constructor
          · omega
          · exact Nat.succ_le_iff.mpr (Finset.mem_range.mp hi)
        · omega
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        congr 2
        omega
private theorem logWeightedCharacterPrefix_eq_sum_range (L q : Nat)
    (chi : DirichletCharacter Complex q) :
    logWeightedCharacterPrefix L q chi =
      ∑ i ∈ range L,
        (Real.log ((i + 1 : Nat) : Real) : Complex) *
          chi ((i + 1 : Nat) : ZMod q) := by
  unfold logWeightedCharacterPrefix
  apply Finset.sum_bij (fun n _ => n - 1)
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_range]
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_Icc] at hn₁ hn₂
    omega
  · intro i hi
    have hil : i < L := Finset.mem_range.mp hi
    refine ⟨i + 1, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    have hback : n - 1 + 1 = n := Nat.sub_add_cancel hn.1
    rw [hback]
private theorem logWeightedCharacterPrefix_by_parts (L q : Nat)
    (chi : DirichletCharacter Complex q) :
    logWeightedCharacterPrefix L q chi =
      (Real.log (L : Real) : Complex) *
          intervalCharacterSum oneIntegerCoefficient 0 L q chi -
        ∑ i ∈ range (L - 1),
          (Real.log ((i + 2 : Nat) : Real) -
              Real.log ((i + 1 : Nat) : Real) : Real) •
            intervalCharacterSum oneIntegerCoefficient 0 (i + 1) q chi := by
  by_cases hL : L = 0
  · simp [hL, logWeightedCharacterPrefix, intervalCharacterSum]
  rw [logWeightedCharacterPrefix_eq_sum_range]
  change (∑ i ∈ range L,
      Real.log ((i + 1 : Nat) : Real) • chi ((i + 1 : Nat) : ZMod q)) = _
  change _ = Real.log (L : Real) •
      intervalCharacterSum oneIntegerCoefficient 0 L q chi - _
  have hparts := Finset.sum_range_by_parts
    (fun i : Nat => Real.log ((i + 1 : Nat) : Real))
    (fun i : Nat => chi ((i + 1 : Nat) : ZMod q)) L
  rw [hparts]
  simp_rw [← intervalCharacterSum_one_eq_sum_range]
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL
  rw [Nat.sub_add_cancel hLpos]
private theorem sum_log_successive_differences (K : Nat) :
    ∑ i ∈ range K,
        (Real.log ((i + 2 : Nat) : Real) -
          Real.log ((i + 1 : Nat) : Real)) =
      Real.log ((K + 1 : Nat) : Real) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      ring
private theorem log_successive_difference_nonneg (i : Nat) :
    0 <= Real.log ((i + 2 : Nat) : Real) -
      Real.log ((i + 1 : Nat) : Real) := by
  apply sub_nonneg.mpr
  apply Real.log_le_log
  · positivity
  · exact_mod_cast (show i + 1 <= i + 2 by omega)
private theorem norm_logWeightedCharacterPrefix_le_of_prefix_bound
    (L q : Nat) (chi : DirichletCharacter Complex q) (B : Real)
    (hB : 0 <= B)
    (hprefix : ∀ k, k <= L ->
      ‖intervalCharacterSum oneIntegerCoefficient 0 k q chi‖ <= B) :
    ‖logWeightedCharacterPrefix L q chi‖ <=
      2 * B * Real.log ((L + 1 : Nat) : Real) := by
  by_cases hL : L = 0
  · simp [hL, logWeightedCharacterPrefix]
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL
  have hlogL : 0 <= Real.log (L : Real) := Real.log_natCast_nonneg L
  have hmain :
      ‖logWeightedCharacterPrefix L q chi‖ <=
        Real.log (L : Real) * B + Real.log (L : Real) * B := by
    rw [logWeightedCharacterPrefix_by_parts]
    calc
      ‖(Real.log (L : Real) : Complex) *
            intervalCharacterSum oneIntegerCoefficient 0 L q chi -
          ∑ i ∈ range (L - 1),
            (Real.log ((i + 2 : Nat) : Real) -
                Real.log ((i + 1 : Nat) : Real) : Real) •
              intervalCharacterSum oneIntegerCoefficient 0 (i + 1) q chi‖ <=
          ‖(Real.log (L : Real) : Complex) *
              intervalCharacterSum oneIntegerCoefficient 0 L q chi‖ +
            ‖∑ i ∈ range (L - 1),
              (Real.log ((i + 2 : Nat) : Real) -
                  Real.log ((i + 1 : Nat) : Real) : Real) •
                intervalCharacterSum oneIntegerCoefficient 0 (i + 1) q chi‖ :=
        norm_sub_le _ _
      _ <= Real.log (L : Real) * B +
          ∑ i ∈ range (L - 1),
            (Real.log ((i + 2 : Nat) : Real) -
              Real.log ((i + 1 : Nat) : Real)) * B := by
        apply add_le_add
        · rw [norm_mul]
          simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogL]
          exact mul_le_mul_of_nonneg_left (hprefix L le_rfl) hlogL
        · calc
            ‖∑ i ∈ range (L - 1),
                (Real.log ((i + 2 : Nat) : Real) -
                    Real.log ((i + 1 : Nat) : Real) : Real) •
                  intervalCharacterSum oneIntegerCoefficient 0 (i + 1) q chi‖ <=
                ∑ i ∈ range (L - 1),
                  ‖(Real.log ((i + 2 : Nat) : Real) -
                      Real.log ((i + 1 : Nat) : Real) : Real) •
                    intervalCharacterSum oneIntegerCoefficient 0 (i + 1) q chi‖ :=
              norm_sum_le _ _
            _ <= ∑ i ∈ range (L - 1),
                (Real.log ((i + 2 : Nat) : Real) -
                  Real.log ((i + 1 : Nat) : Real)) * B := by
              apply Finset.sum_le_sum
              intro i hi
              have hiL : i + 1 <= L := by
                have hirange := Finset.mem_range.mp hi
                omega
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (log_successive_difference_nonneg i)]
              exact mul_le_mul_of_nonneg_left (hprefix (i + 1) hiL)
                (log_successive_difference_nonneg i)
      _ = Real.log (L : Real) * B + Real.log (L : Real) * B := by
        rw [← Finset.sum_mul, sum_log_successive_differences]
        rw [Nat.sub_add_cancel hLpos]
  have hlogMono : Real.log (L : Real) <=
      Real.log ((L + 1 : Nat) : Real) := by
    apply Real.log_le_log
    · exact_mod_cast hLpos
    · exact_mod_cast (show L <= L + 1 by omega)
  calc
    ‖logWeightedCharacterPrefix L q chi‖ <=
        Real.log (L : Real) * B + Real.log (L : Real) * B := hmain
    _ = 2 * B * Real.log (L : Real) := by ring
    _ <= 2 * B * Real.log ((L + 1 : Nat) : Real) := by
      exact mul_le_mul_of_nonneg_left hlogMono (by positivity)
private theorem norm_logWeightedCharacterPrefix_le {q : Nat} [NeZero q]
    (hq : 1 < q) {chi : DirichletCharacter Complex q}
    (hchi : DirichletCharacter.IsPrimitive chi) (L : Nat) :
    ‖logWeightedCharacterPrefix L q chi‖ <=
      4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
        Real.log ((L + 1 : Nat) : Real) := by
  have hlogq : 0 <= Real.log (2 * (q : Real)) := by
    apply Real.log_nonneg
    have : (1 : Real) <= (q : Real) := by exact_mod_cast hq.le
    linarith
  have hbound := norm_logWeightedCharacterPrefix_le_of_prefix_bound
    L q chi (2 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)))
    (by positivity) (fun k hk => polyaVinogradov hq hchi 0 k)
  convert hbound using 1
  all_goals ring
private theorem norm_logWeightedCharacterPrefix_trivial (L q : Nat)
    (chi : DirichletCharacter Complex q) :
    ‖logWeightedCharacterPrefix L q chi‖ <=
      (L : Real) * Real.log ((L + 1 : Nat) : Real) := by
  unfold logWeightedCharacterPrefix
  calc
    ‖∑ n ∈ Icc 1 L,
        (Real.log (n : Real) : Complex) * chi (n : ZMod q)‖ <=
        ∑ n ∈ Icc 1 L,
          ‖(Real.log (n : Real) : Complex) * chi (n : ZMod q)‖ :=
      norm_sum_le _ _
    _ <= ∑ n ∈ Icc 1 L,
        Real.log ((L + 1 : Nat) : Real) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnBounds := Finset.mem_Icc.mp hn
      have hlogn : 0 <= Real.log (n : Real) := Real.log_natCast_nonneg n
      have hlog : Real.log (n : Real) <=
          Real.log ((L + 1 : Nat) : Real) := by
        apply Real.log_le_log
        · exact_mod_cast (show 0 < n by omega)
        · exact_mod_cast (show n <= L + 1 by omega)
      calc
        ‖(Real.log (n : Real) : Complex) * chi (n : ZMod q)‖ =
            Real.log (n : Real) * ‖chi (n : ZMod q)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogn]
        _ <= Real.log (n : Real) * 1 := by
          exact mul_le_mul_of_nonneg_left
            (DirichletCharacter.norm_le_one chi (n : ZMod q)) hlogn
        _ <= Real.log ((L + 1 : Nat) : Real) := by simpa using hlog
    _ = (L : Real) * Real.log ((L + 1 : Nat) : Real) := by simp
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
private theorem vaughanS1_eq_typeIOneCharacterSum (v y q : Nat)
    (chi : DirichletCharacter Complex q) :
    vaughanS1 v y (fun n => chi (n : ZMod q)) =
      typeIOneCharacterSum v y q chi := by
  unfold vaughanS1 weightedKernelSum
  simp_rw [typeI1Kernel_apply]
  push_cast
  simp_rw [Finset.sum_mul]
  have hreindex :
      (∑ n ∈ Icc 1 y, ∑ pair ∈ Nat.divisorsAntidiagonal n,
        (((if pair.1 <= v then
            ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.1 : Real)
          else 0) : Real) : Complex) * Complex.log (pair.2 : Complex) * chi (n : ZMod q)) =
        ∑ n ∈ Icc 1 y, ∑ pair ∈ Nat.divisorsAntidiagonal n,
          (((if pair.1 <= v then
              ((ArithmeticFunction.moebius : ArithmeticFunction Real) pair.1 : Real)
            else 0) : Real) : Complex) * Complex.log (pair.2 : Complex) *
              chi ((pair.1 * pair.2 : Nat) : ZMod q) := by
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro pair hp
    rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
  rw [hreindex]
  have hhyper := sum_divisorsAntidiagonal_Icc_eq_hyperbola
    (fun m k =>
      ((((if m <= v then
          ((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real)
        else 0) : Real) : Complex) * Complex.log (k : Complex) *
          chi ((m * k : Nat) : ZMod q))) y
  rw [hhyper]
  unfold typeIOneCharacterSum
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hmv : m <= v
  · simp only [hmv, if_true]
    unfold logWeightedCharacterPrefix
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hchiMul : chi ((m * k : Nat) : ZMod q) =
        chi (m : ZMod q) * chi (k : ZMod q) := by
      rw [Nat.cast_mul, map_mul]
    rw [hchiMul, ← Complex.natCast_log]
    ring
  · simp [hmv]
private theorem norm_realMoebius_le_one (m : Nat) :
    ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex)‖ <= 1 := by
  rcases ArithmeticFunction.moebius_eq_or m with hzero | hone | hneg
  · simp [hzero]
  · simp [hone]
  · simp [hneg]
private theorem norm_typeIOneCharacterSum_le {q : Nat} [NeZero q]
    (hq : 1 < q) {chi : DirichletCharacter Complex q}
    (hchi : DirichletCharacter.IsPrimitive chi) (v y : Nat) :
    ‖typeIOneCharacterSum v y q chi‖ <=
      (v : Real) *
        (4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
          Real.log ((y + 1 : Nat) : Real)) := by
  let C : Real :=
    4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
      Real.log ((y + 1 : Nat) : Real)
  have hlogq : 0 <= Real.log (2 * (q : Real)) := by
    apply Real.log_nonneg
    have : (1 : Real) <= (q : Real) := by exact_mod_cast hq.le
    linarith
  have hlogy : 0 <= Real.log ((y + 1 : Nat) : Real) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 <= y + 1 by omega)
  have hfront : 0 <=
      4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) := by
    positivity
  have hC : 0 <= C := by
    dsimp [C]
    exact mul_nonneg hfront hlogy
  let active : Finset Nat := (Icc 1 y).filter fun m => m <= v
  have hrewrite : typeIOneCharacterSum v y q chi =
      ∑ m ∈ active,
        (((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi := by
    unfold typeIOneCharacterSum active
    rw [Finset.sum_filter]
  have hterm : ∀ m ∈ active,
      ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ <= C := by
    intro m hm
    have hprefix : ‖logWeightedCharacterPrefix (y / m) q chi‖ <= C := by
      calc
        ‖logWeightedCharacterPrefix (y / m) q chi‖ <=
            4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
              Real.log (((y / m) + 1 : Nat) : Real) :=
          norm_logWeightedCharacterPrefix_le hq hchi (y / m)
        _ <= C := by
          dsimp [C]
          have hnat : y / m + 1 <= y + 1 :=
            Nat.add_le_add_right (Nat.div_le_self y m) 1
          have hlog : Real.log (((y / m) + 1 : Nat) : Real) <=
              Real.log ((y + 1 : Nat) : Real) := by
            apply Real.log_le_log
            · positivity
            · exact_mod_cast hnat
          exact mul_le_mul_of_nonneg_left hlog hfront
    calc
      ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ =
          ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex)‖ *
            ‖chi (m : ZMod q)‖ *
              ‖logWeightedCharacterPrefix (y / m) q chi‖ := by
        rw [norm_mul, norm_mul]
      _ <= 1 * 1 * C := by
        gcongr
        · exact norm_realMoebius_le_one m
        · exact DirichletCharacter.norm_le_one chi (m : ZMod q)
      _ = C := by ring
  have hactive : active ⊆ Icc 1 v := by
    intro m hm
    simp only [active, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨hm.1.1, hm.2⟩
  have hcardNat : active.card <= v := by
    have := Finset.card_le_card hactive
    simpa using this
  have hcard : (active.card : Real) <= (v : Real) := by exact_mod_cast hcardNat
  rw [hrewrite]
  calc
    ‖∑ m ∈ active,
        (((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ <=
        ∑ m ∈ active,
          ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
            chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ :=
      norm_sum_le _ _
    _ <= ∑ m ∈ active, C := by
      exact Finset.sum_le_sum hterm
    _ = (active.card : Real) * C := by simp
    _ <= (v : Real) * C := mul_le_mul_of_nonneg_right hcard hC
    _ = (v : Real) *
        (4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
          Real.log ((y + 1 : Nat) : Real)) := by rfl
private theorem harmonic_le_three_log_add_one (y : Nat) :
    (harmonic y : Real) <= 3 * Real.log ((y + 1 : Nat) : Real) := by
  by_cases hy : y = 0
  · simp [hy]
  have hypos : 0 < y := Nat.pos_of_ne_zero hy
  have hlogMono : Real.log (y : Real) <=
      Real.log ((y + 1 : Nat) : Real) := by
    apply Real.log_le_log
    · exact_mod_cast hypos
    · exact_mod_cast (show y <= y + 1 by omega)
  have hhalfLogTwo : (1 / 2 : Real) <= Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlogTwo : Real.log 2 <= Real.log ((y + 1 : Nat) : Real) := by
    apply Real.log_le_log
    · norm_num
    · exact_mod_cast (show 2 <= y + 1 by omega)
  calc
    (harmonic y : Real) <= 1 + Real.log (y : Real) :=
      harmonic_le_one_add_log y
    _ <= 3 * Real.log ((y + 1 : Nat) : Real) := by linarith
private theorem norm_typeIOneCharacterSum_trivial (v y q : Nat)
    (chi : DirichletCharacter Complex q) :
    ‖typeIOneCharacterSum v y q chi‖ <=
      3 * (y : Real) * Real.log ((y + 1 : Nat) : Real) ^ 2 := by
  let active : Finset Nat := (Icc 1 y).filter fun m => m <= v
  have hrewrite : typeIOneCharacterSum v y q chi =
      ∑ m ∈ active,
        (((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi := by
    unfold typeIOneCharacterSum active
    rw [Finset.sum_filter]
  have hlogy : 0 <= Real.log ((y + 1 : Nat) : Real) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 <= y + 1 by omega)
  have hterm : ∀ m ∈ active,
      ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ <=
        (y : Real) * (m : Real)⁻¹ * Real.log ((y + 1 : Nat) : Real) := by
    intro m hm
    have hmActive := Finset.mem_filter.mp hm
    have hmpos : 0 < m := (Finset.mem_Icc.mp hmActive.1).1
    have hprefix : ‖logWeightedCharacterPrefix (y / m) q chi‖ <=
        (y : Real) * (m : Real)⁻¹ * Real.log ((y + 1 : Nat) : Real) := by
      have hfloor : ((y / m : Nat) : Real) <= (y : Real) / (m : Real) :=
        Nat.cast_div_le
      have hnat : y / m + 1 <= y + 1 :=
        Nat.add_le_add_right (Nat.div_le_self y m) 1
      have hlog : Real.log (((y / m) + 1 : Nat) : Real) <=
          Real.log ((y + 1 : Nat) : Real) := by
        apply Real.log_le_log
        · positivity
        · exact_mod_cast hnat
      calc
        ‖logWeightedCharacterPrefix (y / m) q chi‖ <=
            ((y / m : Nat) : Real) *
              Real.log (((y / m) + 1 : Nat) : Real) :=
          norm_logWeightedCharacterPrefix_trivial (y / m) q chi
        _ <= ((y : Real) / (m : Real)) *
              Real.log (((y / m) + 1 : Nat) : Real) :=
          mul_le_mul_of_nonneg_right hfloor (Real.log_natCast_nonneg _)
        _ <= ((y : Real) / (m : Real)) *
              Real.log ((y + 1 : Nat) : Real) := by
          exact mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = (y : Real) * (m : Real)⁻¹ *
              Real.log ((y + 1 : Nat) : Real) := by
          rw [div_eq_mul_inv]
    calc
      ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ =
          ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex)‖ *
            ‖chi (m : ZMod q)‖ *
              ‖logWeightedCharacterPrefix (y / m) q chi‖ := by
        rw [norm_mul, norm_mul]
      _ <= 1 * 1 *
          ((y : Real) * (m : Real)⁻¹ * Real.log ((y + 1 : Nat) : Real)) := by
        gcongr
        · exact norm_realMoebius_le_one m
        · exact DirichletCharacter.norm_le_one chi (m : ZMod q)
      _ = (y : Real) * (m : Real)⁻¹ *
          Real.log ((y + 1 : Nat) : Real) := by ring
  have hactive : active ⊆ Icc 1 y := by
    exact fun m hm => (Finset.mem_filter.mp hm).1
  have hharmonic :
      ∑ m ∈ Icc 1 y, (m : Real)⁻¹ = (harmonic y : Real) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [hrewrite]
  calc
    ‖∑ m ∈ active,
        (((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
          chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ <=
        ∑ m ∈ active,
          ‖(((ArithmeticFunction.moebius : ArithmeticFunction Real) m : Real) : Complex) *
            chi (m : ZMod q) * logWeightedCharacterPrefix (y / m) q chi‖ :=
      norm_sum_le _ _
    _ <= ∑ m ∈ active,
        (y : Real) * (m : Real)⁻¹ *
          Real.log ((y + 1 : Nat) : Real) := Finset.sum_le_sum hterm
    _ <= ∑ m ∈ Icc 1 y,
        (y : Real) * (m : Real)⁻¹ *
          Real.log ((y + 1 : Nat) : Real) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hactive
      intro m hmAll hmActive
      positivity
    _ = (y : Real) * (harmonic y : Real) *
        Real.log ((y + 1 : Nat) : Real) := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.sum_mul, hharmonic]
    _ <= (y : Real) *
        (3 * Real.log ((y + 1 : Nat) : Real)) *
          Real.log ((y + 1 : Nat) : Real) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (harmonic_le_three_log_add_one y) (by positivity)) hlogy
    _ = 3 * (y : Real) * Real.log ((y + 1 : Nat) : Real) ^ 2 := by ring
private theorem primitiveCharacters_card_le_totient (q : Nat) [NeZero q] :
    (primitiveCharacters q).card <= q.totient := by
  calc
    (primitiveCharacters q).card <=
        (Finset.univ : Finset (DirichletCharacter Complex q)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = q.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex q
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
private theorem maximalVaughanS1Norm_le {q : Nat} [NeZero q]
    (hq : 1 < q) {chi : DirichletCharacter Complex q}
    (hchi : DirichletCharacter.IsPrimitive chi) (v X : Nat) :
    maximalVaughanS1Norm v X q chi <=
      (v : Real) *
        (4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
          Real.log ((X + 1 : Nat) : Real)) := by
  unfold maximalVaughanS1Norm
  apply Finset.sup'_le
  intro Y hY
  have hYX : Y <= X := by
    have := Finset.mem_range.mp hY
    omega
  rw [vaughanS1_eq_typeIOneCharacterSum]
  apply (norm_typeIOneCharacterSum_le hq hchi v Y).trans
  have hlog : Real.log ((Y + 1 : Nat) : Real) <=
      Real.log ((X + 1 : Nat) : Real) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast Nat.add_le_add_right hYX 1
  have hlogq : 0 <= Real.log (2 * (q : Real)) := by
    apply Real.log_nonneg
    have : (1 : Real) <= (q : Real) := by exact_mod_cast hq.le
    linarith
  gcongr
private theorem maximalVaughanS1Norm_trivial (v X q : Nat)
    (chi : DirichletCharacter Complex q) :
    maximalVaughanS1Norm v X q chi <=
      3 * (X : Real) * Real.log ((X + 1 : Nat) : Real) ^ 2 := by
  unfold maximalVaughanS1Norm
  apply Finset.sup'_le
  intro Y hY
  have hYX : Y <= X := by
    have := Finset.mem_range.mp hY
    omega
  rw [vaughanS1_eq_typeIOneCharacterSum]
  apply (norm_typeIOneCharacterSum_trivial v Y q chi).trans
  have hlog : Real.log ((Y + 1 : Nat) : Real) <=
      Real.log ((X + 1 : Nat) : Real) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast Nat.add_le_add_right hYX 1
  have hlogY := Real.log_natCast_nonneg (Y + 1)
  have hlogX := Real.log_natCast_nonneg (X + 1)
  gcongr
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
private theorem weighted_primitive_maximalVaughanS1_le {q : Nat} [NeZero q]
    (hq : 1 < q) (v X : Nat) :
    ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q, maximalVaughanS1Norm v X q chi <=
      (q : Real) * (v : Real) *
        (4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
          Real.log ((X + 1 : Nat) : Real)) := by
  classical
  let B : Real := (v : Real) *
    (4 * Real.sqrt (q : Real) * Real.log (2 * (q : Real)) *
      Real.log ((X + 1 : Nat) : Real))
  have hB : 0 <= B := by
    dsimp [B]
    have hlogq : 0 <= Real.log (2 * (q : Real)) := by
      apply Real.log_nonneg
      have : (1 : Real) <= (q : Real) := by exact_mod_cast hq.le
      linarith
    positivity
  have hchars :
      ∑ chi ∈ primitiveCharacters q, maximalVaughanS1Norm v X q chi <=
        (q.totient : Real) * B := by
    calc
      _ <= ∑ chi ∈ primitiveCharacters q, B := by
        apply Finset.sum_le_sum
        intro chi hchiMem
        have hchi : DirichletCharacter.IsPrimitive chi := by
          simpa [primitiveCharacters] using (Finset.mem_filter.mp hchiMem).2
        exact maximalVaughanS1Norm_le hq hchi v X
      _ = ((primitiveCharacters q).card : Real) * B := by simp
      _ <= (q.totient : Real) * B := by
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast primitiveCharacters_card_le_totient q) hB
  have hphi : 0 < (q.totient : Real) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  calc
    _ <= ((q : Real) / (q.totient : Real)) * ((q.totient : Real) * B) :=
      mul_le_mul_of_nonneg_left hchars (by positivity)
    _ = (q : Real) * B := by field_simp
    _ = _ := by dsimp [B]; ring
private theorem nontrivialTypeIOneMaximalMean_le (v X Q : Nat) :
    nontrivialTypeIOneMaximalMean v X Q <=
      4 * (v : Real) * (Q : Real) ^ 2 * Real.sqrt (Q : Real) *
        Real.log (2 * (Q : Real)) * Real.log ((X + 1 : Nat) : Real) := by
  let D : Real := (Q : Real) * (v : Real) *
    (4 * Real.sqrt (Q : Real) * Real.log (2 * (Q : Real)) *
      Real.log ((X + 1 : Nat) : Real))
  have hD : 0 <= D := by
    dsimp [D]
    by_cases hQ : Q = 0
    · simp [hQ]
    · have hlogQ : 0 <= Real.log (2 * (Q : Real)) := by
        apply Real.log_nonneg
        have : (1 : Real) <= (Q : Real) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ
        linarith
      positivity
  have hterm : ∀ q ∈ Icc 2 Q,
      ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q, maximalVaughanS1Norm v X q chi <= D := by
    intro q hqMem
    have hqBounds := Finset.mem_Icc.mp hqMem
    let _ : NeZero q := ⟨(by omega)⟩
    apply (weighted_primitive_maximalVaughanS1_le (show 1 < q by omega) v X).trans
    dsimp [D]
    have hqcast : (q : Real) <= (Q : Real) := by exact_mod_cast hqBounds.2
    have hsqrt := Real.sqrt_le_sqrt hqcast
    have hlog : Real.log (2 * (q : Real)) <= Real.log (2 * (Q : Real)) := by
      apply Real.log_le_log
      · exact mul_pos (by norm_num) (by exact_mod_cast (show 0 < q by omega))
      · nlinarith
    have hlogq : 0 <= Real.log (2 * (q : Real)) := by
      apply Real.log_nonneg
      have : (1 : Real) <= (q : Real) := by exact_mod_cast (show 1 <= q by omega)
      linarith
    have hlogX : 0 <= Real.log ((X + 1 : Nat) : Real) :=
      Real.log_natCast_nonneg (X + 1)
    gcongr
  unfold nontrivialTypeIOneMaximalMean
  calc
    _ <= ∑ q ∈ Icc 2 Q, D := Finset.sum_le_sum hterm
    _ = ((Icc 2 Q).card : Real) * D := by simp
    _ <= (Q : Real) * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      exact_mod_cast (show (Icc 2 Q).card <= Q by simp)
    _ = _ := by dsimp [D]; ring
end BombieriVinogradov.VaughanMeanValue
end
end

set_option autoImplicit false
open Complex Finset Real
open scoped BigOperators
open BombieriVinogradov
open BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve

theorem _root_.P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_typeIOneMaximalMean_le (v X Q : Nat) (hQ : 1 <= Q) :
    typeIOneMaximalMean v X Q <=
      3 * (X : Real) * Real.log ((X + 1 : Nat) : Real) ^ 2 +
        4 * (v : Real) * (Q : Real) ^ 2 * Real.sqrt (Q : Real) *
          Real.log (2 * (Q : Real)) * Real.log ((X + 1 : Nat) : Real) := by
  have hlevel :
      (((1 : Nat) : Real) / ((1 : Nat).totient : Real)) *
          ∑ chi ∈ primitiveCharacters 1, maximalVaughanS1Norm v X 1 chi <=
        3 * (X : Real) * Real.log ((X + 1 : Nat) : Real) ^ 2 := by
    let B : Real := 3 * (X : Real) * Real.log ((X + 1 : Nat) : Real) ^ 2
    have hB : 0 <= B := by dsimp [B]; positivity
    have hsum : ∑ chi ∈ primitiveCharacters 1, maximalVaughanS1Norm v X 1 chi <= B := by
      calc
        _ <= ∑ chi ∈ primitiveCharacters 1, B := by
          apply Finset.sum_le_sum
          intro chi hchi
          exact maximalVaughanS1Norm_trivial v X 1 chi
        _ = ((primitiveCharacters 1).card : Real) * B := by simp
        _ <= B := by
          have hcard : ((primitiveCharacters 1).card : Real) <= 1 := by
            exact_mod_cast primitiveCharacters_card_le_totient 1
          nlinarith
    norm_num
    simpa [B] using hsum
  have hsplit : typeIOneMaximalMean v X Q =
      (((1 : Nat) : Real) / ((1 : Nat).totient : Real)) *
          ∑ chi ∈ primitiveCharacters 1, maximalVaughanS1Norm v X 1 chi +
        nontrivialTypeIOneMaximalMean v X Q := by
    unfold typeIOneMaximalMean nontrivialTypeIOneMaximalMean
    rw [← Finset.insert_Icc_succ_left_eq_Icc hQ]
    rw [Finset.sum_insert (by simp)]
    simp
  rw [hsplit]
  exact add_le_add hlevel (nontrivialTypeIOneMaximalMean_le v X Q)
