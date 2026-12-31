/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `BombieriVinogradov.VaughanMeanValue.vaughanMean_le_preoptimized`, Prove2Me theorem 87c5ce3f-d522-55bf-8387-0ca516b0dd0a
  https://prove2.me/theorems/87c5ce3f-d522-55bf-8387-0ca516b0dd0a
Submission 2f17c8f1-a58d-4917-9384-1d20e952e1bc by bm,
  submitted 2026-12-23 08:31 UTC, accepted 2026-12-23 08:33 UTC.
Statement by bm, published 2026-12-23 08:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 08:33 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_vaughanMean_le_preoptimized`;
  78 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_PolyaVinogradov
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIIDyadic
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIISum
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIOne
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeITwo
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeITwoDyadic
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeITwoMean
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeITwoSum
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_0e80bf1a3059
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_VaughanAssembly
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_VaughanRemainder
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
import Theorems.Thm_BombieriVinogradov_VaughanMeanValue_typeIIDyadicMean_le_sum_activeMajorants
import Theorems.Thm_BombieriVinogradov_VaughanMeanValue_typeIOneMaximalMean_le
import Theorems.Thm_BombieriVinogradov_VaughanMeanValue_typeITwoLargeMean_le_sourceScale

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
/-- Vaughan's exact arithmetic-function identity with the corrected Type II sign. -/
private theorem vaughanKernelIdentity (u v : Nat) :
    ArithmeticFunction.vonMangoldt =
      typeI1Kernel v - typeI2Kernel u v + typeIIKernel u v + lambdaHead u := by
  have hzetaMu :
      (ArithmeticFunction.zeta : ArithmeticFunction Real) *
          (ArithmeticFunction.moebius : ArithmeticFunction Real) = 1 :=
    ArithmeticFunction.coe_zeta_mul_coe_moebius
  calc
    ArithmeticFunction.vonMangoldt =
        ArithmeticFunction.log *
          (ArithmeticFunction.moebius : ArithmeticFunction Real) :=
      ArithmeticFunction.log_mul_moebius_eq_vonMangoldt.symm
    _ = typeI1Kernel v - typeI2Kernel u v + typeIIKernel u v + lambdaHead u := by
      calc
        ArithmeticFunction.log *
            (ArithmeticFunction.moebius : ArithmeticFunction Real) =
          typeI1Kernel v - typeI2Kernel u v + typeIIKernel u v + lambdaHead u +
            lambdaHead u *
              ((ArithmeticFunction.zeta : ArithmeticFunction Real) *
                (ArithmeticFunction.moebius : ArithmeticFunction Real) - 1) := by
            unfold typeI1Kernel typeI2Kernel typeIIKernel
            ring
        _ = _ := by rw [hzetaMu]; simp
/-- Explicit second Type I coefficient, including the two truncated factors. -/
private theorem typeI2Kernel_apply (u v n : Nat) :
    typeI2Kernel u v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        (∑ factors ∈ Nat.divisorsAntidiagonal pair.1,
          (if factors.1 <= u then ArithmeticFunction.vonMangoldt factors.1 else 0) *
            (if factors.2 <= v then
              ((ArithmeticFunction.moebius : ArithmeticFunction Real) factors.2)
            else 0)) *
          ((ArithmeticFunction.zeta : ArithmeticFunction Real) pair.2) := by
  unfold typeI2Kernel
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro pair hpair
  apply congrArg (fun value : Real =>
    value * ((ArithmeticFunction.zeta : ArithmeticFunction Real) pair.2))
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro factors hfactors
  simp [lambdaHead, moebiusHead, truncateLE]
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
open BombieriVinogradov.VaughanIdentity
private theorem typeI2Kernel_apply_coefficients (u v n : Nat) :
    typeI2Kernel u v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        typeITwoKernelCoefficient u v pair.1 *
          ((ArithmeticFunction.zeta : ArithmeticFunction Real) pair.2) := by
  rw [typeI2Kernel_apply]
  rfl
private theorem typeITwoKernelCoefficient_abs_le_log (u v m : Nat) :
    |typeITwoKernelCoefficient u v m| <= Real.log (m : Real) := by
  calc
    |typeITwoKernelCoefficient u v m| <=
        ∑ factors ∈ Nat.divisorsAntidiagonal m,
          |(if factors.1 <= u then ArithmeticFunction.vonMangoldt factors.1 else 0) *
            (if factors.2 <= v then
              ((ArithmeticFunction.moebius : ArithmeticFunction Real) factors.2)
            else 0)| := by
      unfold typeITwoKernelCoefficient
      exact Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ factors ∈ Nat.divisorsAntidiagonal m,
          ArithmeticFunction.vonMangoldt factors.1 *
            ((ArithmeticFunction.zeta : ArithmeticFunction Real) factors.2) := by
      apply Finset.sum_le_sum
      intro factors hfactors
      have hright : Ne factors.2 0 :=
        Nat.right_ne_zero_of_mem_divisorsAntidiagonal hfactors
      have hlambda : 0 <= ArithmeticFunction.vonMangoldt factors.1 :=
        ArithmeticFunction.vonMangoldt_nonneg
      by_cases hleftCutoff : factors.1 <= u
      · by_cases hrightCutoff : factors.2 <= v
        · rcases ArithmeticFunction.moebius_eq_or factors.2 with hzero | hone | hneg
          · simp [hleftCutoff, hrightCutoff, hzero,
              ArithmeticFunction.zeta_apply_ne hright,
              ArithmeticFunction.vonMangoldt_nonneg]
          · simp [hleftCutoff, hrightCutoff, hone,
              ArithmeticFunction.zeta_apply_ne hright,
              abs_of_nonneg hlambda]
          · simp [hleftCutoff, hrightCutoff, hneg,
              ArithmeticFunction.zeta_apply_ne hright,
              abs_of_nonneg hlambda]
        · simp [hleftCutoff, hrightCutoff,
            ArithmeticFunction.zeta_apply_ne hright,
            ArithmeticFunction.vonMangoldt_nonneg]
      · simp [hleftCutoff, ArithmeticFunction.zeta_apply_ne hright,
          ArithmeticFunction.vonMangoldt_nonneg]
    _ = (ArithmeticFunction.vonMangoldt *
        (ArithmeticFunction.zeta : ArithmeticFunction Real)) m := by
      rw [ArithmeticFunction.mul_apply]
    _ = Real.log (m : Real) := by
      rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      rfl
private theorem vaughanS2_eq_typeITwoCharacterSum (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) :
    vaughanS2 u v Y (fun n => chi (n : ZMod q)) =
      typeITwoCharacterSum u v Y q chi := by
  unfold vaughanS2 weightedKernelSum
  simp_rw [typeI2Kernel_apply_coefficients]
  push_cast
  simp_rw [Finset.sum_mul]
  have hreindex :
      (∑ k ∈ Icc 1 Y, ∑ pair ∈ Nat.divisorsAntidiagonal k,
        (typeITwoKernelCoefficient u v pair.1 : Complex) *
          (((ArithmeticFunction.zeta : ArithmeticFunction Real) pair.2 : Real) : Complex) *
            chi (k : ZMod q)) =
        ∑ k ∈ Icc 1 Y, ∑ pair ∈ Nat.divisorsAntidiagonal k,
          (typeITwoKernelCoefficient u v pair.1 : Complex) *
            (((ArithmeticFunction.zeta : ArithmeticFunction Real) pair.2 : Real) : Complex) *
              chi ((pair.1 * pair.2 : Nat) : ZMod q) := by
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro pair hpair
    rw [(Nat.mem_divisorsAntidiagonal.mp hpair).1]
  rw [hreindex]
  have hhyper := sum_divisorsAntidiagonal_Icc_eq_hyperbola
    (fun m n =>
      (typeITwoKernelCoefficient u v m : Complex) *
        (((ArithmeticFunction.zeta : ArithmeticFunction Real) n : Real) : Complex) *
          chi ((m * n : Nat) : ZMod q)) Y
  rw [hhyper]
  unfold typeITwoCharacterSum
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : Ne n 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
  simp [ArithmeticFunction.zeta_apply_ne hn0]
private theorem intervalCharacterSum_one_eq_Icc (L q : Nat)
    (chi : DirichletCharacter Complex q) :
    intervalCharacterSum oneIntegerCoefficient 0 L q chi =
      ∑ n ∈ Icc 1 L, chi (n : ZMod q) := by
  calc
    intervalCharacterSum oneIntegerCoefficient 0 L q chi =
        positiveCharacterSum (fun _ : Nat => (1 : Complex)) L q chi := by
      rfl
    _ = ∑ n ∈ Icc 1 L, chi (n : ZMod q) := by
      rw [positiveCharacterSum_eq_sum_nat]
      simp
private theorem typeITwoInnerSum_eq_prefix (u v Y m q : Nat)
    (chi : DirichletCharacter Complex q) :
    (∑ n ∈ Icc 1 (Y / m),
      (typeITwoKernelCoefficient u v m : Complex) *
        chi ((m * n : Nat) : ZMod q)) =
      (typeITwoKernelCoefficient u v m : Complex) * chi (m : ZMod q) *
        intervalCharacterSum oneIntegerCoefficient 0 (Y / m) q chi := by
  rw [intervalCharacterSum_one_eq_Icc]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Nat.cast_mul, map_mul]
  ring
private theorem typeITwoCharacterSum_eq_small_add_large (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) :
    typeITwoCharacterSum u v Y q chi =
      typeITwoSmallCharacterSum u v Y q chi +
        typeITwoLargeCharacterSum u v Y q chi := by
  let F : Nat -> Complex := fun m =>
    ∑ n ∈ Icc 1 (Y / m),
      (typeITwoKernelCoefficient u v m : Complex) *
        chi ((m * n : Nat) : ZMod q)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Icc 1 Y) (fun m => m <= u) F
  unfold typeITwoCharacterSum typeITwoSmallCharacterSum typeITwoLargeCharacterSum
  change (∑ m ∈ Icc 1 Y, F m) =
    (∑ m ∈ (Icc 1 Y).filter (fun m => m <= u), F m) +
      ∑ m ∈ (Icc 1 Y).filter (fun m => u < m), F m
  rw [hsplit.symm]
  simp only [not_le]
private theorem norm_typeITwoSmallCharacterSum_le {q : Nat} [NeZero q]
    (hq : 1 < q) {chi : DirichletCharacter Complex q}
    (hchi : DirichletCharacter.IsPrimitive chi) (u v Y : Nat) :
    ‖typeITwoSmallCharacterSum u v Y q chi‖ <=
      (u : Real) *
        (2 * Real.log (u : Real) * Real.sqrt (q : Real) *
          Real.log (2 * (q : Real))) := by
  let active : Finset Nat := (Icc 1 Y).filter fun m => m <= u
  let C : Real :=
    2 * Real.log (u : Real) * Real.sqrt (q : Real) *
      Real.log (2 * (q : Real))
  have hlogq : 0 <= Real.log (2 * (q : Real)) := by
    apply Real.log_nonneg
    have hqone : (1 : Real) <= (q : Real) := by exact_mod_cast hq.le
    linarith
  have hterm : ∀ m ∈ active,
      ‖∑ n ∈ Icc 1 (Y / m),
        (typeITwoKernelCoefficient u v m : Complex) *
          chi ((m * n : Nat) : ZMod q)‖ <= C := by
    intro m hm
    have hmData := Finset.mem_filter.mp hm
    have hmpos : 0 < m := (Finset.mem_Icc.mp hmData.1).1
    have hupos : 0 < u := lt_of_lt_of_le hmpos hmData.2
    have hlogu : 0 <= Real.log (u : Real) :=
      Real.log_nonneg (by exact_mod_cast hupos)
    have hcoeff : ‖(typeITwoKernelCoefficient u v m : Complex)‖ <=
        Real.log (u : Real) := by
      calc
        ‖(typeITwoKernelCoefficient u v m : Complex)‖ =
            |typeITwoKernelCoefficient u v m| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        _ <= Real.log (m : Real) := typeITwoKernelCoefficient_abs_le_log u v m
        _ <= Real.log (u : Real) := by
          apply Real.log_le_log
          · exact_mod_cast hmpos
          · exact_mod_cast hmData.2
    rw [typeITwoInnerSum_eq_prefix]
    calc
      ‖(typeITwoKernelCoefficient u v m : Complex) * chi (m : ZMod q) *
          intervalCharacterSum oneIntegerCoefficient 0 (Y / m) q chi‖ =
          ‖(typeITwoKernelCoefficient u v m : Complex)‖ *
            ‖chi (m : ZMod q)‖ *
              ‖intervalCharacterSum oneIntegerCoefficient 0 (Y / m) q chi‖ := by
        rw [norm_mul, norm_mul]
      _ <= Real.log (u : Real) * 1 *
          (2 * Real.sqrt (q : Real) * Real.log (2 * (q : Real))) := by
        gcongr
        · exact DirichletCharacter.norm_le_one chi (m : ZMod q)
        · exact polyaVinogradov hq hchi 0 (Y / m)
      _ = C := by
        dsimp [C]
        ring
  have hactive : active ⊆ Icc 1 u := by
    intro m hm
    have hmData := Finset.mem_filter.mp hm
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmData.1).1, hmData.2⟩
  have hcard : ((active.card : Nat) : Real) <= (u : Real) := by
    have hcardNat : active.card <= u := by
      calc
        active.card <= (Icc 1 u).card := Finset.card_le_card hactive
        _ = u := by simp
    exact_mod_cast hcardNat
  have hC : 0 <= C := by
    by_cases hu : u = 0
    · simp [C, hu]
    · dsimp [C]
      have hlogu : 0 <= Real.log (u : Real) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu)
      positivity
  unfold typeITwoSmallCharacterSum
  change ‖∑ m ∈ active, ∑ n ∈ Icc 1 (Y / m),
      (typeITwoKernelCoefficient u v m : Complex) *
        chi ((m * n : Nat) : ZMod q)‖ <= _
  calc
    _ <= ∑ m ∈ active, ‖∑ n ∈ Icc 1 (Y / m),
        (typeITwoKernelCoefficient u v m : Complex) *
          chi ((m * n : Nat) : ZMod q)‖ := norm_sum_le _ _
    _ <= ∑ m ∈ active, C := Finset.sum_le_sum hterm
    _ = (active.card : Real) * C := by simp
    _ <= (u : Real) * C := mul_le_mul_of_nonneg_right hcard hC
    _ = (u : Real) *
        (2 * Real.log (u : Real) * Real.sqrt (q : Real) *
          Real.log (2 * (q : Real))) := by
      dsimp [C]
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
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanIdentity
private theorem norm_vaughanS4_le (u Y q : Nat)
    (chi : DirichletCharacter Complex q) :
    ‖vaughanS4 u Y (fun n => chi (n : ZMod q))‖ <=
      (u : Real) * Real.log ((u + 1 : Nat) : Real) := by
  let active : Finset Nat := (Icc 1 Y).filter fun n => n <= u
  have hterm : ∀ n ∈ active,
      ‖(ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)‖ <=
        Real.log ((u + 1 : Nat) : Real) := by
    intro n hn
    have hnData := Finset.mem_filter.mp hn
    have hnpos : 0 < n := (Finset.mem_Icc.mp hnData.1).1
    calc
      _ = ArithmeticFunction.vonMangoldt n * ‖chi (n : ZMod q)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ <= Real.log (n : Real) * 1 := by
        exact mul_le_mul ArithmeticFunction.vonMangoldt_le_log
          (DirichletCharacter.norm_le_one chi (n : ZMod q))
          (norm_nonneg _) (Real.log_natCast_nonneg n)
      _ <= Real.log ((u + 1 : Nat) : Real) := by
        rw [mul_one]
        apply Real.log_le_log
        · exact_mod_cast hnpos
        · exact_mod_cast Nat.le_succ_of_le hnData.2
  have hactive : active ⊆ Icc 1 u := by
    intro n hn
    have hnData := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnData.1).1, hnData.2⟩
  unfold vaughanS4 weightedKernelSum lambdaHead truncateLE
  change ‖∑ n ∈ Icc 1 Y,
      ((if n <= u then ArithmeticFunction.vonMangoldt n else 0 : Real) : Complex) *
        chi (n : ZMod q)‖ <= _
  have hrewrite :
      (∑ n ∈ Icc 1 Y,
        ((if n <= u then ArithmeticFunction.vonMangoldt n else 0 : Real) : Complex) *
          chi (n : ZMod q)) =
        ∑ n ∈ active,
          (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q) := by
    unfold active
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnu : n <= u <;> simp [hnu]
  rw [hrewrite]
  change ‖∑ n ∈ active,
      (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)‖ <= _
  calc
    _ <= ∑ n ∈ active,
        ‖(ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)‖ :=
      norm_sum_le _ _
    _ <= ∑ n ∈ active, Real.log ((u + 1 : Nat) : Real) :=
      Finset.sum_le_sum hterm
    _ = (active.card : Real) * Real.log ((u + 1 : Nat) : Real) := by simp
    _ <= (u : Real) * Real.log ((u + 1 : Nat) : Real) := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg (u + 1))
      have hcard : active.card <= u := by
        calc
          active.card <= (Icc 1 u).card := Finset.card_le_card hactive
          _ = u := by simp
      exact_mod_cast hcard
private theorem maximalVaughanS4Norm_le (u X q : Nat)
    (chi : DirichletCharacter Complex q) :
    maximalVaughanS4Norm u X q chi <=
      (u : Real) * Real.log ((u + 1 : Nat) : Real) := by
  unfold maximalVaughanS4Norm
  apply Finset.sup'_le
  intro Y hY
  exact norm_vaughanS4_le u Y q chi
private theorem vaughanS4Mean_le (u X Q : Nat) :
    vaughanS4Mean u X Q <=
      (u : Real) * (Q : Real) ^ 2 * Real.log ((u + 1 : Nat) : Real) := by
  let B : Real := (u : Real) * Real.log ((u + 1 : Nat) : Real)
  have hB : 0 <= B := by dsimp [B]; positivity
  unfold vaughanS4Mean
  calc
    _ <= ∑ q ∈ Icc 1 Q, (q : Real) * B := by
      apply Finset.sum_le_sum
      intro q hq
      let _ : NeZero q :=
        ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩
      have hchars : ∑ chi ∈ primitiveCharacters q, maximalVaughanS4Norm u X q chi <=
          (q.totient : Real) * B := by
        calc
          _ <= ∑ chi ∈ primitiveCharacters q, B := by
            apply Finset.sum_le_sum
            intro chi hchi
            exact maximalVaughanS4Norm_le u X q chi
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
    _ <= ∑ q ∈ Icc 1 Q, (Q : Real) * B := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast (Finset.mem_Icc.mp hq).2
    _ = (Q : Real) ^ 2 * B := by simp; ring
    _ = _ := by dsimp [B]; ring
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

private theorem cutoffFactor_le_log_product (X M N : Nat)
    (hX : 2 <= X) (hM : 1 <= M) (hN : 1 <= N) :
    16 + 4 * Real.log ((X : Real) + 1) <=
      40 * Real.log ((X * M * N : Nat) : Real) := by
  have hZNat : X <= X * M * N := by
    simpa [mul_assoc] using
      Nat.mul_le_mul (Nat.mul_le_mul_left X hM) hN
  have hXReal : (2 : Real) <= (X : Real) := by exact_mod_cast hX
  have hZReal : (X : Real) <= ((X * M * N : Nat) : Real) := by
    exact_mod_cast hZNat
  have hZPos : 0 < ((X * M * N : Nat) : Real) := by linarith
  have hXp1Zsq : (X : Real) + 1 <= ((X * M * N : Nat) : Real) ^ 2 := by
    have hXsq : (X : Real) + 1 <= (X : Real) ^ 2 := by nlinarith
    have hsq : (X : Real) ^ 2 <= ((X * M * N : Nat) : Real) ^ 2 := by
      nlinarith
    exact hXsq.trans hsq
  have hlogXp1 : Real.log ((X : Real) + 1) <=
      2 * Real.log ((X * M * N : Nat) : Real) := by
    calc
      Real.log ((X : Real) + 1) <=
          Real.log (((X * M * N : Nat) : Real) ^ 2) :=
        Real.log_le_log (by linarith) hXp1Zsq
      _ = 2 * Real.log ((X * M * N : Nat) : Real) := by
        rw [Real.log_pow]
        norm_num
  have hhalfLogTwo : (1 / 2 : Real) <= Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlogTwoZ : Real.log 2 <= Real.log ((X * M * N : Nat) : Real) :=
    Real.log_le_log (by norm_num) (hXReal.trans hZReal)
  have hhalfLogZ : (1 / 2 : Real) <=
      Real.log ((X * M * N : Nat) : Real) := hhalfLogTwo.trans hlogTwoZ
  linarith
private theorem sqrt_thirtySix_mul_product (U V : Real) (hU : 0 <= U) :
    Real.sqrt (36 * U) * Real.sqrt (36 * V) =
      36 * Real.sqrt (U * V) := by
  calc
    Real.sqrt (36 * U) * Real.sqrt (36 * V) =
        Real.sqrt ((36 * U) * (36 * V)) := by
      rw [Real.sqrt_mul (by positivity : 0 <= 36 * U)]
    _ = Real.sqrt (36 ^ 2 * (U * V)) := by
      congr 1
      ring
    _ = Real.sqrt (36 ^ 2) * Real.sqrt (U * V) := by
      rw [Real.sqrt_mul (sq_nonneg (36 : Real))]
    _ = 36 * Real.sqrt (U * V) := by norm_num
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
private theorem typeII_sqrt_core_bound
    {x u m n q : Real}
    (hx : 0 <= x) (hu : 0 < u) (hm : 0 <= m) (hn : 0 <= n) (hq : 0 <= q)
    (hmn : m * n <= x) (hum : u <= 2 * m) (hun : u <= n) :
    Real.sqrt ((2 * m + q ^ 2) * (2 * m) * (n + q ^ 2) * n) <=
      2 * x + 3 * (x * q / Real.sqrt u) +
        2 * (Real.sqrt x * q ^ 2) := by
  let B : Real := x * q / Real.sqrt u
  let C : Real := Real.sqrt x * q ^ 2
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hB : 0 <= B := by dsimp [B]; positivity
  have hC : 0 <= C := by dsimp [C]; positivity
  have hBmul : B ^ 2 * u = x ^ 2 * q ^ 2 := by
    dsimp [B]
    rw [div_pow, Real.sq_sqrt hu.le]
    field_simp [hu.ne']
  have hCsq : C ^ 2 = x * q ^ 4 := by
    dsimp [C]
    rw [mul_pow, Real.sq_sqrt hx]
    ring
  have hmu : m * u <= x := by
    exact (mul_le_mul_of_nonneg_left hun hm).trans hmn
  have hunTwo : u * n <= 2 * x := by
    calc
      u * n <= (2 * m) * n := mul_le_mul_of_nonneg_right hum hn
      _ = 2 * (m * n) := by ring
      _ <= 2 * x := by linarith
  have hmnNonneg : 0 <= m * n := mul_nonneg hm hn
  have htermOne : (m * n) ^ 2 <= x ^ 2 := by nlinarith
  have hprodTwo : (m * n) * (m * u) <= x * x :=
    mul_le_mul hmn hmu (mul_nonneg hm hu.le) hx
  have hprodTwoQ := mul_le_mul_of_nonneg_right hprodTwo (sq_nonneg q)
  have htermTwo : m ^ 2 * n * q ^ 2 <= B ^ 2 := by
    have hscaled : (m ^ 2 * n * q ^ 2) * u <= (B ^ 2) * u := by
      nlinarith [hprodTwoQ, hBmul]
    exact (mul_le_mul_iff_of_pos_right hu).mp (by simpa [mul_assoc] using hscaled)
  have hprodThree : (m * n) * (u * n) <= x * (2 * x) :=
    mul_le_mul hmn hunTwo (mul_nonneg hu.le hn) hx
  have hprodThreeQ := mul_le_mul_of_nonneg_right hprodThree (sq_nonneg q)
  have htermThree : m * n ^ 2 * q ^ 2 <= 2 * B ^ 2 := by
    have hscaled : (m * n ^ 2 * q ^ 2) * u <= (2 * B ^ 2) * u := by
      nlinarith [hprodThreeQ, hBmul]
    exact (mul_le_mul_iff_of_pos_right hu).mp (by simpa [mul_assoc] using hscaled)
  have htermFour : m * n * q ^ 4 <= C ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hmn (by positivity : 0 <= q ^ 4), hCsq]
  have hradicand :
      (2 * m + q ^ 2) * (2 * m) * (n + q ^ 2) * n <=
        (2 * x + 3 * B + 2 * C) ^ 2 := by
    nlinarith [htermOne, htermTwo, htermThree, htermFour,
      sq_nonneg (2 * x + 3 * B + 2 * C)]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · simpa [B, C] using hradicand
private theorem typeIIBlockMajorant_eq_core (M N X Q : Nat) :
    typeIIBlockMajorant M N X Q =
      36 * (16 + 4 * Real.log ((X : Real) + 1)) *
        Real.log ((2 * M : Nat) : Real) *
          Real.sqrt (((((2 * M : Nat) : Real) + (Q : Real) ^ 2) *
            ((2 * M : Nat) : Real)) *
              (((N : Real) + (Q : Real) ^ 2) * (N : Real))) := by
  let L : Real := Real.log ((2 * M : Nat) : Real)
  let U : Real := ((((2 * M : Nat) : Real) + (Q : Real) ^ 2) *
    (((2 * M : Nat) : Real) * L ^ 2))
  let V : Real := (((N : Real) + (Q : Real) ^ 2) * (N : Real))
  have hU : 0 <= U := by dsimp [U]; positivity
  have hL : 0 <= L := by
    dsimp [L]
    exact Real.log_natCast_nonneg (2 * M)
  unfold typeIIBlockMajorant
  rw [show 36 * (((2 * M : Nat) : Real) + (Q : Real) ^ 2) *
      (((2 * M : Nat) : Real) * Real.log ((2 * M : Nat) : Real) ^ 2) =
        36 * U by dsimp [U, L]; ring]
  rw [show 36 * ((N : Real) + (Q : Real) ^ 2) * (N : Real) =
      36 * V by dsimp [V]; ring]
  rw [sqrt_thirtySix_mul_product U V hU]
  have hfactor : U * V = L ^ 2 *
      (((((2 * M : Nat) : Real) + (Q : Real) ^ 2) *
        ((2 * M : Nat) : Real)) *
          (((N : Real) + (Q : Real) ^ 2) * (N : Real))) := by
    dsimp [U, V]
    ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq_eq_abs, abs_of_nonneg hL]
  dsimp [L]
  ring
private theorem active_typeIIBlockMajorant_le
    (M X u Q : Nat) (hX : 2 <= X) (hu : 1 <= u)
    (hMX : M <= X) (hactive : u < 2 * M ∧ u < X / M) :
    typeIIBlockMajorant M (X / M) X Q <=
      2880 * Real.log (X : Real) ^ 2 * typeIISourceCore X u Q := by
  have hXnonneg : 0 <= (X : Real) := by positivity
  have hupos : 0 < (u : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hu)
  have hMnonneg : 0 <= (M : Real) := by positivity
  have hNnonneg : 0 <= ((X / M : Nat) : Real) := by positivity
  have hQnonneg : 0 <= (Q : Real) := by positivity
  have hMNnat : M * (X / M) <= X := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self X M
  have hMN : (M : Real) * ((X / M : Nat) : Real) <= (X : Real) := by
    exact_mod_cast hMNnat
  have huM : (u : Real) <= 2 * (M : Real) := by
    exact_mod_cast hactive.1.le
  have huN : (u : Real) <= ((X / M : Nat) : Real) := by
    exact_mod_cast hactive.2.le
  have hcore := typeII_sqrt_core_bound hXnonneg hupos hMnonneg hNnonneg hQnonneg
    hMN huM huN
  have hcore' :
      Real.sqrt (((((2 * M : Nat) : Real) + (Q : Real) ^ 2) *
        ((2 * M : Nat) : Real)) *
          ((((X / M : Nat) : Real) + (Q : Real) ^ 2) * ((X / M : Nat) : Real))) <=
        2 * (X : Real) + 3 * ((X : Real) * (Q : Real) / Real.sqrt (u : Real)) +
          2 * (Real.sqrt (X : Real) * (Q : Real) ^ 2) := by
    simpa [typeIISourceCore, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hcore
  have hcutoff : 16 + 4 * Real.log ((X : Real) + 1) <=
      40 * Real.log (X : Real) := by
    simpa using cutoffFactor_le_log_product X 1 1 hX (by norm_num) (by norm_num)
  have hMpos : 0 < M := by omega
  have hlogMX : Real.log (M : Real) <= Real.log (X : Real) := by
    apply Real.log_le_log
    · exact_mod_cast hMpos
    · exact_mod_cast hMX
  have hlogTwoX : Real.log 2 <= Real.log (X : Real) := by
    apply Real.log_le_log
    · norm_num
    · exact_mod_cast hX
  have hlogDouble : Real.log ((2 * M : Nat) : Real) <=
      2 * Real.log (X : Real) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num : Ne (2 : Real) 0)
      (by exact_mod_cast hMpos.ne' : Ne (M : Real) 0)]
    linarith
  have hlogX : 0 <= Real.log (X : Real) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num) hX))
  have hsource : 0 <= typeIISourceCore X u Q := by
    unfold typeIISourceCore
    positivity
  rw [typeIIBlockMajorant_eq_core]
  calc
    36 * (16 + 4 * Real.log ((X : Real) + 1)) *
          Real.log ((2 * M : Nat) : Real) *
            Real.sqrt (((((2 * M : Nat) : Real) + (Q : Real) ^ 2) *
              ((2 * M : Nat) : Real)) *
                ((((X / M : Nat) : Real) + (Q : Real) ^ 2) *
                  ((X / M : Nat) : Real))) <=
        36 * (40 * Real.log (X : Real)) *
          (2 * Real.log (X : Real)) * typeIISourceCore X u Q := by
      unfold typeIISourceCore
      gcongr
    _ = 2880 * Real.log (X : Real) ^ 2 * typeIISourceCore X u Q := by ring
private theorem dyadicExponentSet_card_le_log (X : Nat) (hX : 2 <= X) :
    ((dyadicExponentSet X).card : Real) <= 4 * Real.log (X : Real) := by
  have hXne : Ne X 0 := by omega
  have hpowNat : 2 ^ Nat.log 2 X <= X := Nat.pow_log_le_self 2 hXne
  have hpow : ((2 : Real) ^ Nat.log 2 X) <= (X : Real) := by
    exact_mod_cast hpowNat
  have hpowPos : 0 < ((2 : Real) ^ Nat.log 2 X) := by positivity
  have hlogPow : Real.log ((2 : Real) ^ Nat.log 2 X) <= Real.log (X : Real) :=
    Real.log_le_log hpowPos hpow
  rw [Real.log_pow] at hlogPow
  have hhalfLogTwo : (1 / 2 : Real) <= Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlogTwoX : Real.log 2 <= Real.log (X : Real) := by
    apply Real.log_le_log
    · norm_num
    · exact_mod_cast hX
  have hcard : (dyadicExponentSet X).card = Nat.log 2 X + 1 := by
    simp [dyadicExponentSet]
  rw [hcard]
  push_cast
  nlinarith
private theorem typeIIDyadicMean_le_sourceScale
    (u X Q : Nat) (hu : 1 <= u) (hX : 2 <= X) (hQ : 1 <= Q) :
    typeIIDyadicMean u u X Q <=
      11520 * Real.log (X : Real) ^ 3 * typeIISourceCore X u Q := by
  have hbase := typeIIDyadicMean_le_sum_activeMajorants u u X Q hu hX hQ
  have hlogX : 0 <= Real.log (X : Real) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num) hX))
  have hsource : 0 <= typeIISourceCore X u Q := by
    unfold typeIISourceCore
    positivity
  let C : Real := 2880 * Real.log (X : Real) ^ 2 * typeIISourceCore X u Q
  have hC : 0 <= C := by dsimp [C]; positivity
  calc
    typeIIDyadicMean u u X Q <=
        ∑ k ∈ activeDyadicExponentSet u u X,
          typeIIBlockMajorant (2 ^ k) (X / 2 ^ k) X Q := hbase
    _ <= ∑ k ∈ activeDyadicExponentSet u u X, C := by
      apply Finset.sum_le_sum
      intro k hk
      have hkData := Finset.mem_filter.mp hk
      have hkLog : k <= Nat.log 2 X := by
        have := Finset.mem_range.mp hkData.1
        simp only [dyadicExponentSet] at hkData
        omega
      have hpowX : 2 ^ k <= X := by
        calc
          2 ^ k <= 2 ^ Nat.log 2 X := Nat.pow_le_pow_right (by omega) hkLog
          _ <= X := Nat.pow_log_le_self 2 (by omega)
      exact active_typeIIBlockMajorant_le (2 ^ k) X u Q hX hu hpowX hkData.2
    _ = ((activeDyadicExponentSet u u X).card : Real) * C := by simp
    _ <= ((dyadicExponentSet X).card : Real) * C := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ <= (4 * Real.log (X : Real)) * C := by
      exact mul_le_mul_of_nonneg_right (dyadicExponentSet_card_le_log X hX) hC
    _ = 11520 * Real.log (X : Real) ^ 3 * typeIISourceCore X u Q := by
      dsimp [C]
      ring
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
private theorem norm_intervalCharacterSum_one_le (L q : Nat)
    (chi : DirichletCharacter Complex q) :
    ‖intervalCharacterSum oneIntegerCoefficient 0 L q chi‖ <= (L : Real) := by
  rw [intervalCharacterSum_one_eq_Icc]
  calc
    _ <= ∑ n ∈ Icc 1 L, ‖chi (n : ZMod q)‖ := norm_sum_le _ _
    _ <= ∑ n ∈ Icc 1 L, (1 : Real) := by
      apply Finset.sum_le_sum
      intro n hn
      exact DirichletCharacter.norm_le_one chi (n : ZMod q)
    _ = (L : Real) := by simp
private theorem norm_typeITwoSmallCharacterSum_trivial (u v Y q : Nat)
    (chi : DirichletCharacter Complex q) :
    ‖typeITwoSmallCharacterSum u v Y q chi‖ <=
      3 * (Y : Real) * Real.log ((Y + 1 : Nat) : Real) ^ 2 := by
  let active : Finset Nat := (Icc 1 Y).filter fun m => m <= u
  have hterm : ∀ m ∈ active,
      ‖∑ n ∈ Icc 1 (Y / m),
        (typeITwoKernelCoefficient u v m : Complex) *
          chi ((m * n : Nat) : ZMod q)‖ <=
        (Y : Real) * (m : Real)⁻¹ * Real.log ((Y + 1 : Nat) : Real) := by
    intro m hm
    have hmData := Finset.mem_filter.mp hm
    have hmpos : 0 < m := (Finset.mem_Icc.mp hmData.1).1
    have hcoeff : ‖(typeITwoKernelCoefficient u v m : Complex)‖ <=
        Real.log ((Y + 1 : Nat) : Real) := by
      calc
        ‖(typeITwoKernelCoefficient u v m : Complex)‖ =
            |typeITwoKernelCoefficient u v m| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        _ <= Real.log (m : Real) := typeITwoKernelCoefficient_abs_le_log u v m
        _ <= Real.log ((Y + 1 : Nat) : Real) := by
          apply Real.log_le_log
          · exact_mod_cast hmpos
          · exact_mod_cast Nat.le_succ_of_le (Finset.mem_Icc.mp hmData.1).2
    rw [typeITwoInnerSum_eq_prefix, norm_mul, norm_mul]
    have hprefix := norm_intervalCharacterSum_one_le (Y / m) q chi
    have hfloor : ((Y / m : Nat) : Real) <= (Y : Real) / (m : Real) :=
      Nat.cast_div_le
    calc
      _ <= Real.log ((Y + 1 : Nat) : Real) * 1 * ((Y / m : Nat) : Real) := by
        gcongr
        exact DirichletCharacter.norm_le_one chi (m : ZMod q)
      _ <= Real.log ((Y + 1 : Nat) : Real) * 1 *
          ((Y : Real) / (m : Real)) := by gcongr
      _ = (Y : Real) * (m : Real)⁻¹ * Real.log ((Y + 1 : Nat) : Real) := by
        rw [div_eq_mul_inv]
        ring
  have hactive : active ⊆ Icc 1 Y := fun m hm => (Finset.mem_filter.mp hm).1
  have hharmonic : ∑ m ∈ Icc 1 Y, (m : Real)⁻¹ = (harmonic Y : Real) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  unfold typeITwoSmallCharacterSum
  change ‖∑ m ∈ active, ∑ n ∈ Icc 1 (Y / m),
      (typeITwoKernelCoefficient u v m : Complex) *
        chi ((m * n : Nat) : ZMod q)‖ <= _
  calc
    _ <= ∑ m ∈ active, ‖∑ n ∈ Icc 1 (Y / m),
        (typeITwoKernelCoefficient u v m : Complex) *
          chi ((m * n : Nat) : ZMod q)‖ := norm_sum_le _ _
    _ <= ∑ m ∈ active,
        (Y : Real) * (m : Real)⁻¹ * Real.log ((Y + 1 : Nat) : Real) :=
      Finset.sum_le_sum hterm
    _ <= ∑ m ∈ Icc 1 Y,
        (Y : Real) * (m : Real)⁻¹ * Real.log ((Y + 1 : Nat) : Real) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hactive
      intro m hmAll hmActive
      positivity
    _ = (Y : Real) * (harmonic Y : Real) *
        Real.log ((Y + 1 : Nat) : Real) := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.sum_mul, hharmonic]
    _ <= (Y : Real) * (3 * Real.log ((Y + 1 : Nat) : Real)) *
        Real.log ((Y + 1 : Nat) : Real) := by
      gcongr
      exact harmonic_le_three_log_add_one Y
    _ = 3 * (Y : Real) * Real.log ((Y + 1 : Nat) : Real) ^ 2 := by ring
private theorem maximalTypeITwoSmallCharacterNorm_le {q : Nat} [NeZero q]
    (hq : 1 < q) {chi : DirichletCharacter Complex q}
    (hchi : DirichletCharacter.IsPrimitive chi) (u v X : Nat) :
    maximalTypeITwoSmallCharacterNorm u v X q chi <=
      (u : Real) *
        (2 * Real.log (u : Real) * Real.sqrt (q : Real) *
          Real.log (2 * (q : Real))) := by
  unfold maximalTypeITwoSmallCharacterNorm
  apply Finset.sup'_le
  intro Y hY
  exact norm_typeITwoSmallCharacterSum_le hq hchi u v Y
private theorem maximalTypeITwoSmallCharacterNorm_trivial (u v X q : Nat)
    (chi : DirichletCharacter Complex q) :
    maximalTypeITwoSmallCharacterNorm u v X q chi <=
      3 * (X : Real) * Real.log ((X + 1 : Nat) : Real) ^ 2 := by
  unfold maximalTypeITwoSmallCharacterNorm
  apply Finset.sup'_le
  intro Y hY
  have hYX : Y <= X := by
    have := Finset.mem_range.mp hY
    omega
  have hbase := norm_typeITwoSmallCharacterSum_trivial u v Y q chi
  apply hbase.trans
  have hlog : Real.log ((Y + 1 : Nat) : Real) <=
      Real.log ((X + 1 : Nat) : Real) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast Nat.add_le_add_right hYX 1
  have hlogY : 0 <= Real.log ((Y + 1 : Nat) : Real) :=
    Real.log_natCast_nonneg (Y + 1)
  have hlogX : 0 <= Real.log ((X + 1 : Nat) : Real) :=
    Real.log_natCast_nonneg (X + 1)
  gcongr
private theorem weighted_primitive_typeITwoSmall_le {q : Nat} [NeZero q]
    (hq : 1 < q) (u v X : Nat) :
    ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q, maximalTypeITwoSmallCharacterNorm u v X q chi <=
      (q : Real) * (u : Real) *
        (2 * Real.log (u : Real) * Real.sqrt (q : Real) *
          Real.log (2 * (q : Real))) := by
  classical
  let B : Real := (u : Real) *
    (2 * Real.log (u : Real) * Real.sqrt (q : Real) *
      Real.log (2 * (q : Real)))
  have hB : 0 <= B := by
    dsimp [B]
    have hlogu := Real.log_natCast_nonneg u
    have hlogq : 0 <= Real.log (2 * (q : Real)) := by
      apply Real.log_nonneg
      have : (1 : Real) <= (q : Real) := by exact_mod_cast hq.le
      linarith
    positivity
  have hchars :
      ∑ chi ∈ primitiveCharacters q, maximalTypeITwoSmallCharacterNorm u v X q chi <=
        (q.totient : Real) * B := by
    calc
      _ <= ∑ chi ∈ primitiveCharacters q, B := by
        apply Finset.sum_le_sum
        intro chi hchiMem
        have hchi : DirichletCharacter.IsPrimitive chi := by
          simpa [primitiveCharacters] using (Finset.mem_filter.mp hchiMem).2
        exact maximalTypeITwoSmallCharacterNorm_le hq hchi u v X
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
private theorem nontrivialTypeITwoSmallMean_le (u v X Q : Nat) :
    nontrivialTypeITwoSmallMean u v X Q <=
      2 * (u : Real) * Real.log (u : Real) * (Q : Real) ^ 2 *
        Real.sqrt (Q : Real) * Real.log (2 * (Q : Real)) := by
  let D : Real := (Q : Real) * (u : Real) *
    (2 * Real.log (u : Real) * Real.sqrt (Q : Real) * Real.log (2 * (Q : Real)))
  have hD : 0 <= D := by
    dsimp [D]
    have hlogu := Real.log_natCast_nonneg u
    by_cases hQ : Q = 0
    · simp [hQ]
    · have hlogQ : 0 <= Real.log (2 * (Q : Real)) := by
        apply Real.log_nonneg
        have : (1 : Real) <= (Q : Real) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ
        linarith
      positivity
  have hterm : ∀ q ∈ Icc 2 Q,
      ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q, maximalTypeITwoSmallCharacterNorm u v X q chi <= D := by
    intro q hqMem
    have hqBounds := Finset.mem_Icc.mp hqMem
    let _ : NeZero q := ⟨(by omega)⟩
    apply (weighted_primitive_typeITwoSmall_le (show 1 < q by omega) u v X).trans
    dsimp [D]
    have hlogq : 0 <= Real.log (2 * (q : Real)) := by
      apply Real.log_nonneg
      have : (1 : Real) <= (q : Real) := by exact_mod_cast (show 1 <= q by omega)
      linarith
    have hqcast : (q : Real) <= (Q : Real) := by exact_mod_cast hqBounds.2
    have hsqrt : Real.sqrt (q : Real) <= Real.sqrt (Q : Real) :=
      Real.sqrt_le_sqrt hqcast
    have hlog : Real.log (2 * (q : Real)) <= Real.log (2 * (Q : Real)) := by
      apply Real.log_le_log
      · exact mul_pos (by norm_num) (by exact_mod_cast (show 0 < q by omega))
      · nlinarith
    gcongr
  unfold nontrivialTypeITwoSmallMean
  calc
    _ <= ∑ q ∈ Icc 2 Q, D := Finset.sum_le_sum hterm
    _ = ((Icc 2 Q).card : Real) * D := by simp
    _ <= (Q : Real) * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      exact_mod_cast (show (Icc 2 Q).card <= Q by simp)
    _ = _ := by dsimp [D]; ring
private theorem typeITwoSmallMean_le (u v X Q : Nat) (hQ : 1 <= Q) :
    typeITwoSmallMean u v X Q <=
      3 * (X : Real) * Real.log ((X + 1 : Nat) : Real) ^ 2 +
        2 * (u : Real) * Real.log (u : Real) * (Q : Real) ^ 2 *
          Real.sqrt (Q : Real) * Real.log (2 * (Q : Real)) := by
  have hlevel :
      (((1 : Nat) : Real) / ((1 : Nat).totient : Real)) *
          ∑ chi ∈ primitiveCharacters 1,
            maximalTypeITwoSmallCharacterNorm u v X 1 chi <=
        3 * (X : Real) * Real.log ((X + 1 : Nat) : Real) ^ 2 := by
    let B : Real := 3 * (X : Real) * Real.log ((X + 1 : Nat) : Real) ^ 2
    have hB : 0 <= B := by dsimp [B]; positivity
    have hsum : ∑ chi ∈ primitiveCharacters 1,
        maximalTypeITwoSmallCharacterNorm u v X 1 chi <= B := by
      calc
        _ <= ∑ chi ∈ primitiveCharacters 1, B := by
          apply Finset.sum_le_sum
          intro chi hchi
          exact maximalTypeITwoSmallCharacterNorm_trivial u v X 1 chi
        _ = ((primitiveCharacters 1).card : Real) * B := by simp
        _ <= B := by
          have hcard : ((primitiveCharacters 1).card : Real) <= 1 := by
            exact_mod_cast primitiveCharacters_card_le_totient 1
          nlinarith
    norm_num
    simpa [B] using hsum
  have hsplit : typeITwoSmallMean u v X Q =
      (((1 : Nat) : Real) / ((1 : Nat).totient : Real)) *
          ∑ chi ∈ primitiveCharacters 1,
            maximalTypeITwoSmallCharacterNorm u v X 1 chi +
        nontrivialTypeITwoSmallMean u v X Q := by
    unfold typeITwoSmallMean nontrivialTypeITwoSmallMean
    rw [← Finset.insert_Icc_succ_left_eq_Icc hQ]
    rw [Finset.sum_insert (by simp)]
    simp
  rw [hsplit]
  exact add_le_add hlevel (nontrivialTypeITwoSmallMean_le u v X Q)
private theorem maximalTypeITwoCharacterNorm_le (u v X q : Nat)
    (chi : DirichletCharacter Complex q) :
    maximalTypeITwoCharacterNorm u v X q chi <=
      maximalTypeITwoSmallCharacterNorm u v X q chi +
        maximalTypeITwoLargeCharacterNorm u v X q chi := by
  unfold maximalTypeITwoCharacterNorm
  apply Finset.sup'_le
  intro Y hY
  rw [vaughanS2_eq_typeITwoCharacterSum,
    typeITwoCharacterSum_eq_small_add_large]
  calc
    _ <= ‖typeITwoSmallCharacterSum u v Y q chi‖ +
        ‖typeITwoLargeCharacterSum u v Y q chi‖ := norm_add_le _ _
    _ <= maximalTypeITwoSmallCharacterNorm u v X q chi +
        maximalTypeITwoLargeCharacterNorm u v X q chi := by
      apply add_le_add
      · unfold maximalTypeITwoSmallCharacterNorm
        exact Finset.le_sup'
          (fun Z => ‖typeITwoSmallCharacterSum u v Z q chi‖) hY
      · unfold maximalTypeITwoLargeCharacterNorm
        exact Finset.le_sup'
          (fun Z => ‖typeITwoLargeCharacterSum u v Z q chi‖) hY
private theorem typeITwoMean_le_hybrid
    (u X Q : Nat) (hu : 1 <= u) (hX : 2 <= X) (hQ : 1 <= Q) :
    typeITwoMean u u X Q <=
      3 * (X : Real) * Real.log ((X + 1 : Nat) : Real) ^ 2 +
        2 * (u : Real) * Real.log (u : Real) * (Q : Real) ^ 2 *
          Real.sqrt (Q : Real) * Real.log (2 * (Q : Real)) +
        11520 * Real.log (X : Real) ^ 3 * typeITwoSourceCore X u Q := by
  have hsplit : typeITwoMean u u X Q <=
      typeITwoSmallMean u u X Q + typeITwoLargeMean u u X Q := by
    unfold typeITwoMean typeITwoSmallMean typeITwoLargeMean
    calc
      _ <= ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q,
            (maximalTypeITwoSmallCharacterNorm u u X q chi +
              maximalTypeITwoLargeCharacterNorm u u X q chi) := by
        apply Finset.sum_le_sum
        intro q hq
        apply mul_le_mul_of_nonneg_left
        · apply Finset.sum_le_sum
          intro chi hchi
          exact maximalTypeITwoCharacterNorm_le u u X q chi
        · positivity
      _ = _ := by
        simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  exact hsplit.trans (add_le_add (typeITwoSmallMean_le u u X Q hQ)
    (typeITwoLargeMean_le_sourceScale u X Q hu hX hQ))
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
private theorem vaughanIdentity_allEndpoints (u v Y : Nat) (f : Nat -> Complex) :
    mangoldtSum Y f =
      vaughanS1 v Y f - vaughanS2 u v Y f +
        vaughanS3 u v Y f + vaughanS4 u Y f := by
  unfold mangoldtSum vaughanS1 vaughanS2 vaughanS3 vaughanS4 weightedKernelSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hcoeff := congrArg (fun kernel : ArithmeticFunction Real => kernel n)
    (vaughanKernelIdentity u v)
  change ((ArithmeticFunction.vonMangoldt n : Real) : Complex) * f n = _
  rw [hcoeff]
  change (((typeI1Kernel v n - typeI2Kernel u v n + typeIIKernel u v n +
    lambdaHead u n : Real) : Complex) * f n) = _
  push_cast
  ring
private theorem maximalMangoldtCharacterNorm_le_parts
    (u v X q : Nat) (chi : DirichletCharacter Complex q) :
    maximalMangoldtCharacterNorm X q chi <=
      maximalVaughanS1Norm v X q chi +
        maximalTypeITwoCharacterNorm u v X q chi +
          maximalTypeIICharacterNorm u v X q chi + maximalVaughanS4Norm u X q chi := by
  unfold maximalMangoldtCharacterNorm
  apply Finset.sup'_le
  intro Y hY
  rw [vaughanIdentity_allEndpoints]
  calc
    _ <= ‖vaughanS1 v Y (fun n => chi (n : ZMod q))‖ +
          ‖vaughanS2 u v Y (fun n => chi (n : ZMod q))‖ +
        ‖vaughanS3 u v Y (fun n => chi (n : ZMod q))‖ +
          ‖vaughanS4 u Y (fun n => chi (n : ZMod q))‖ := by
      calc
        _ <= ‖vaughanS1 v Y (fun n => chi (n : ZMod q)) -
            vaughanS2 u v Y (fun n => chi (n : ZMod q)) +
              vaughanS3 u v Y (fun n => chi (n : ZMod q))‖ +
            ‖vaughanS4 u Y (fun n => chi (n : ZMod q))‖ := norm_add_le _ _
        _ <= (‖vaughanS1 v Y (fun n => chi (n : ZMod q)) -
              vaughanS2 u v Y (fun n => chi (n : ZMod q))‖ +
            ‖vaughanS3 u v Y (fun n => chi (n : ZMod q))‖) +
            ‖vaughanS4 u Y (fun n => chi (n : ZMod q))‖ := by gcongr; exact norm_add_le _ _
        _ <= ((‖vaughanS1 v Y (fun n => chi (n : ZMod q))‖ +
              ‖vaughanS2 u v Y (fun n => chi (n : ZMod q))‖) +
            ‖vaughanS3 u v Y (fun n => chi (n : ZMod q))‖) +
            ‖vaughanS4 u Y (fun n => chi (n : ZMod q))‖ := by
          gcongr
          exact norm_sub_le _ _
        _ = _ := by ring
    _ <= _ := by
      gcongr
      · unfold maximalVaughanS1Norm
        exact Finset.le_sup' (fun Z => ‖vaughanS1 v Z (fun n => chi (n : ZMod q))‖) hY
      · unfold maximalTypeITwoCharacterNorm
        exact Finset.le_sup' (fun Z => ‖vaughanS2 u v Z (fun n => chi (n : ZMod q))‖) hY
      · unfold maximalTypeIICharacterNorm
        exact Finset.le_sup' (fun Z => ‖vaughanS3 u v Z (fun n => chi (n : ZMod q))‖) hY
      · unfold maximalVaughanS4Norm
        exact Finset.le_sup' (fun Z => ‖vaughanS4 u Z (fun n => chi (n : ZMod q))‖) hY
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
private theorem vaughanMean_le_parts (u X Q : Nat) :
    vaughanMean X Q <=
      typeIOneMaximalMean u X Q + typeITwoMean u u X Q +
        typeIIDyadicMean u u X Q + vaughanS4Mean u X Q := by
  unfold vaughanMean typeIOneMaximalMean typeITwoMean typeIIDyadicMean vaughanS4Mean
  calc
    _ <= ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          (maximalVaughanS1Norm u X q chi +
            maximalTypeITwoCharacterNorm u u X q chi +
              maximalTypeIICharacterNorm u u X q chi + maximalVaughanS4Norm u X q chi) := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum
        intro chi hchi
        exact maximalMangoldtCharacterNorm_le_parts u u X q chi
      · positivity
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, mul_add]
      rw [Finset.sum_add_distrib]
      rw [Finset.sum_add_distrib]
      rw [Finset.sum_add_distrib]
end BombieriVinogradov.VaughanMeanValue
end
end

set_option autoImplicit false
open Complex Finset Real
open scoped BigOperators
open BombieriVinogradov
open BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve

theorem _root_.P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_vaughanMean_le_preoptimized
    (u X Q : Nat) (hu : 1 <= u) (hX : 2 <= X) (hQ : 1 <= Q) :
    vaughanMean X Q <=
      (3 * (X : Real) * Real.log ((X + 1 : Nat) : Real) ^ 2 +
        4 * (u : Real) * (Q : Real) ^ 2 * Real.sqrt (Q : Real) *
          Real.log (2 * (Q : Real)) * Real.log ((X + 1 : Nat) : Real)) +
      (3 * (X : Real) * Real.log ((X + 1 : Nat) : Real) ^ 2 +
        2 * (u : Real) * Real.log (u : Real) * (Q : Real) ^ 2 *
          Real.sqrt (Q : Real) * Real.log (2 * (Q : Real)) +
        11520 * Real.log (X : Real) ^ 3 * typeITwoSourceCore X u Q) +
      (11520 * Real.log (X : Real) ^ 3 * typeIISourceCore X u Q) +
      ((u : Real) * (Q : Real) ^ 2 * Real.log ((u + 1 : Nat) : Real)) := by
  exact (vaughanMean_le_parts u X Q).trans
    (add_le_add
      (add_le_add
        (add_le_add (typeIOneMaximalMean_le u X Q hQ)
          (typeITwoMean_le_hybrid u X Q hu hX hQ))
        (typeIIDyadicMean_le_sourceScale u X Q hu hX hQ))
      (vaughanS4Mean_le u X Q))
