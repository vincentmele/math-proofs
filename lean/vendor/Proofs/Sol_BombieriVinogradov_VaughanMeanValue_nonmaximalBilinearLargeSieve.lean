/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `BombieriVinogradov.VaughanMeanValue.nonmaximalBilinearLargeSieve`, Prove2Me theorem eec6be74-8651-5d2f-bbae-fbda3bb05dc3
  https://prove2.me/theorems/eec6be74-8651-5d2f-bbae-fbda3bb05dc3
Submission 973848e8-2da6-4d50-bee0-f07766bddef9 by bm,
  submitted 2026-12-23 08:20 UTC, accepted 2026-12-23 08:21 UTC.
Statement by bm, published 2026-12-23 08:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 08:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_nonmaximalBilinearLargeSieve`;
  96 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Bilinear
import Definitions.Def_TPB_Submission_BombieriVinogradov_Definitions_CharacterSums
import Definitions.Def_TPB_Submission_BombieriVinogradov_Definitions_VaughanMeanValue
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Additive
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_AdditiveOrthogonality
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_CharacterOrthogonality
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_CharacterReduction
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Farey
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_FareyRow
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Fejer
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Packing
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_SmoothMajorant
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

attribute [local instance] BombieriVinogradov.LargeSieve.characterReductionUnitFintype


section
set_option autoImplicit false
namespace BombieriVinogradov.LargeSieve
/-- A nonzero rational with denominator at most `D` has absolute value at least `1 / D`. -/
private theorem ratAbsLowerBound {D : Nat} (hD : 0 < D) {z : Rat}
    (hzden : z.den <= D) (hz : Ne z 0) :
    (1 : Real) / (D : Real) <= |(z : Real)| := by
  have hnumNat : 1 <= z.num.natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz))
  have hnum : (1 : Real) <= |(z.num : Real)| := by
    calc
      (1 : Real) <= (z.num.natAbs : Real) := by exact_mod_cast hnumNat
      _ = |(z.num : Real)| := by simp
  have hDReal : 0 < (D : Real) := by exact_mod_cast hD
  have hdenReal : 0 < (z.den : Real) := by exact_mod_cast z.den_pos
  have hrecip : (1 : Real) / (D : Real) <= 1 / (z.den : Real) := by
    gcongr
  calc
    (1 : Real) / (D : Real) <= 1 / (z.den : Real) := hrecip
    _ <= |(z.num : Real)| / (z.den : Real) := by gcongr
    _ = |(z : Real)| := by
      rw [Rat.cast_def, abs_div, abs_of_pos hdenReal]
/-- Distinct rationals with denominators at most `Q` are at least `1 / Q^2` apart. -/
private theorem ratAbsSubLowerBound {Q : Nat} (hQ : 0 < Q) {x y : Rat}
    (hx : x.den <= Q) (hy : y.den <= Q) (hxy : Ne x y) :
    (1 : Real) / (Q : Real) ^ 2 <= |(x : Real) - (y : Real)| := by
  let z : Rat := x - y
  have hz : Ne z 0 := sub_ne_zero.mpr hxy
  have hden : z.den <= x.den * y.den :=
    Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
  have hdenQ : z.den <= Q ^ 2 := by
    calc
      z.den <= x.den * y.den := hden
      _ <= Q * Q := Nat.mul_le_mul hx hy
      _ = Q ^ 2 := by ring
  simpa [z, Nat.cast_pow] using
    ratAbsLowerBound (D := Q ^ 2) (Nat.pow_pos hQ) hdenQ hz
/-- Farey-type rationals in `[0, 1)` remain `1 / Q^2` apart around the circle. -/
private theorem ratCircleSeparation {Q : Nat} (hQ : 0 < Q) {x y : Rat}
    (hx0 : 0 <= x) (hx1 : x < 1) (hy0 : 0 <= y) (hy1 : y < 1)
    (hxden : x.den <= Q) (hyden : y.den <= Q) (hxy : Ne x y) :
    (1 : Real) / (Q : Real) ^ 2 <= ratCircleDistance x y := by
  have hlinear := ratAbsSubLowerBound hQ hxden hyden hxy
  have hsub_lt_one : |x - y| < (1 : Rat) := by
    rw [abs_lt]
    constructor <;> linarith
  let w : Rat := 1 - |x - y|
  have hwpos : 0 < w := sub_pos.mpr hsub_lt_one
  have hwden : w.den <= Q ^ 2 := by
    have hxyden : (x - y).den <= Q ^ 2 := by
      apply Nat.le_trans
      · exact Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      · simpa [pow_two] using Nat.mul_le_mul hxden hyden
    simpa [w] using hxyden
  have hcircular : (1 : Real) / (Q : Real) ^ 2 <= |(w : Real)| := by
    simpa only [Nat.cast_pow] using
      ratAbsLowerBound (D := Q ^ 2) (Nat.pow_pos hQ) hwden hwpos.ne'
  have hwcast : |(w : Real)| = 1 - |(x : Real) - (y : Real)| := by
    rw [abs_of_pos]
    · simp [w]
    · exact_mod_cast hwpos
  rw [ratCircleDistance, le_min_iff]
  exact And.intro hlinear (hwcast ▸ hcircular)
end BombieriVinogradov.LargeSieve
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
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
/-- Finset-indexed Schur bound, avoiding a global `Fintype` instance. -/
private theorem schurBoundFinset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (k : ι -> ι -> Real) (hk : ∀ i ∈ s, ∀ j ∈ s, 0 <= k i j)
    (hsymm : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    {B : Real} (hrow : ∀ i ∈ s, ∑ j ∈ s, k i j <= B) (b : ι -> Real) :
    ∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j <=
      B * ∑ i ∈ s, b i ^ 2 := by
  have hpoint (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      2 * (b i * b j * k i j) <= b i ^ 2 * k i j + b j ^ 2 * k i j := by
    have hab : 2 * (b i * b j) <= b i ^ 2 + b j ^ 2 := by
      nlinarith [sq_nonneg (b i - b j)]
    nlinarith [mul_le_mul_of_nonneg_right hab (hk i hi j hj)]
  have hcol (j : ι) (hj : j ∈ s) : ∑ i ∈ s, k i j <= B := by
    calc
      ∑ i ∈ s, k i j = ∑ i ∈ s, k j i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hsymm i hi j hj
      _ <= B := hrow j hj
  have hdouble :
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) <=
        2 * (B * ∑ i ∈ s, b i ^ 2) := by
    calc
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) =
          ∑ i ∈ s, ∑ j ∈ s, 2 * (b i * b j * k i j) := by
        simp_rw [Finset.mul_sum]
      _ <= ∑ i ∈ s, ∑ j ∈ s,
          (b i ^ 2 * k i j + b j ^ 2 * k i j) := by
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          hpoint i hi j hj
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ i ∈ s, ∑ j ∈ s, b j ^ 2 * k i j) := by
        simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ j ∈ s, b j ^ 2 * ∑ i ∈ s, k i j) := by
        congr 1
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ <= (∑ i ∈ s, b i ^ 2 * B) + (∑ j ∈ s, b j ^ 2 * B) := by
        apply add_le_add
        · exact Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg (b i))
        · exact Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hcol j hj) (sq_nonneg (b j))
      _ = 2 * (B * ∑ i ∈ s, b i ^ 2) := by
        simp_rw [← Finset.sum_mul]
        ring
  linarith
end BombieriVinogradov.LargeSieve
end

section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
/-- A nonnegative sum over primitive characters is bounded by the sum over all characters. -/
private theorem primitiveSum_le_all (q : Nat) (f : DirichletCharacter Complex q -> Real)
    (hf : ∀ chi, 0 <= f chi) :
    ∑ chi ∈ primitiveCharacters q, f chi <= ∑ chi, f chi := by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s := primitiveCharacters q) hf
/-- On units, complex conjugation of a character value is evaluation at the inverse. -/
private theorem star_character_apply_unit {q : Nat} (chi : DirichletCharacter Complex q)
    (x : (ZMod q)ˣ) :
    star (chi (x : ZMod q)) = chi ((x : ZMod q)⁻¹) := by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
/-- Orthogonality of all complex Dirichlet characters on the unit group. -/
private theorem characterOrthogonalityOnUnits {q : Nat} [NeZero q]
    (x y : (ZMod q)ˣ) :
    (∑ chi : DirichletCharacter Complex q,
        star (chi (x : ZMod q)) * chi (y : ZMod q)) =
      if x = y then (q.totient : Complex) else 0 := by
  simp_rw [star_character_apply_unit]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex)
      x.isUnit (y : ZMod q))
/-- Finite Parseval identity for the Dirichlet-character transform on `(ZMod q)^*`. -/
private theorem characterParseval {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    (∑ chi : DirichletCharacter Complex q,
        star (unitCharacterSum a chi) * unitCharacterSum a chi) =
      (q.totient : Complex) * ∑ x, star (a x) * a x := by
  classical
  unfold unitCharacterSum
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, y]
    rw [Finset.sum_comm]
  have rearrange (chi : DirichletCharacter Complex q) (x y : (ZMod q)ˣ) :
      star (chi (x : ZMod q)) * star (a x) *
          (a y * chi (y : ZMod q)) =
        (star (a x) * a y) *
          (star (chi (x : ZMod q)) * chi (y : ZMod q)) := by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [characterOrthogonalityOnUnits]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  exact mul_comm _ _
/-- Real norm-squared form of character Parseval, ready for analytic inequalities. -/
private theorem characterParseval_normSq {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    (∑ chi : DirichletCharacter Complex q, ‖unitCharacterSum a chi‖ ^ 2) =
      (q.totient : Real) * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self, RCLike.star_def] using
    (characterParseval a)
/--
Discarding imprimitive characters gives the fixed-modulus primitive-character
bound that feeds the large-sieve argument.
-/
private theorem primitiveCharacterParseval_le {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum a chi‖ ^ 2 <=
      (q.totient : Real) * ∑ x, ‖a x‖ ^ 2 := by
  calc
    _ <= ∑ chi : DirichletCharacter Complex q,
        ‖unitCharacterSum a chi‖ ^ 2 :=
      primitiveSum_le_all q _ (fun chi => sq_nonneg ‖unitCharacterSum a chi‖)
    _ = _ := characterParseval_normSq a
end BombieriVinogradov.LargeSieve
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
/-- The reduced denominator of `unitFraction a` is exactly the modulus. -/
private theorem unitFraction_den {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    (unitFraction a).den = q := by
  have hqInt : (0 : Int) < q := by exact_mod_cast NeZero.pos q
  have hcInt : Nat.Coprime (a.val.val : Int).natAbs (q : Int).natAbs := by
    change Nat.Coprime a.val.val q
    exact unitFraction_coprime a
  have hden : ((unitFraction a).den : Int) = (q : Int) := by
    simpa [unitFraction] using Rat.den_div_eq_of_coprime hqInt hcInt
  exact Int.ofNat_inj.mp hden
/-- The reduced numerator of `unitFraction a` is the standard unit representative. -/
private theorem unitFraction_num {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    (unitFraction a).num = (a.val.val : Int) := by
  have hqInt : (0 : Int) < q := by exact_mod_cast NeZero.pos q
  have hcInt : Nat.Coprime (a.val.val : Int).natAbs (q : Int).natAbs := by
    change Nat.Coprime a.val.val q
    exact unitFraction_coprime a
  simpa [unitFraction] using Rat.num_div_eq_of_coprime hqInt hcInt
private theorem fareyValue_den {Q : Nat} (i : FareyIndex Q) :
    (fareyValue i).den = i.1.1 := by
  let _ : NeZero i.1.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp i.1.2).1⟩
  exact unitFraction_den i.2
private theorem fareyValue_nonneg {Q : Nat} (i : FareyIndex Q) :
    0 <= fareyValue i := by
  unfold fareyValue unitFraction
  positivity
private theorem fareyValue_lt_one {Q : Nat} (i : FareyIndex Q) :
    fareyValue i < 1 := by
  let _ : NeZero i.1.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp i.1.2).1⟩
  unfold fareyValue unitFraction
  rw [div_lt_one]
  · exact_mod_cast ZMod.val_lt i.2.val
  · exact_mod_cast NeZero.pos i.1.1
/-- Reduced Farey indices have unique rational values. -/
private theorem fareyValue_injective (Q : Nat) :
    Function.Injective (fareyValue (Q := Q)) := by
  intro x y hxy
  have hxpos : 0 < x.1.1 := (Finset.mem_Icc.mp x.1.2).1
  have hypos : 0 < y.1.1 := (Finset.mem_Icc.mp y.1.2).1
  let _ : NeZero x.1.1 := ⟨hxpos.ne'⟩
  let _ : NeZero y.1.1 := ⟨hypos.ne'⟩
  have hq : x.1.1 = y.1.1 := by
    calc
      x.1.1 = (fareyValue x).den := (fareyValue_den x).symm
      _ = (fareyValue y).den := congrArg Rat.den hxy
      _ = y.1.1 := fareyValue_den y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at hq
          have hqr : q = r := Subtype.ext hq
          subst r
          have hnum : (a.val.val : Int) = (b.val.val : Int) := by
            calc
              (a.val.val : Int) = (unitFraction a).num := (unitFraction_num a).symm
              _ = (unitFraction b).num := congrArg Rat.num hxy
              _ = (b.val.val : Int) := unitFraction_num b
          have habNat : a.val.val = b.val.val := Int.ofNat_inj.mp hnum
          have habZMod : a.val = b.val := ZMod.val_injective q.1 habNat
          have hab : a = b := Units.ext habZMod
          subst b
          rfl
/-- Distinct reduced Farey points are separated by at least `1 / Q^2` on the circle. -/
private theorem fareyValue_circle_separation {Q : Nat} (hQ : 0 < Q)
    {x y : FareyIndex Q} (hxy : Ne x y) :
    (1 : Real) / (Q : Real) ^ 2 <= ratCircleDistance (fareyValue x) (fareyValue y) := by
  apply ratCircleSeparation hQ
  · exact fareyValue_nonneg x
  · exact fareyValue_lt_one x
  · exact fareyValue_nonneg y
  · exact fareyValue_lt_one y
  · rw [fareyValue_den]
    exact (Finset.mem_Icc.mp x.1.2).2
  · rw [fareyValue_den]
    exact (Finset.mem_Icc.mp y.1.2).2
  · intro hvalue
    exact hxy (fareyValue_injective Q hvalue)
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
private theorem phaseDistance_pos {x : Real} (hx0 : Ne x 0) (hx1 : |x| < 1) :
    0 < phaseDistance x := by
  rw [phaseDistance, lt_min_iff]
  exact And.intro (abs_pos.mpr hx0) (sub_pos.mpr hx1)
@[simp]
private theorem fejerKernel_neg (N : Nat) (x : Real) :
    fejerKernel N (-x) = fejerKernel N x := by
  unfold fejerKernel
  rw [norm_phaseSum_neg]
private theorem fejerKernel_nonneg (N : Nat) (x : Real) :
    0 <= fejerKernel N x := by
  unfold fejerKernel
  positivity
@[simp]
private theorem fejerKernel_zero (x : Real) : fejerKernel 0 x = 0 := by
  simp [fejerKernel]
private theorem norm_phaseSum_le (N : Nat) (x : Real) :
    ‖phaseSum N x‖ <= N := by
  calc
    ‖phaseSum N x‖ <= ∑ j ∈ range N, ‖additivePhase ((j : Real) * x)‖ :=
      norm_sum_le _ _
    _ = N := by simp
/-- The diagonal-size bound for the Fejer kernel. -/
private theorem fejerKernel_le (N : Nat) (x : Real) :
    fejerKernel N x <= 2 * N := by
  by_cases hN : N = 0
  · simp [hN]
  have hNpos : (0 : Real) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hsq : ‖phaseSum N x‖ ^ 2 <= (N : Real) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_phaseSum_le N x) 2
  calc
    fejerKernel N x <= (2 / (N : Real)) * (N : Real) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 * N := by field_simp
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
/-- The off-diagonal Fejer kernel has inverse-square circular decay. -/
private theorem fejerKernel_le_inv_phaseDistance {N : Nat} (hN : 0 < N)
    {x : Real} (hx0 : Ne x 0) (hx1 : |x| < 1) :
    fejerKernel N x <= 1 / (2 * (N : Real) * phaseDistance x ^ 2) := by
  have hdist := phaseDistance_pos hx0 hx1
  have hnorm := norm_phaseSum_le_phaseDistance (N := N) hx0 hx1
  have hsq : ‖phaseSum N x‖ ^ 2 <= (1 / (2 * phaseDistance x)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  unfold fejerKernel
  calc
    2 / (N : Real) * ‖phaseSum N x‖ ^ 2 <=
        2 / (N : Real) * (1 / (2 * phaseDistance x)) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (2 * (N : Real) * phaseDistance x ^ 2) := by
      field_simp [Nat.ne_of_gt hN, ne_of_gt hdist]
private theorem phaseDistance_rat_sub (x y : Rat) :
    phaseDistance ((x : Real) - (y : Real)) = ratCircleDistance x y := rfl
/-- The off-diagonal kernel estimate in the rational coordinates used by Farey points. -/
private theorem fejerKernel_rat_sub_le {N : Nat} (hN : 0 < N)
    {x y : Rat} (hx0 : 0 <= x) (hx1 : x < 1)
    (hy0 : 0 <= y) (hy1 : y < 1) (hxy : Ne x y) :
    fejerKernel N ((x : Real) - (y : Real)) <=
      1 / (2 * (N : Real) * ratCircleDistance x y ^ 2) := by
  have hx0' : (0 : Real) <= x := by exact_mod_cast hx0
  have hx1' : (x : Real) < 1 := by exact_mod_cast hx1
  have hy0' : (0 : Real) <= y := by exact_mod_cast hy0
  have hy1' : (y : Real) < 1 := by exact_mod_cast hy1
  have hcast : Ne (x : Real) (y : Real) := by exact_mod_cast hxy
  have hsub : Ne ((x : Real) - (y : Real)) 0 := sub_ne_zero.mpr hcast
  have habs : |(x : Real) - (y : Real)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  simpa [phaseDistance_rat_sub] using
    fejerKernel_le_inv_phaseDistance hN hsub habs
end BombieriVinogradov.LargeSieve
end
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
private theorem complexEnergyFinset_eq_gram {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ -> ι -> Complex) (b : ι -> Complex) :
    (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : Real) : Real) : Complex) =
      ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
        ∑ r ∈ sr, conj (A r i) * A r j := by
  have hterm (z : Complex) : ((‖z‖ ^ 2 : Real) : Complex) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [Complex.ofReal_sum]
  simp_rw [hterm]
  simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro r hr
  ring
/-- Finset-indexed complex Gram/Schur bound. -/
private theorem complexGramSchurBoundFinset {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ -> ι -> Complex) (b : ι -> Complex)
    (k : ι -> ι -> Real)
    (hk : ∀ i ∈ si, ∀ j ∈ si, 0 <= k i j)
    (hsymm : ∀ i ∈ si, ∀ j ∈ si, k i j = k j i)
    {B : Real} (hrow : ∀ i ∈ si, ∑ j ∈ si, k i j <= B)
    (hgram : ∀ i ∈ si, ∀ j ∈ si,
      ‖∑ r ∈ sr, conj (A r i) * A r j‖ <= k i j) :
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 <=
      B * ∑ i ∈ si, ‖b i‖ ^ 2 := by
  let G : Complex := ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
    ∑ r ∈ sr, conj (A r i) * A r j
  have henergy := complexEnergyFinset_eq_gram sr si A b
  change ((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : Real) : Complex) = G at henergy
  have hre : ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := by
    calc
      ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 =
          (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : Real) : Complex)).re :=
        (Complex.ofReal_re _).symm
      _ = G.re := congrArg Complex.re henergy
  calc
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := hre
    _ <= ‖G‖ := Complex.re_le_norm G
    _ <= ∑ i ∈ si, ‖∑ j ∈ si, conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact norm_sum_le _ _
    _ <= ∑ i ∈ si, ∑ j ∈ si, ‖conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact Finset.sum_le_sum fun i hi => norm_sum_le _ _
    _ = ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ *
          ‖∑ r ∈ sr, conj (A r i) * A r j‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp only [norm_mul, norm_conj]
    _ <= ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ * k i j := by
      exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hgram i hi j hj)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ <= B * ∑ i ∈ si, ‖b i‖ ^ 2 :=
      schurBoundFinset si k hk hsymm hrow (fun i => ‖b i‖)
/-- An injective reindexing of a nonnegative finite sum is bounded by the full target sum. -/
private theorem sum_comp_le_sum_of_injective {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (e : α -> β) (he : Function.Injective e)
    (g : β -> Real) (hg : ∀ b, 0 <= g b) :
    ∑ a, g (e a) <= ∑ b, g b := by
  have hsubset : Finset.univ.image e ⊆ (Finset.univ : Finset β) := by
    exact fun b hb => Finset.mem_univ b
  calc
    ∑ a, g (e a) = ∑ b ∈ Finset.univ.image e, g b :=
      (Finset.sum_image he.injOn).symm
    _ <= ∑ b, g b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro b hb hnot
        exact hg b)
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
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
/-- Two nonnegative points in the same positive-width bin are less than one width apart. -/
private theorem abs_sub_lt_of_packingBin_eq {delta x y : Real} (hdelta : 0 < delta)
    (hx : 0 <= x) (hy : 0 <= y)
    (hbin : packingBin delta x = packingBin delta y) :
    |x - y| < delta := by
  have hxq0 : 0 <= x / delta := div_nonneg hx hdelta.le
  have hyq0 : 0 <= y / delta := div_nonneg hy hdelta.le
  have hxlo : ((packingBin delta x : Nat) : Real) <= x / delta :=
    Nat.floor_le hxq0
  have hxhi : x / delta < (packingBin delta x : Nat) + 1 :=
    Nat.lt_floor_add_one _
  have hylo : ((packingBin delta y : Nat) : Real) <= y / delta :=
    Nat.floor_le hyq0
  have hyhi : y / delta < (packingBin delta y : Nat) + 1 :=
    Nat.lt_floor_add_one _
  have hxyq : x / delta - y / delta < 1 := by
    rw [hbin] at hxhi
    linarith
  have hyxq : y / delta - x / delta < 1 := by
    rw [hbin] at hxlo
    linarith
  have hxy : x - y < delta := by
    rw [← sub_div] at hxyq
    exact (div_lt_one hdelta).mp hxyq
  have hyx : y - x < delta := by
    rw [← sub_div] at hyxq
    exact (div_lt_one hdelta).mp hyxq
  rw [abs_lt]
  exact And.intro (by linarith) hxy
private theorem fejerRankMajorant_nonneg {N : Nat} (hN : 0 < N)
    {delta : Real} (hdelta : 0 < delta) (k : Nat) :
    0 <= fejerRankMajorant N delta k := by
  rw [fejerRankMajorant]
  split_ifs
  · exact le_rfl
  · rw [le_min_iff]
    exact And.intro (by positivity) (by positivity)
private theorem fejerRankMajorant_le_diagonal (N : Nat) (delta : Real) (k : Nat) :
    fejerRankMajorant N delta k <= 2 * (N : Real) := by
  rw [fejerRankMajorant]
  split_ifs
  · positivity
  · exact min_le_left _ _
private theorem fejerRankMajorant_le_inv {N k : Nat} (hN : 0 < N) (hk : Ne k 0)
    {delta : Real} (hdelta : 0 < delta) :
    fejerRankMajorant N delta k <=
      (1 / (2 * (N : Real) * delta ^ 2)) * (((k : Real) ^ 2)⁻¹) := by
  rw [fejerRankMajorant, if_neg hk]
  calc
    min (2 * (N : Real))
        (1 / (2 * (N : Real) * ((k : Real) * delta) ^ 2)) <=
      1 / (2 * (N : Real) * ((k : Real) * delta) ^ 2) := min_le_right _ _
    _ = (1 / (2 * (N : Real) * delta ^ 2)) * (((k : Real) ^ 2)⁻¹) := by
      field_simp [Nat.ne_of_gt hN, hk, ne_of_gt hdelta]
/-- The separated inverse-square bin majorants have a uniform finite sum. -/
private theorem sum_fejerRankMajorant_le {N : Nat} (hN : 0 < N)
    {delta : Real} (hdelta : 0 < delta) (K : Nat) :
    ∑ k ∈ range K, fejerRankMajorant N delta k <=
      4 * (N : Real) + 5 / (2 * delta) := by
  let a : Real := 1 / ((N : Real) * delta)
  let A : Nat := Nat.ceil a
  have ha0 : 0 < a := by simp [a]; positivity
  have hAone : 1 <= A := Nat.one_le_ceil_iff.mpr ha0
  have hAne : Ne A 0 := Nat.ne_of_gt (Nat.zero_lt_one.trans_le hAone)
  have hApos : (0 : Real) < A := by exact_mod_cast hAone
  have hAle : a <= (A : Real) := Nat.le_ceil a
  have hAlt : (A : Real) < a + 1 := Nat.ceil_lt_add_one ha0.le
  let head : Finset Nat := (range K).filter fun k => k <= A
  let tail : Finset Nat := (range K).filter fun k => ¬k <= A
  have hhead_subset : head ⊆ range (A + 1) := by
    intro k hk
    simp only [head, mem_filter] at hk
    exact mem_range.mpr (Nat.lt_succ_iff.mpr hk.2)
  have hhead_card : (head.card : Real) <= A + 1 := by
    have hcardNat : head.card <= A + 1 := by
      simpa using Finset.card_le_card hhead_subset
    exact_mod_cast hcardNat
  have hhead : ∑ k ∈ head, fejerRankMajorant N delta k <=
      2 * (N : Real) * (A + 1) := by
    calc
      ∑ k ∈ head, fejerRankMajorant N delta k <=
          ∑ k ∈ head, 2 * (N : Real) :=
        Finset.sum_le_sum fun k hk => fejerRankMajorant_le_diagonal N delta k
      _ = head.card * (2 * (N : Real)) := by simp
      _ <= 2 * (N : Real) * (A + 1) := by
        nlinarith
  have hhead_final : ∑ k ∈ head, fejerRankMajorant N delta k <=
      4 * (N : Real) + 2 / delta := by
    apply hhead.trans
    have hAone' : (A : Real) + 1 <= a + 2 := by linarith
    calc
      2 * (N : Real) * ((A : Real) + 1) <=
          2 * (N : Real) * (a + 2) := by gcongr
      _ = 4 * (N : Real) + 2 / delta := by
        dsimp [a]
        field_simp [Nat.ne_of_gt hN, ne_of_gt hdelta]
        ring
  have htail_subset : tail ⊆ Ioc A (max A K) := by
    intro k hk
    simp only [tail, mem_filter, mem_range] at hk
    exact mem_Ioc.mpr ⟨Nat.lt_of_not_ge hk.2, (Nat.le_of_lt hk.1).trans (le_max_right _ _)⟩
  have htail_inv : ∑ k ∈ tail, (((k : Real) ^ 2)⁻¹) <= ((A : Real)⁻¹) := by
    calc
      ∑ k ∈ tail, (((k : Real) ^ 2)⁻¹) <=
          ∑ k ∈ Ioc A (max A K), (((k : Real) ^ 2)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg htail_subset (by
          intro k hk hnot
          positivity)
      _ <= (A : Real)⁻¹ - (((max A K : Nat) : Real)⁻¹) :=
        sum_Ioc_inv_sq_le_sub hAne (le_max_left _ _)
      _ <= (A : Real)⁻¹ := by
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have htail : ∑ k ∈ tail, fejerRankMajorant N delta k <=
      (1 / (2 * (N : Real) * delta ^ 2)) * ((A : Real)⁻¹) := by
    calc
      ∑ k ∈ tail, fejerRankMajorant N delta k <=
          ∑ k ∈ tail,
            (1 / (2 * (N : Real) * delta ^ 2)) * (((k : Real) ^ 2)⁻¹) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkA : A < k := by
          simp only [tail, mem_filter] at hk
          exact Nat.lt_of_not_ge hk.2
        have hk0 : Ne k 0 := by omega
        exact fejerRankMajorant_le_inv hN hk0 hdelta
      _ = (1 / (2 * (N : Real) * delta ^ 2)) *
          ∑ k ∈ tail, (((k : Real) ^ 2)⁻¹) := by rw [Finset.mul_sum]
      _ <= (1 / (2 * (N : Real) * delta ^ 2)) * ((A : Real)⁻¹) := by
        gcongr
  have hAinv : ((A : Real)⁻¹) <= (N : Real) * delta := by
    apply (inv_le_iff_one_le_mul₀ hApos).2
    have hmul := mul_le_mul_of_nonneg_left hAle
      (mul_nonneg (Nat.cast_nonneg N) hdelta.le)
    have hcancel : (N : Real) * delta * a = 1 := by
      dsimp [a]
      field_simp [Nat.ne_of_gt hN, ne_of_gt hdelta]
    nlinarith
  have htail_final : ∑ k ∈ tail, fejerRankMajorant N delta k <=
      1 / (2 * delta) := by
    apply htail.trans
    calc
      (1 / (2 * (N : Real) * delta ^ 2)) * ((A : Real)⁻¹) <=
          (1 / (2 * (N : Real) * delta ^ 2)) * ((N : Real) * delta) := by
        gcongr
      _ = 1 / (2 * delta) := by
        field_simp [Nat.ne_of_gt hN, ne_of_gt hdelta]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (range K) (fun k => k <= A) (fejerRankMajorant N delta)
  change (∑ k ∈ head, fejerRankMajorant N delta k) +
      (∑ k ∈ tail, fejerRankMajorant N delta k) =
        ∑ k ∈ range K, fejerRankMajorant N delta k at hsplit
  calc
    ∑ k ∈ range K, fejerRankMajorant N delta k =
        (∑ k ∈ head, fejerRankMajorant N delta k) +
          (∑ k ∈ tail, fejerRankMajorant N delta k) := hsplit.symm
    _ <= (4 * (N : Real) + 2 / delta) + 1 / (2 * delta) :=
      add_le_add hhead_final htail_final
    _ = 4 * (N : Real) + 5 / (2 * delta) := by ring
/-- Reindex a nonnegative majorant through an injective finite natural-valued rank. -/
private theorem sum_le_sum_range_of_injective {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (e : ι -> Nat) (K : Nat)
    (he : ∀ i ∈ s, e i < K) (hinj : Set.InjOn e (s : Set ι))
    (g : Nat -> Real) (hg : ∀ k, 0 <= g k)
    (w : ι -> Real) (hw : ∀ i ∈ s, w i <= g (e i)) :
    ∑ i ∈ s, w i <= ∑ k ∈ range K, g k := by
  have hsubset : s.image e ⊆ range K := by
    intro k hk
    rw [mem_image] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    exact mem_range.mpr (he i hi)
  calc
    ∑ i ∈ s, w i <= ∑ i ∈ s, g (e i) :=
      Finset.sum_le_sum fun i hi => hw i hi
    _ = ∑ k ∈ s.image e, g k := (Finset.sum_image hinj).symm
    _ <= ∑ k ∈ range K, g k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro k hk hnot
        exact hg k)
/-- One side of a separated Fejer row is bounded uniformly by packing bins. -/
private theorem packedFejerSum {ι : Type*} [DecidableEq ι]
    {N : Nat} (hN : 0 < N) {delta : Real} (hdelta : 0 < delta)
    (s : Finset ι) (d : ι -> Real)
    (hd0 : ∀ i ∈ s, delta <= d i) (hd1 : ∀ i ∈ s, d i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, Ne i j -> delta <= |d i - d j|)
    (w : ι -> Real)
    (hw : ∀ i ∈ s, w i <=
      min (2 * (N : Real)) (1 / (2 * (N : Real) * d i ^ 2))) :
    ∑ i ∈ s, w i <= 4 * (N : Real) + 5 / (2 * delta) := by
  let e : ι -> Nat := fun i => packingBin delta (d i)
  let K : Nat := Nat.ceil (1 / delta)
  have hdnonneg : ∀ i ∈ s, 0 <= d i := by
    intro i hi
    exact hdelta.le.trans (hd0 i hi)
  have heinj : Set.InjOn e (s : Set ι) := by
    intro i hi j hj heq
    by_contra hij
    have hlt := abs_sub_lt_of_packingBin_eq hdelta
      (hdnonneg i hi) (hdnonneg j hj) heq
    exact (not_lt_of_ge (hsep i hi j hj hij)) hlt
  have heK : ∀ i ∈ s, e i < K := by
    intro i hi
    apply Nat.floor_lt_ceil_of_lt_of_pos
    · exact (div_lt_div_iff_of_pos_right hdelta).2 (hd1 i hi)
    · positivity
  have hweight : ∀ i ∈ s, w i <= fejerRankMajorant N delta (e i) := by
    intro i hi
    have hquot : ((1 : Nat) : Real) <= d i / delta :=
      (le_div_iff₀ hdelta).2 (by simpa using hd0 i hi)
    have heone : 1 <= e i := Nat.le_floor hquot
    have he0 : Ne (e i) 0 := Nat.ne_of_gt (Nat.zero_lt_one.trans_le heone)
    have hfloor : ((e i : Nat) : Real) <= d i / delta :=
      Nat.floor_le (div_nonneg (hdnonneg i hi) hdelta.le)
    have helower : (e i : Real) * delta <= d i := by
      have hmul := mul_le_mul_of_nonneg_right hfloor hdelta.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hdelta)] at hmul
    apply (hw i hi).trans
    rw [fejerRankMajorant, if_neg he0]
    apply min_le_min le_rfl
    apply one_div_le_one_div_of_le
    · positivity
    · have hesq : ((e i : Real) * delta) ^ 2 <= d i ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) helower 2
      nlinarith [show (0 : Real) < N by exact_mod_cast hN]
  calc
    ∑ i ∈ s, w i <= ∑ k ∈ range K, fejerRankMajorant N delta k :=
      sum_le_sum_range_of_injective s e K heK heinj
        (fejerRankMajorant N delta)
        (fejerRankMajorant_nonneg hN hdelta) w hweight
    _ <= 4 * (N : Real) + 5 / (2 * delta) :=
      sum_fejerRankMajorant_le hN hdelta K
end BombieriVinogradov.LargeSieve
end
end

section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
/-- A linearly parameterized portion of one Farey row satisfies the packing bound. -/
private theorem fareyFejerSubsum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) (s : Finset (FareyIndex Q)) (d : FareyIndex Q -> Real)
    (hdist : ∀ y ∈ s, ratCircleDistance (fareyValue x) (fareyValue y) = d y)
    (hdlt : ∀ y ∈ s, d y < 1)
    (hdiff : ∀ y ∈ s, ∀ z ∈ s,
      |d y - d z| = |(fareyValue y : Real) - (fareyValue z : Real)|)
    (hne : ∀ y ∈ s, Ne x y) :
    ∑ y ∈ s,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  let delta : Real := (1 : Real) / (Q : Real) ^ 2
  have hdelta : 0 < delta := by
    dsimp [delta]
    positivity
  apply packedFejerSum hN hdelta s d
  · intro y hy
    rw [← hdist y hy]
    exact fareyValue_circle_separation hQ (hne y hy)
  · exact hdlt
  · intro y hy z hz hyz
    calc
      delta <= ratCircleDistance (fareyValue y) (fareyValue z) :=
        fareyValue_circle_separation hQ hyz
      _ <= |(fareyValue y : Real) - (fareyValue z : Real)| := by
        exact min_le_left _ _
      _ = |d y - d z| := (hdiff y hy z hz).symm
  · intro y hy
    rw [le_min_iff]
    constructor
    · exact fejerKernel_le N _
    · have hvalue : Ne (fareyValue x) (fareyValue y) := by
        intro hxy
        exact hne y hy (fareyValue_injective Q hxy)
      have hinv := fejerKernel_rat_sub_le hN
          (fareyValue_nonneg x) (fareyValue_lt_one x)
          (fareyValue_nonneg y) (fareyValue_lt_one y) hvalue
      rwa [hdist y hy] at hinv
@[simp]
private theorem mem_fareyIndices {Q : Nat} (x : FareyIndex Q) : x ∈ fareyIndices Q := by
  rcases x with ⟨q, a⟩
  simp [fareyIndices]
private theorem fareyRightNear_disjoint_rightFar {Q : Nat} (x : FareyIndex Q) :
    Disjoint (fareyRightNear x) (fareyRightFar x) := by
  rw [Finset.disjoint_left]
  intro y hyNear hyFar
  simp only [fareyRightNear, fareyRightFar, mem_filter] at hyNear hyFar
  linarith [hyNear.2.2, hyFar.2.2]
private theorem fareyLeftNear_disjoint_leftFar {Q : Nat} (x : FareyIndex Q) :
    Disjoint (fareyLeftNear x) (fareyLeftFar x) := by
  rw [Finset.disjoint_left]
  intro y hyNear hyFar
  simp only [fareyLeftNear, fareyLeftFar, mem_filter] at hyNear hyFar
  linarith [hyNear.2.2, hyFar.2.2]
private theorem fareyRight_disjoint_left {Q : Nat} (x : FareyIndex Q) :
    Disjoint (fareyRightNear x ∪ fareyRightFar x)
      (fareyLeftNear x ∪ fareyLeftFar x) := by
  rw [Finset.disjoint_left]
  intro y hyRight hyLeft
  simp only [mem_union] at hyRight hyLeft
  rcases hyRight with hyNear | hyFar
  · rcases hyLeft with hzNear | hzFar
    · simp only [fareyRightNear, fareyLeftNear, mem_filter] at hyNear hzNear
      linarith [hyNear.2.1, hzNear.2.1]
    · simp only [fareyRightNear, fareyLeftFar, mem_filter] at hyNear hzFar
      linarith [hyNear.2.1, hzFar.2.1]
  · rcases hyLeft with hzNear | hzFar
    · simp only [fareyRightFar, fareyLeftNear, mem_filter] at hyFar hzNear
      linarith [hyFar.2.1, hzNear.2.1]
    · simp only [fareyRightFar, fareyLeftFar, mem_filter] at hyFar hzFar
      linarith [hyFar.2.1, hzFar.2.1]
private theorem fareyOffdiag_partition {Q : Nat} (x : FareyIndex Q) :
    (fareyIndices Q).erase x =
      (fareyRightNear x ∪ fareyRightFar x) ∪
        (fareyLeftNear x ∪ fareyLeftFar x) := by
  ext y
  simp only [mem_erase, mem_fareyIndices, and_true, mem_union,
    fareyRightNear, fareyRightFar, fareyLeftNear, fareyLeftFar, mem_filter]
  constructor
  · intro hy
    have hvalue : Ne (fareyValue y : Real) (fareyValue x : Real) := by
      intro hxy
      have hrat : fareyValue y = fareyValue x := by exact_mod_cast hxy
      exact hy (fareyValue_injective Q hrat)
    rcases lt_or_gt_of_ne hvalue with hyx | hxy
    · by_cases hhalf : (fareyValue x : Real) - (fareyValue y : Real) <= 1 / 2
      · exact Or.inr (Or.inl ⟨trivial, hyx, hhalf⟩)
      · exact Or.inr (Or.inr ⟨trivial, hyx, lt_of_not_ge hhalf⟩)
    · by_cases hhalf : (fareyValue y : Real) - (fareyValue x : Real) <= 1 / 2
      · exact Or.inl (Or.inl ⟨trivial, hxy, hhalf⟩)
      · exact Or.inl (Or.inr ⟨trivial, hxy, lt_of_not_ge hhalf⟩)
  · intro hy
    rcases hy with (⟨_, hxy, _⟩ | ⟨_, hxy, _⟩) |
      (⟨_, hyx, _⟩ | ⟨_, hyx, _⟩)
    · exact fun heq => by subst y; exact lt_irrefl _ hxy
    · exact fun heq => by subst y; exact lt_irrefl _ hxy
    · exact fun heq => by subst y; exact lt_irrefl _ hyx
    · exact fun heq => by subst y; exact lt_irrefl _ hyx
private theorem fareyRightNear_sum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyRightNear x,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  apply fareyFejerSubsum hQ hN x (fareyRightNear x)
    (fun y => (fareyValue y : Real) - (fareyValue x : Real))
  · intro y hy
    simp only [fareyRightNear, mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x : Real) - (fareyValue y : Real)| =
        (fareyValue y : Real) - (fareyValue x : Real) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hy.2.1)), neg_sub]
    rw [habs, min_eq_left]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyRightNear, mem_filter] at hy
    have hx0 : (0 : Real) <= fareyValue x := by
      exact_mod_cast fareyValue_nonneg x
    have hy1 : (fareyValue y : Real) < 1 := by
      exact_mod_cast fareyValue_lt_one y
    linarith
  · intro y hy z hz
    congr 1
    ring
  · intro y hy hxy
    subst y
    simp only [fareyRightNear, mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
private theorem fareyRightFar_sum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyRightFar x,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  apply fareyFejerSubsum hQ hN x (fareyRightFar x)
    (fun y => 1 - ((fareyValue y : Real) - (fareyValue x : Real)))
  · intro y hy
    simp only [fareyRightFar, mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x : Real) - (fareyValue y : Real)| =
        (fareyValue y : Real) - (fareyValue x : Real) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hy.2.1)), neg_sub]
    rw [habs, min_eq_right]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyRightFar, mem_filter] at hy
    linarith [hy.2.1]
  · intro y hy z hz
    rw [show
      (1 - ((fareyValue y : Real) - (fareyValue x : Real))) -
          (1 - ((fareyValue z : Real) - (fareyValue x : Real))) =
        -((fareyValue y : Real) - (fareyValue z : Real)) by ring, abs_neg]
  · intro y hy hxy
    subst y
    simp only [fareyRightFar, mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
private theorem fareyLeftNear_sum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyLeftNear x,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  apply fareyFejerSubsum hQ hN x (fareyLeftNear x)
    (fun y => (fareyValue x : Real) - (fareyValue y : Real))
  · intro y hy
    simp only [fareyLeftNear, mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x : Real) - (fareyValue y : Real)| =
        (fareyValue x : Real) - (fareyValue y : Real) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hy.2.1))]
    rw [habs, min_eq_left]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyLeftNear, mem_filter] at hy
    have hx1 : (fareyValue x : Real) < 1 := by
      exact_mod_cast fareyValue_lt_one x
    have hy0 : (0 : Real) <= fareyValue y := by
      exact_mod_cast fareyValue_nonneg y
    linarith
  · intro y hy z hz
    rw [show
      ((fareyValue x : Real) - (fareyValue y : Real)) -
          ((fareyValue x : Real) - (fareyValue z : Real)) =
        -((fareyValue y : Real) - (fareyValue z : Real)) by ring, abs_neg]
  · intro y hy hxy
    subst y
    simp only [fareyLeftNear, mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
private theorem fareyLeftFar_sum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyLeftFar x,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  apply fareyFejerSubsum hQ hN x (fareyLeftFar x)
    (fun y => 1 - ((fareyValue x : Real) - (fareyValue y : Real)))
  · intro y hy
    simp only [fareyLeftFar, mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x : Real) - (fareyValue y : Real)| =
        (fareyValue x : Real) - (fareyValue y : Real) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hy.2.1))]
    rw [habs, min_eq_right]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyLeftFar, mem_filter] at hy
    linarith [hy.2.1]
  · intro y hy z hz
    congr 1
    ring
  · intro y hy hxy
    subst y
    simp only [fareyLeftFar, mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
/-- Every Farey Fejer row has the source-order bound `O(N + Q^2)`. -/
private theorem fareyFejerRowSum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyIndices Q,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      18 * ((N : Real) + (Q : Real) ^ 2) := by
  let f : FareyIndex Q -> Real := fun y =>
    fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real))
  let B : Real := 4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2))
  have hpartition : ∑ y ∈ (fareyIndices Q).erase x, f y =
      (∑ y ∈ fareyRightNear x, f y) + (∑ y ∈ fareyRightFar x, f y) +
        ((∑ y ∈ fareyLeftNear x, f y) + (∑ y ∈ fareyLeftFar x, f y)) := by
    rw [fareyOffdiag_partition]
    rw [Finset.sum_union (fareyRight_disjoint_left x)]
    rw [Finset.sum_union (fareyRightNear_disjoint_rightFar x)]
    rw [Finset.sum_union (fareyLeftNear_disjoint_leftFar x)]
  have hrightNear : ∑ y ∈ fareyRightNear x, f y <= B := by
    exact fareyRightNear_sum hQ hN x
  have hrightFar : ∑ y ∈ fareyRightFar x, f y <= B := by
    exact fareyRightFar_sum hQ hN x
  have hleftNear : ∑ y ∈ fareyLeftNear x, f y <= B := by
    exact fareyLeftNear_sum hQ hN x
  have hleftFar : ∑ y ∈ fareyLeftFar x, f y <= B := by
    exact fareyLeftFar_sum hQ hN x
  have hoffdiag : ∑ y ∈ (fareyIndices Q).erase x, f y <= 4 * B := by
    rw [hpartition]
    linarith
  have hdiag : f x <= 2 * (N : Real) := by
    simpa [f] using fejerKernel_le N 0
  have htotal := add_le_add hoffdiag hdiag
  have hdecomp := Finset.sum_erase_add (fareyIndices Q) f (mem_fareyIndices x)
  change (∑ y ∈ (fareyIndices Q).erase x, f y) + f x =
    ∑ y ∈ fareyIndices Q, f y at hdecomp
  calc
    ∑ y ∈ fareyIndices Q, f y =
        (∑ y ∈ (fareyIndices Q).erase x, f y) + f x := hdecomp.symm
    _ <= 4 * B + 2 * (N : Real) := htotal
    _ <= 18 * ((N : Real) + (Q : Real) ^ 2) := by
      dsimp [B]
      have hQreal : (0 : Real) < Q := by exact_mod_cast hQ
      field_simp [ne_of_gt hQreal]
      nlinarith
end BombieriVinogradov.LargeSieve
end
end

section
set_option autoImplicit false
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
private theorem doubledPhase_gram {ι : Type*} (L : Nat) (x : ι -> Real) (i j : ι) :
    ∑ r : Fin L × Fin L,
        conj (doubledPhaseMatrix L x r i) * doubledPhaseMatrix L x r j =
      phaseSum L (x j - x i) * conj (phaseSum L (x j - x i)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [doubledPhaseMatrix, map_mul, conj_additivePhase]
  simp only [neg_neg]
  have hterm (u v : Fin L) :
      (additivePhase (-((u : Nat) * x i)) * additivePhase ((v : Nat) * x i)) *
          (additivePhase ((u : Nat) * x j) * additivePhase (-((v : Nat) * x j))) =
        additivePhase ((u : Nat) * (x j - x i)) *
          additivePhase (-((v : Nat) * (x j - x i))) := by
    calc
      (additivePhase (-((u : Nat) * x i)) * additivePhase ((v : Nat) * x i)) *
          (additivePhase ((u : Nat) * x j) * additivePhase (-((v : Nat) * x j))) =
        additivePhase (-((u : Nat) * x i) + (v : Nat) * x i) *
          additivePhase ((u : Nat) * x j + (-((v : Nat) * x j))) := by
            rw [additivePhase_add, additivePhase_add]
      _ = additivePhase
          ((-((u : Nat) * x i) + (v : Nat) * x i) +
            ((u : Nat) * x j + (-((v : Nat) * x j)))) :=
        (additivePhase_add _ _).symm
      _ = additivePhase
          ((u : Nat) * (x j - x i) + (-((v : Nat) * (x j - x i)))) := by
        congr 1
        ring
      _ = additivePhase ((u : Nat) * (x j - x i)) *
          additivePhase (-((v : Nat) * (x j - x i))) := additivePhase_add _ _
  simp_rw [hterm]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hpos : (∑ u : Fin L, additivePhase ((u : Nat) * (x j - x i))) =
      phaseSum L (x j - x i) := by
    rw [phaseSum]
    exact (Finset.sum_range (fun u => additivePhase ((u : Real) * (x j - x i)))).symm
  have hneg : (∑ v : Fin L, additivePhase (-((v : Nat) * (x j - x i)))) =
      conj (phaseSum L (x j - x i)) := by
    calc
      (∑ v : Fin L, additivePhase (-((v : Nat) * (x j - x i)))) =
          ∑ v : Fin L, conj (additivePhase ((v : Nat) * (x j - x i))) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [conj_additivePhase]
      _ = conj (∑ v : Fin L, additivePhase ((v : Nat) * (x j - x i))) := by
        rw [map_sum]
      _ = conj (phaseSum L (x j - x i)) := by rw [hpos]
  rw [hpos, hneg]
private theorem norm_doubledPhase_gram {ι : Type*} {N : Nat} (hN : 0 < N)
    (x : ι -> Real) (i j : ι) :
    ‖∑ r : Fin (2 * N) × Fin (2 * N),
        conj (doubledPhaseMatrix (2 * N) x r i) *
          doubledPhaseMatrix (2 * N) x r j‖ =
      (N : Real) * fejerKernel (2 * N) (x j - x i) := by
  rw [doubledPhase_gram, norm_mul, norm_conj]
  unfold fejerKernel
  have hNreal : Ne (N : Real) 0 := by exact_mod_cast Nat.ne_of_gt hN
  push_cast
  field_simp [hNreal]
/-- The doubled-window dual energy over Farey points is `O(N * (N + Q^2))`. -/
private theorem fareyDoubledWindowEnergy {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (b : FareyIndex Q -> Complex) :
    ∑ r ∈ (Finset.univ : Finset (Fin (2 * N) × Fin (2 * N))),
        ‖∑ i ∈ fareyIndices Q,
          doubledPhaseMatrix (2 * N)
            (fun y => (fareyValue y : Real)) r i * b i‖ ^ 2 <=
      ((N : Real) * 18 * ((2 * N : Nat) + (Q : Real) ^ 2)) *
        ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 := by
  let xv : FareyIndex Q -> Real := fun y => (fareyValue y : Real)
  let k : FareyIndex Q -> FareyIndex Q -> Real := fun i j =>
    (N : Real) * fejerKernel (2 * N) (xv j - xv i)
  apply complexGramSchurBoundFinset
    (Finset.univ : Finset (Fin (2 * N) × Fin (2 * N)))
    (fareyIndices Q) (doubledPhaseMatrix (2 * N) xv) b k
  · intro i hi j hj
    dsimp [k]
    exact mul_nonneg (Nat.cast_nonneg N) (fejerKernel_nonneg _ _)
  · intro i hi j hj
    dsimp [k, xv]
    congr 1
    rw [show (fareyValue j : Real) - (fareyValue i : Real) =
      -((fareyValue i : Real) - (fareyValue j : Real)) by ring, fejerKernel_neg]
  · intro i hi
    have hrow := fareyFejerRowSum hQ
      (Nat.mul_pos (by norm_num : 0 < 2) hN) i
    dsimp [k, xv]
    calc
      ∑ j ∈ fareyIndices Q, (N : Real) *
          fejerKernel (2 * N) ((fareyValue j : Real) - (fareyValue i : Real)) =
        (N : Real) * ∑ j ∈ fareyIndices Q,
          fejerKernel (2 * N) ((fareyValue j : Real) - (fareyValue i : Real)) := by
            rw [Finset.mul_sum]
      _ = (N : Real) * ∑ j ∈ fareyIndices Q,
          fejerKernel (2 * N) ((fareyValue i : Real) - (fareyValue j : Real)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [show (fareyValue j : Real) - (fareyValue i : Real) =
          -((fareyValue i : Real) - (fareyValue j : Real)) by ring, fejerKernel_neg]
      _ <= (N : Real) *
          (18 * (((2 * N : Nat) : Real) + (Q : Real) ^ 2)) := by
        gcongr
      _ = (N : Real) * 18 * ((2 * N : Nat) + (Q : Real) ^ 2) := by ring
  · intro i hi j hj
    simpa using (norm_doubledPhase_gram hN xv i j).le
private theorem doubledWindowEmbedding_injective (N : Nat) :
    Function.Injective (doubledWindowEmbedding N) := by
  intro p q hpq
  have hsecond : p.2.1 = q.2.1 := congrArg (fun z => z.2.1) hpq
  have hfirst : p.1.1 + p.2.1 = q.1.1 + q.2.1 :=
    congrArg (fun z => z.1.1) hpq
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    exact hsecond
private theorem doubledWindowEmbedding_apply {Q N : Nat}
    (b : FareyIndex Q -> Complex) (p : Fin N × Fin N) :
    ∑ i ∈ fareyIndices Q,
        doubledPhaseMatrix (2 * N) (fun y => (fareyValue y : Real))
          (doubledWindowEmbedding N p) i * b i =
      fareyDualSample b p.1.1 := by
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [doubledPhaseMatrix, doubledWindowEmbedding, fareyDualSample]
  congr 1
  rw [← additivePhase_add]
  congr 1
  push_cast
  ring
/-- Averaging the doubled window majorizes the original dual interval energy. -/
private theorem fareyDualSample_le_doubledWindow {Q N : Nat}
    (b : FareyIndex Q -> Complex) :
    (N : Real) * ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      ∑ r : Fin (2 * N) × Fin (2 * N),
        ‖∑ i ∈ fareyIndices Q,
          doubledPhaseMatrix (2 * N) (fun y => (fareyValue y : Real)) r i * b i‖ ^ 2 := by
  let g : (Fin (2 * N) × Fin (2 * N)) -> Real := fun r =>
    ‖∑ i ∈ fareyIndices Q,
      doubledPhaseMatrix (2 * N) (fun y => (fareyValue y : Real)) r i * b i‖ ^ 2
  have hinj := doubledWindowEmbedding_injective N
  have hle := sum_comp_le_sum_of_injective (doubledWindowEmbedding N) hinj g
    (fun r => sq_nonneg _)
  have heq : ∑ p : Fin N × Fin N, g (doubledWindowEmbedding N p) =
      (N : Real) * ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [g, doubledWindowEmbedding_apply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  rw [← heq]
  exact hle
/-- The source-scale dual additive large-sieve bound. -/
private theorem fareyDualEnergy {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (b : FareyIndex Q -> Complex) :
    ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 := by
  have hmajor := fareyDualSample_le_doubledWindow (N := N) b
  have hwindow := fareyDoubledWindowEnergy hQ hN b
  have hmul : (N : Real) * ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      (N : Real) *
        (18 * (((2 * N : Nat) : Real) + (Q : Real) ^ 2) *
          ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2) := by
    exact hmajor.trans (by simpa [mul_assoc] using hwindow)
  have hNreal : (0 : Real) < N := by exact_mod_cast hN
  have hbase : ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      18 * (((2 * N : Nat) : Real) + (Q : Real) ^ 2) *
        ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 :=
    (mul_le_mul_iff_of_pos_left hNreal).mp hmul
  apply hbase.trans
  have hmass : 0 <= ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 := by positivity
  have hcoef : 18 * (((2 * N : Nat) : Real) + (Q : Real) ^ 2) <=
      36 * ((N : Real) + (Q : Real) ^ 2) := by
    push_cast
    nlinarith [sq_nonneg (Q : Real)]
  exact mul_le_mul_of_nonneg_right hcoef hmass
private theorem fareyAdditive_duality {Q N : Nat} (a : Nat -> Complex) :
    (((∑ i ∈ fareyIndices Q, ‖fareyAdditiveSample a N i‖ ^ 2 : Real) : Real) :
        Complex) =
      ∑ n ∈ range N, a n *
        fareyDualSample (Q := Q)
          (fun i : FareyIndex Q => conj (fareyAdditiveSample (Q := Q) a N i)) n := by
  have hterm (z : Complex) : ((‖z‖ ^ 2 : Real) : Complex) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [Complex.ofReal_sum]
  simp_rw [hterm, fareyAdditiveSample, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [fareyDualSample, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro i hi
  ring
/-- The additive large sieve for all reduced fractions of level at most `Q`. -/
private theorem additiveLargeSieve {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (a : Nat -> Complex) :
    ∑ i ∈ fareyIndices Q, ‖fareyAdditiveSample a N i‖ ^ 2 <=
      36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  let S : FareyIndex Q -> Complex := fun i => fareyAdditiveSample a N i
  let E : Real := ∑ i ∈ fareyIndices Q, ‖S i‖ ^ 2
  let mass : Real := ∑ n ∈ range N, ‖a n‖ ^ 2
  let b : FareyIndex Q -> Complex := fun i => conj (S i)
  let T : Nat -> Complex := fun n => fareyDualSample b n
  let B : Real := 36 * ((N : Real) + (Q : Real) ^ 2)
  have hE0 : 0 <= E := by dsimp [E]; positivity
  have hid := fareyAdditive_duality (Q := Q) (N := N) a
  change (E : Complex) = ∑ n ∈ range N, a n * T n at hid
  have hnorm : E = ‖∑ n ∈ range N, a n * T n‖ := by
    calc
      E = ‖(E : Complex)‖ := by simp [abs_of_nonneg hE0]
      _ = ‖∑ n ∈ range N, a n * T n‖ := congrArg norm hid
  have htri : E <= ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
    calc
      E = ‖∑ n ∈ range N, a n * T n‖ := hnorm
      _ <= ∑ n ∈ range N, ‖a n * T n‖ := norm_sum_le _ _
      _ = ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [norm_mul]
  have hsq : E ^ 2 <= (∑ n ∈ range N, ‖a n‖ * ‖T n‖) ^ 2 :=
    pow_le_pow_left₀ hE0 htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range N)
    (fun n => ‖a n‖) (fun n => ‖T n‖)
  have hpre : E ^ 2 <= mass * ∑ n ∈ range N, ‖T n‖ ^ 2 := by
    exact hsq.trans (by simpa [mass] using hcs)
  have hdualFin := fareyDualEnergy hQ hN b
  have hdual : ∑ n ∈ range N, ‖T n‖ ^ 2 <= B * E := by
    rw [Finset.sum_range]
    simpa [T, B, b, E] using hdualFin
  have hmass0 : 0 <= mass := by dsimp [mass]; positivity
  have hE2 : E ^ 2 <= mass * (B * E) :=
    hpre.trans (mul_le_mul_of_nonneg_left hdual hmass0)
  by_cases hEz : E = 0
  · change E <= B * mass
    rw [hEz]
    dsimp [B, mass]
    positivity
  · have hEpos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hEz)
    have hcancel : E <= mass * B := by
      apply (mul_le_mul_iff_of_pos_right hEpos).mp
      nlinarith [hE2]
    change E <= B * mass
    nlinarith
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
/-- Squared-norm form of primitive Gauss-sum inversion. -/
private theorem q_mul_norm_intervalCharacterSum_sq {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi)
    (a : Int -> Complex) (M : Int) (N : Nat) :
    (q : Real) * ‖intervalCharacterSum a M N q chi‖ ^ 2 =
      ‖unitCharacterSum (intervalAdditiveResidueSum a M N q) chi⁻¹‖ ^ 2 := by
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  calc
    (q : Real) * ‖intervalCharacterSum a M N q chi‖ ^ 2 =
        ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ ^ 2 *
          ‖intervalCharacterSum a M N q chi‖ ^ 2 := by
      rw [norm_gaussSum_stdAddChar_sq hchiInv]
    _ = ‖gaussSum chi⁻¹ ZMod.stdAddChar * intervalCharacterSum a M N q chi‖ ^ 2 := by
      rw [norm_mul]
      ring
    _ = _ := by
      rw [gauss_mul_intervalCharacterSum hchi a M N]
/-- Inversion permutes the finite set of primitive characters. -/
private theorem sum_primitive_inv (q : Nat) (f : DirichletCharacter Complex q -> Real) :
    ∑ chi ∈ primitiveCharacters q, f chi⁻¹ =
      ∑ chi ∈ primitiveCharacters q, f chi := by
  classical
  apply Finset.sum_bij (s := primitiveCharacters q) (t := primitiveCharacters q)
    (fun chi hchi => chi⁻¹)
  · intro chi hchi
    have hprimitive : DirichletCharacter.IsPrimitive chi := by
      simpa [primitiveCharacters] using hchi
    have hinv : DirichletCharacter.IsPrimitive chi⁻¹ := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hprimitive
    simpa [primitiveCharacters] using hinv
  · intro chi hchi psi hpsi heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro psi hpsi
    refine ⟨psi⁻¹, ?_, ?_⟩
    · have hprimitive : DirichletCharacter.IsPrimitive psi := by
        simpa [primitiveCharacters] using hpsi
      have hinv : DirichletCharacter.IsPrimitive psi⁻¹ := by
        rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
        exact hprimitive
      simpa [primitiveCharacters] using hinv
    · simp
  · intro chi hchi
    rfl
/-- At a fixed positive modulus, the source weight `q / phi(q)` cancels
exactly against the Gauss norm and character Parseval constants. -/
private theorem weightedPrimitiveCharacterSum_le_additive {q : Nat} [NeZero q]
    (a : Int -> Complex) (M : Int) (N : Nat) :
    ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖intervalCharacterSum a M N q chi‖ ^ 2 <=
      ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2 := by
  classical
  let b : (ZMod q)ˣ -> Complex := intervalAdditiveResidueSum a M N q
  let S : Real := ∑ chi ∈ primitiveCharacters q,
    ‖intervalCharacterSum a M N q chi‖ ^ 2
  let E : Real := ∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2
  have hscaled : (q : Real) * S =
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2 := by
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hprimitive : DirichletCharacter.IsPrimitive chi := by
      simpa [primitiveCharacters] using hchi
    exact q_mul_norm_intervalCharacterSum_sq hprimitive a M N
  have hinv :
      (∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2) =
        ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 := by
    exact sum_primitive_inv q (fun chi => ‖unitCharacterSum b chi‖ ^ 2)
  have hparseval :
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 <=
        (q.totient : Real) * E := by
    simpa [E] using primitiveCharacterParseval_le b
  have hcore : (q : Real) * S <= (q.totient : Real) * E := by
    rw [hscaled, hinv]
    exact hparseval
  have hphi : 0 < (q.totient : Real) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  change ((q : Real) / (q.totient : Real)) * S <= E
  calc
    ((q : Real) / (q.totient : Real)) * S =
        ((q : Real) * S) / (q.totient : Real) := by ring
    _ <= ((q.totient : Real) * E) / (q.totient : Real) := by
      exact (div_le_div_iff_of_pos_right hphi).2 hcore
    _ = E := by field_simp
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
/-- Expand a sum over the explicit dependent Farey index into moduli and
units. -/
private theorem sum_fareyIndices_eq_sum_attach {Q : Nat} (f : FareyIndex Q -> Real) :
    ∑ i ∈ fareyIndices Q, f i =
      ∑ q ∈ (Icc 1 Q).attach, ∑ u : (ZMod q.1)ˣ, f ⟨q, u⟩ := by
  unfold fareyIndices
  rw [Finset.sum_sigma]
private theorem modulusAdditiveEnergy_eq {q : Nat} [NeZero q]
    (a : Int -> Complex) (M : Int) (N : Nat) :
    modulusAdditiveEnergy a M N q =
      ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2 := by
  simp [modulusAdditiveEnergy, NeZero.ne q]
/-- The sum of fixed-modulus additive energies is exactly the Farey energy of
the shifted coefficient sequence. -/
private theorem sum_modulusAdditiveEnergy_eq_fareySamples
    (Q : Nat) (a : Int -> Complex) (M : Int) (N : Nat) :
    ∑ q ∈ Icc 1 Q, modulusAdditiveEnergy a M N q =
      ∑ i ∈ fareyIndices Q,
        ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N i‖ ^ 2 := by
  rw [sum_fareyIndices_eq_sum_attach]
  rw [← Finset.sum_attach (Icc 1 Q) (modulusAdditiveEnergy a M N)]
  apply Finset.sum_congr rfl
  intro q hqattach
  let _ : NeZero q.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp q.2).1⟩
  rw [modulusAdditiveEnergy_eq]
  apply Finset.sum_congr rfl
  intro u hu
  rw [norm_intervalAdditiveResidueSum_eq_fareySample q.2 a M N u]
/-- The primitive Dirichlet-character large sieve with explicit constant
`36`, including arbitrary integer interval origin. -/
private theorem characterLargeSieveNat (M : Int) (N Q : Nat) (a : Int -> Complex)
    (hQ : 1 <= Q) :
    ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖intervalCharacterSum a M N q chi‖ ^ 2 <=
      36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : Int)), ‖a n‖ ^ 2 := by
  by_cases hNzero : N = 0
  · subst N
    simp [intervalCharacterSum]
  have hN : 0 < N := Nat.pos_of_ne_zero hNzero
  have hQpos : 0 < Q := Nat.zero_lt_of_lt hQ
  have hfixed :
      (∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q,
            ‖intervalCharacterSum a M N q chi‖ ^ 2) <=
        ∑ q ∈ Icc 1 Q, modulusAdditiveEnergy a M N q := by
    apply Finset.sum_le_sum
    intro q hq
    let _ : NeZero q := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩
    rw [modulusAdditiveEnergy_eq]
    exact weightedPrimitiveCharacterSum_le_additive a M N
  calc
    _ <= ∑ q ∈ Icc 1 Q, modulusAdditiveEnergy a M N q := hfixed
    _ = ∑ i ∈ fareyIndices Q,
        ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N i‖ ^ 2 :=
      sum_modulusAdditiveEnergy_eq_fareySamples Q a M N
    _ <= 36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ k ∈ range N, ‖shiftedIntervalCoefficients a M k‖ ^ 2 :=
      additiveLargeSieve hQpos hN (shiftedIntervalCoefficients a M)
    _ = 36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : Int)), ‖a n‖ ^ 2 := by
      rw [sum_int_Ioc_eq_sum_range (fun n => ‖a n‖ ^ 2) M N]
      rfl
end BombieriVinogradov.LargeSieve
end
end

section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
/-- The one-dimensional character large sieve in the positive-interval
coefficient convention used by the bilinear estimates. -/
private theorem positiveCharacterEnergy (M Q : Nat) (a : Nat -> Complex)
    (hQ : 1 <= Q) :
    ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q, ‖positiveCharacterSum a M q chi‖ ^ 2 <=
      36 * ((M : Real) + (Q : Real) ^ 2) * positiveCoefficientMass a M := by
  simpa [positiveCharacterSum, positiveCoefficientMass] using
    (characterLargeSieveNat 0 M Q (positiveIntervalCoefficients a) hQ)
end BombieriVinogradov.VaughanMeanValue
end
end

set_option autoImplicit false
open Finset Real
open scoped BigOperators
open BombieriVinogradov
open BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve

theorem _root_.P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_nonmaximalBilinearLargeSieve
    (M N Q : Nat) (a b : Nat -> Complex) (hQ : 1 <= Q) :
    ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖bilinearCharacterProduct a b M N q chi‖ <=
      Real.sqrt (36 * ((M : Real) + (Q : Real) ^ 2) *
          positiveCoefficientMass a M) *
        Real.sqrt (36 * ((N : Real) + (Q : Real) ^ 2) *
          positiveCoefficientMass b N) := by
  let weight : PrimitiveCharacterIndex -> Real := fun i =>
    (i.1 : Real) / (i.1.totient : Real)
  let left : PrimitiveCharacterIndex -> Real := fun i =>
    ‖positiveCharacterSum a M i.1 i.2‖
  let right : PrimitiveCharacterIndex -> Real := fun i =>
    ‖positiveCharacterSum b N i.1 i.2‖
  let leftWeighted : PrimitiveCharacterIndex -> Real := fun i =>
    Real.sqrt (weight i) * left i
  let rightWeighted : PrimitiveCharacterIndex -> Real := fun i =>
    Real.sqrt (weight i) * right i
  have hweight (i : PrimitiveCharacterIndex) (hi : i ∈ primitiveCharacterIndices Q) :
      0 <= weight i := by
    dsimp [weight]
    positivity
  have hleftSquare :
      ∑ i ∈ primitiveCharacterIndices Q, leftWeighted i ^ 2 =
        ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q, ‖positiveCharacterSum a M q chi‖ ^ 2 := by
    unfold primitiveCharacterIndices
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hw : 0 <= (q : Real) / (q.totient : Real) := by positivity
    dsimp [leftWeighted, weight, left]
    rw [mul_pow, Real.sq_sqrt hw]
  have hrightSquare :
      ∑ i ∈ primitiveCharacterIndices Q, rightWeighted i ^ 2 =
        ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q, ‖positiveCharacterSum b N q chi‖ ^ 2 := by
    unfold primitiveCharacterIndices
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hw : 0 <= (q : Real) / (q.totient : Real) := by positivity
    dsimp [rightWeighted, weight, right]
    rw [mul_pow, Real.sq_sqrt hw]
  have hcauchy := Real.sum_mul_le_sqrt_mul_sqrt
    (primitiveCharacterIndices Q) leftWeighted rightWeighted
  have hflatten :
      (∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q,
            ‖bilinearCharacterProduct a b M N q chi‖) =
        ∑ i ∈ primitiveCharacterIndices Q, leftWeighted i * rightWeighted i := by
    unfold primitiveCharacterIndices
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hw : 0 <= (q : Real) / (q.totient : Real) := by positivity
    rw [show bilinearCharacterProduct a b M N q chi =
      positiveCharacterSum a M q chi * positiveCharacterSum b N q chi by rfl]
    rw [norm_mul]
    dsimp [leftWeighted, rightWeighted, weight, left, right]
    calc
      ((q : Real) / (q.totient : Real)) *
          (‖positiveCharacterSum a M q chi‖ *
            ‖positiveCharacterSum b N q chi‖) =
        (Real.sqrt ((q : Real) / (q.totient : Real)) *
            Real.sqrt ((q : Real) / (q.totient : Real))) *
          ‖positiveCharacterSum a M q chi‖ *
          ‖positiveCharacterSum b N q chi‖ := by
            rw [Real.mul_self_sqrt hw]
            ring
      _ = (Real.sqrt ((q : Real) / (q.totient : Real)) *
              ‖positiveCharacterSum a M q chi‖) *
            (Real.sqrt ((q : Real) / (q.totient : Real)) *
              ‖positiveCharacterSum b N q chi‖) := by ring
  rw [hflatten]
  apply hcauchy.trans
  rw [hleftSquare, hrightSquare]
  have hleftEnergy := positiveCharacterEnergy M Q a hQ
  have hrightEnergy := positiveCharacterEnergy N Q b hQ
  gcongr
