/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `BombieriVinogradov.VaughanMeanValue.vaughanMean_le_sourceScale_nat`, Prove2Me theorem 378aada3-f440-5101-9c28-fa780d1cb6ed
  https://prove2.me/theorems/378aada3-f440-5101-9c28-fa780d1cb6ed
Submission e16ba46c-55f6-4131-b2ca-9efbc72107a5 by bm,
  submitted 2026-12-23 08:34 UTC, accepted 2026-12-23 08:36 UTC.
Statement by bm, published 2026-12-23 08:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 08:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_vaughanMean_le_sourceScale_nat`;
  56 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeIISum
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_TypeITwoSum
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_0e80bf1a3059
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_583ba85b4aaf
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_7f04793dd8be
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_a0ec7dfb8f9d
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_aa54712cce9f
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_Vaug_af998e056c10
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_VaughanCutoff_Core
import Definitions.Def_TPB_Submission_BombieriVinogradov_Assembly_VaughanMeanValue_VaughanCutoff_Logs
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
import Theorems.Thm_BombieriVinogradov_VaughanMeanValue_vaughanMean_le_outerRange
import Theorems.Thm_BombieriVinogradov_VaughanMeanValue_vaughanMean_le_preoptimized

section
set_option autoImplicit false
namespace BombieriVinogradov.VaughanMeanValue
private theorem scale_four_sq_le_eight_cube {S L : Real}
    (hS : 0 <= S) (hLtwo : L ^ 2 <= 2 * L ^ 3) :
    S * (4 * L ^ 2) <= S * (8 * L ^ 3) := by
  have hscaled := mul_le_mul_of_nonneg_left hLtwo hS
  nlinarith
private theorem mul_le_two_sq {a b L : Real}
    (ha : 0 <= a) (hb : 0 <= b) (haL : a <= L) (hbL : b <= 2 * L) :
    a * b <= 2 * L ^ 2 := by
  have hmul := mul_le_mul haL hbL hb (by linarith : 0 <= L)
  nlinarith
private theorem mul_le_sq {a b L : Real}
    (ha : 0 <= a) (hb : 0 <= b) (haL : a <= L) (hbL : b <= L) :
    a * b <= L ^ 2 := by
  have hmul := mul_le_mul haL hbL hb (by linarith : 0 <= L)
  nlinarith
private theorem absorb_vaughan_terms
    {x a b c d short logX logXOne logTwoQ logu loguOne L S : Real}
    (hLhalf : 1 / 2 <= L)
    (hx : 0 <= x) (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c)
    (hd : 0 <= d)
    (hlogX0 : 0 <= logX) (hlogXOne0 : 0 <= logXOne)
    (hlogTwoQ0 : 0 <= logTwoQ) (hlogu0 : 0 <= logu)
    (hloguOne0 : 0 <= loguOne) (hS : 0 <= S)
    (hxS : x <= S) (haS : a <= S) (hbS : b <= S) (hcS : c <= S)
    (hdS : d <= S) (hshortS : short <= S)
    (hlogX : logX <= L) (hlogXOne : logXOne <= 2 * L)
    (hlogTwoQ : logTwoQ <= L) (hlogu : logu <= L)
    (hloguOne : loguOne <= 2 * L) :
    (3 * x * logXOne ^ 2 + 4 * a * logTwoQ * logXOne) +
        (3 * x * logXOne ^ 2 + 2 * a * logu * logTwoQ +
          11520 * logX ^ 3 * (2 * x + 2 * b + 2 * c + 2 * d)) +
      11520 * logX ^ 3 * (2 * x + 3 * b + 2 * d) + short * loguOne <=
        200000 * S * L ^ 3 := by
  have hL : 0 <= L := by linarith
  have hLtwo : L ^ 2 <= 2 * L ^ 3 := by nlinarith [sq_nonneg L]
  have hLone : L <= 4 * L ^ 3 := by nlinarith [sq_nonneg L]
  have hlogXOneSq : logXOne ^ 2 <= 4 * L ^ 2 := by
    nlinarith [sq_nonneg (2 * L - logXOne)]
  have hbase : x * logXOne ^ 2 <= 8 * S * L ^ 3 := by
    calc
      _ <= S * (4 * L ^ 2) := mul_le_mul hxS hlogXOneSq (sq_nonneg _) hS
      _ <= S * (8 * L ^ 3) := scale_four_sq_le_eight_cube hS hLtwo
      _ = _ := by ring
  have hfirstLogs : a * logTwoQ * logXOne <= 4 * S * L ^ 3 := by
    have hlogs := mul_le_two_sq hlogTwoQ0 hlogXOne0 hlogTwoQ hlogXOne
    calc
      _ <= a * (2 * L ^ 2) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hlogs ha
      _ <= S * (2 * L ^ 2) := mul_le_mul_of_nonneg_right haS (by positivity)
      _ <= 4 * S * L ^ 3 := by
        have := mul_le_mul_of_nonneg_left hLtwo hS
        nlinarith
  have hsecondLogs : a * logu * logTwoQ <= 2 * S * L ^ 3 := by
    have hlogs := mul_le_sq hlogu0 hlogTwoQ0 hlogu hlogTwoQ
    calc
      _ <= a * L ^ 2 := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hlogs ha
      _ <= S * L ^ 2 := mul_le_mul_of_nonneg_right haS (sq_nonneg L)
      _ <= S * (2 * L ^ 3) := mul_le_mul_of_nonneg_left hLtwo hS
      _ = 2 * S * L ^ 3 := by ring
  have hlogXpow : logX ^ 3 <= L ^ 3 := by gcongr
  have hcoreTwo : 2 * x + 2 * b + 2 * c + 2 * d <= 8 * S := by linarith
  have hcoreThree : 2 * x + 3 * b + 2 * d <= 7 * S := by linarith
  have hlargeTwo : logX ^ 3 * (2 * x + 2 * b + 2 * c + 2 * d) <=
      8 * S * L ^ 3 := by
    nlinarith [mul_le_mul hlogXpow hcoreTwo (by positivity) (pow_nonneg hL 3)]
  have hlargeThree : logX ^ 3 * (2 * x + 3 * b + 2 * d) <=
      7 * S * L ^ 3 := by
    nlinarith [mul_le_mul hlogXpow hcoreThree (by positivity) (pow_nonneg hL 3)]
  have hremainder : short * loguOne <= 8 * S * L ^ 3 := by
    calc
      _ <= S * (2 * L) := mul_le_mul hshortS hloguOne hloguOne0 hS
      _ <= 8 * S * L ^ 3 := by
        have := mul_le_mul_of_nonneg_left hLone hS
        nlinarith
  nlinarith
end BombieriVinogradov.VaughanMeanValue
end

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
private theorem two_le_cast_product (X Q : Nat) (hX : 2 <= X) (hQ : 1 <= Q) :
    (2 : Real) <= (X : Real) * (Q : Real) := by
  have hXcast : (2 : Real) <= (X : Real) := by exact_mod_cast hX
  have hQcast : (1 : Real) <= (Q : Real) := by exact_mod_cast hQ
  nlinarith [mul_le_mul hXcast hQcast (by norm_num : (0 : Real) <= 1)
    (by positivity : (0 : Real) <= (X : Real))]
private theorem half_le_vaughanLogScale (X Q : Nat) (hX : 2 <= X) (hQ : 1 <= Q) :
    (1 / 2 : Real) <= vaughanLogScale X Q := by
  have hhalfLogTwo : (1 / 2 : Real) <= Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
    norm_num at h ⊢
    linarith
  exact hhalfLogTwo.trans
    (Real.log_le_log (by norm_num) (two_le_cast_product X Q hX hQ))
private theorem log_X_le_vaughanLogScale (X Q : Nat) (hX : 2 <= X) (hQ : 1 <= Q) :
    Real.log (X : Real) <= vaughanLogScale X Q := by
  unfold vaughanLogScale
  apply Real.log_le_log
  · exact_mod_cast (show 0 < X by omega)
  · have hQcast : (1 : Real) <= (Q : Real) := by exact_mod_cast hQ
    nlinarith [mul_le_mul_of_nonneg_left hQcast (by positivity : (0 : Real) <= (X : Real))]
private theorem log_twoQ_le_vaughanLogScale (X Q : Nat) (hX : 2 <= X) (hQ : 1 <= Q) :
    Real.log (2 * (Q : Real)) <= vaughanLogScale X Q := by
  unfold vaughanLogScale
  apply Real.log_le_log
  · exact mul_pos (by norm_num) (by exact_mod_cast (show 0 < Q by omega))
  · have hXcast : (2 : Real) <= (X : Real) := by exact_mod_cast hX
    have hQcast : 0 <= (Q : Real) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hXcast hQcast]
private theorem log_X_add_one_le_two_vaughanLogScale
    (X Q : Nat) (hX : 2 <= X) (hQ : 1 <= Q) :
    Real.log ((X + 1 : Nat) : Real) <= 2 * vaughanLogScale X Q := by
  have hXpos : 0 < (X : Real) := by exact_mod_cast (show 0 < X by omega)
  have hXOne : ((X + 1 : Nat) : Real) <= 2 * (X : Real) := by
    push_cast
    nlinarith [show (1 : Real) <= (X : Real) by exact_mod_cast (show 1 <= X by omega)]
  have hlogTwoX : Real.log (2 * (X : Real)) <= 2 * vaughanLogScale X Q := by
    rw [Real.log_mul (by norm_num : Ne (2 : Real) 0) hXpos.ne']
    have hlogTwo : Real.log 2 <= vaughanLogScale X Q :=
      Real.log_le_log (by norm_num) (two_le_cast_product X Q hX hQ)
    have hlogX := log_X_le_vaughanLogScale X Q hX hQ
    linarith
  exact (Real.log_le_log (by positivity) hXOne).trans hlogTwoX
private theorem log_u_le_vaughanLogScale
    (u X Q : Nat) (hu : 1 <= u) (huX : u <= X) (hX : 2 <= X) (hQ : 1 <= Q) :
    Real.log (u : Real) <= vaughanLogScale X Q := by
  have huXcast : (u : Real) <= (X : Real) := by exact_mod_cast huX
  apply (Real.log_le_log (by exact_mod_cast (show 0 < u by omega)) huXcast).trans
  exact log_X_le_vaughanLogScale X Q hX hQ
private theorem log_u_add_one_le_two_vaughanLogScale
    (u X Q : Nat) (huX : u <= X) (hX : 2 <= X) (hQ : 1 <= Q) :
    Real.log ((u + 1 : Nat) : Real) <= 2 * vaughanLogScale X Q := by
  have huXcast : ((u + 1 : Nat) : Real) <= ((X + 1 : Nat) : Real) := by
    exact_mod_cast Nat.add_le_add_right huX 1
  apply (Real.log_le_log (by positivity) huXcast).trans
  exact log_X_add_one_le_two_vaughanLogScale X Q hX hQ
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
private theorem middleLevelRoot_nonneg {x : Real} (hx : 0 <= x) :
    0 <= middleLevelRoot x := by
  exact Real.rpow_nonneg hx _
private theorem middleLevelRoot_pos {x : Real} (hx : 0 < x) :
    0 < middleLevelRoot x := by
  exact Real.rpow_pos_of_pos hx _
private theorem middleLevelRoot_cube {x : Real} (hx : 0 <= x) :
    middleLevelRoot x ^ 3 = x := by
  simpa [middleLevelRoot, one_div] using
    (Real.rpow_inv_natCast_pow hx (by norm_num : Ne (3 : Nat) 0))
private theorem middleLevelRoot_mul_sqrt {x : Real} (hx : 0 < x) :
    middleLevelRoot x * Real.sqrt x = x ^ (5 / 6 : Real) := by
  rw [middleLevelRoot, Real.sqrt_eq_rpow, ← Real.rpow_add hx]
  norm_num
private theorem sqrt_middleLevelRoot {x : Real} (hx : 0 <= x) :
    Real.sqrt (middleLevelRoot x) = x ^ (1 / 6 : Real) := by
  rw [Real.sqrt_eq_rpow, middleLevelRoot, ← Real.rpow_mul hx]
  norm_num
private theorem middleLevelRoot_le_self {x : Real} (hx : 1 <= x) :
    middleLevelRoot x <= x := by
  have hpow := Real.rpow_le_rpow_of_exponent_le hx
    (by norm_num : (1 / 3 : Real) <= 1)
  simpa [middleLevelRoot] using hpow
private theorem le_middleLevelRoot_of_cube_le {x q : Real}
    (hx : 0 <= x) (hq : 0 <= q) (hqCubeX : q ^ 3 <= x) :
    q <= middleLevelRoot x := by
  apply (pow_le_pow_iff_left₀ hq (middleLevelRoot_nonneg hx)
    (by norm_num : Ne (3 : Nat) 0)).mp
  rw [middleLevelRoot_cube hx]
  exact hqCubeX
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
private theorem smallLevelSqrt_le_sq {q : Real} (hq : 1 <= q) :
    Real.sqrt q <= q ^ 2 := by
  have hq0 : 0 <= q := by linarith
  have hqSq : q <= q ^ 2 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
  have hqSqOne : 1 <= q ^ 2 := hq.trans hqSq
  have hqFourth : q ^ 2 <= (q ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hqSqOne)]
  apply Real.sqrt_le_iff.mpr
  exact And.intro (sq_nonneg q) (hqSq.trans hqFourth)
private theorem smallLevelSmallTerm_le {x q : Real}
    (hq : 1 <= q) (hqSixthX : q ^ 6 <= x) :
    q ^ 2 * q ^ 2 * Real.sqrt q <= x := by
  have hscaled := mul_le_mul_of_nonneg_left (smallLevelSqrt_le_sq hq)
    (show 0 <= q ^ 2 * q ^ 2 by positivity)
  calc
    q ^ 2 * q ^ 2 * Real.sqrt q <= q ^ 2 * q ^ 2 * q ^ 2 := hscaled
    _ = q ^ 6 := by ring
    _ <= x := hqSixthX
private theorem smallLevelInverseTerm_eq {x q : Real} (hq : 1 <= q) :
    x * q / Real.sqrt (q ^ 2) = x := by
  have hq0 : 0 <= q := by linarith
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hq0]
  field_simp [show Ne q 0 by linarith]
private theorem smallLevelForwardTerm_le {x q : Real}
    (hx : 0 <= x) (hq : 1 <= q) (hqSixthX : q ^ 6 <= x) :
    q ^ 2 * Real.sqrt x * q <= x := by
  have hq0 : 0 <= q := by linarith
  have hcube0 : 0 <= q ^ 3 := by positivity
  have hcube : q ^ 3 <= Real.sqrt x := by
    have hsqrt := Real.sqrt_le_sqrt hqSixthX
    rw [show q ^ 6 = (q ^ 3) ^ 2 by ring, Real.sqrt_sq_eq_abs,
      abs_of_nonneg hcube0] at hsqrt
    exact hsqrt
  have hscaled := mul_le_mul_of_nonneg_right hcube (Real.sqrt_nonneg x)
  calc
    q ^ 2 * Real.sqrt x * q = q ^ 3 * Real.sqrt x := by ring
    _ <= Real.sqrt x * Real.sqrt x := hscaled
    _ = x := by nlinarith [Real.sq_sqrt hx]
private theorem smallLevelShortTerm_le {x q : Real}
    (hq : 1 <= q) (hqSixthX : q ^ 6 <= x) :
    q ^ 2 * q ^ 2 <= x := by
  have hq0 : 0 <= q := by linarith
  have hqSqOne : 1 <= q ^ 2 := by nlinarith [sq_nonneg (q - 1)]
  have hscaled := mul_le_mul_of_nonneg_left hqSqOne
    (show 0 <= q ^ 4 by positivity)
  calc
    q ^ 2 * q ^ 2 = q ^ 4 := by ring
    _ <= q ^ 4 * q ^ 2 := by simpa using hscaled
    _ = q ^ 6 := by ring
    _ <= x := hqSixthX
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
namespace BombieriVinogradov.VaughanMeanValue
private theorem smallLevelCutoff_one_le (Q : Nat) (hQ : 1 <= Q) :
    1 <= smallLevelCutoff Q := by
  exact Nat.one_le_pow 2 Q (by omega)
private theorem smallLevelCutoff_le (X Q : Nat) (hQ : 1 <= Q)
    (hqSixthX : Q ^ 6 <= X) :
    smallLevelCutoff Q <= X := by
  apply (Nat.pow_le_pow_right (by omega : 0 < Q) (by omega : 2 <= 6)).trans
  exact hqSixthX
end BombieriVinogradov.VaughanMeanValue
end

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
private theorem upperLevelRatio_nonneg {x q : Real} (hx : 0 <= x) :
    0 <= upperLevelRatio x q := by
  exact div_nonneg hx (sq_nonneg q)
private theorem upperLevelRatio_pos {x q : Real} (hx : 0 < x) (hq : 0 < q) :
    0 < upperLevelRatio x q := by
  exact div_pos hx (sq_pos_of_pos hq)
private theorem upperLevelRatio_le_self {x q : Real}
    (hx : 0 <= x) (hq : 1 <= q) :
    upperLevelRatio x q <= x := by
  have hqSqPos : 0 < q ^ 2 := sq_pos_of_pos (by linarith)
  have hqSqOne : 1 <= q ^ 2 := by nlinarith [sq_nonneg (q - 1)]
  rw [upperLevelRatio, div_le_iff₀ hqSqPos]
  exact le_mul_of_one_le_right hx hqSqOne
private theorem upperLevelRatio_mul_sq {x q : Real} (hq : Ne q 0) :
    upperLevelRatio x q * q ^ 2 = x := by
  rw [upperLevelRatio]
  field_simp
private theorem sqrt_upperLevelRatio {x q : Real}
    (hx : 0 <= x) (hq : 0 <= q) :
    Real.sqrt (upperLevelRatio x q) = Real.sqrt x / q := by
  rw [upperLevelRatio, Real.sqrt_div hx, Real.sqrt_sq_eq_abs, abs_of_nonneg hq]
private theorem upperLevelSixth_le_sqrt {x q : Real}
    (hx : 0 <= x) (hq : 0 <= q) (hxCube : x <= q ^ 3) :
    x ^ (1 / 6 : Real) <= Real.sqrt q := by
  have hpow := Real.rpow_le_rpow hx hxCube (by norm_num : (0 : Real) <= 1 / 6)
  calc
    x ^ (1 / 6 : Real) <= (q ^ 3) ^ (1 / 6 : Real) := hpow
    _ = (Real.rpow q (3 : Real)) ^ (1 / 6 : Real) := by
      congr 1
      exact (Real.rpow_natCast q 3).symm
    _ = Real.rpow q ((3 : Real) * (1 / 6 : Real)) := by
      exact (Real.rpow_mul hq (3 : Real) (1 / 6 : Real)).symm
    _ = Real.sqrt q := by
      norm_num
      exact (Real.sqrt_eq_rpow q).symm
private theorem upperLevelTwoThird_le_sq {x q : Real}
    (hx : 0 <= x) (hq : 0 <= q) (hxCube : x <= q ^ 3) :
    x ^ (2 / 3 : Real) <= q ^ 2 := by
  have hpow := Real.rpow_le_rpow hx hxCube (by norm_num : (0 : Real) <= 2 / 3)
  calc
    x ^ (2 / 3 : Real) <= (q ^ 3) ^ (2 / 3 : Real) := hpow
    _ = (Real.rpow q (3 : Real)) ^ (2 / 3 : Real) := by
      congr 1
      exact (Real.rpow_natCast q 3).symm
    _ = Real.rpow q ((3 : Real) * (2 / 3 : Real)) := by
      exact (Real.rpow_mul hq (3 : Real) (2 / 3 : Real)).symm
    _ = q ^ 2 := by
      norm_num
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
private theorem middleLevelQSqrt_le_sqrtX {x q : Real}
    (hx : 0 <= x) (hq : 0 <= q) (hqCubeX : q ^ 3 <= x) :
    q * Real.sqrt q <= Real.sqrt x := by
  apply (pow_le_pow_iff_left₀ (mul_nonneg hq (Real.sqrt_nonneg q))
    (Real.sqrt_nonneg x) (by norm_num : Ne (2 : Nat) 0)).mp
  rw [mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hx]
  nlinarith
private theorem middleLevelSqrtQ_le_sqrtX {x q : Real}
    (hx : 1 <= x) (hq : 1 <= q) (hqCubeX : q ^ 3 <= x) :
    Real.sqrt q <= Real.sqrt x := by
  apply Real.sqrt_le_sqrt
  have hqRoot := le_middleLevelRoot_of_cube_le (by positivity) (by linarith) hqCubeX
  exact hqRoot.trans (middleLevelRoot_le_self hx)
private theorem middleLevelSmallTerm_le {x q u : Real}
    (hx : 1 <= x) (hq : 1 <= q) (hqCubeX : q ^ 3 <= x)
    (hu : u <= middleLevelRoot x + 1) :
    u * q ^ 2 * Real.sqrt q <=
      x ^ (5 / 6 : Real) * q + Real.sqrt x * q ^ 2 := by
  have hx0 : 0 <= x := by linarith
  have hxpos : 0 < x := by linarith
  have hq0 : 0 <= q := by linarith
  have hroot0 : 0 <= middleLevelRoot x := middleLevelRoot_nonneg hx0
  have hqSqrt := middleLevelQSqrt_le_sqrtX hx0 hq0 hqCubeX
  have hsqrt := middleLevelSqrtQ_le_sqrtX hx hq hqCubeX
  have huScaled := mul_le_mul_of_nonneg_right hu
    (show 0 <= q ^ 2 * Real.sqrt q by positivity)
  have hfirst := mul_le_mul_of_nonneg_left hqSqrt
    (mul_nonneg hroot0 hq0)
  have hsecond := mul_le_mul_of_nonneg_left hsqrt (sq_nonneg q)
  calc
    u * q ^ 2 * Real.sqrt q = u * (q ^ 2 * Real.sqrt q) := by ring
    _ <= (middleLevelRoot x + 1) * (q ^ 2 * Real.sqrt q) := huScaled
    _ = middleLevelRoot x * q * (q * Real.sqrt q) + q ^ 2 * Real.sqrt q := by ring
    _ <= middleLevelRoot x * q * Real.sqrt x + q ^ 2 * Real.sqrt x :=
      add_le_add hfirst hsecond
    _ = x ^ (5 / 6 : Real) * q + Real.sqrt x * q ^ 2 := by
      rw [show middleLevelRoot x * q * Real.sqrt x =
        (middleLevelRoot x * Real.sqrt x) * q by ring,
        middleLevelRoot_mul_sqrt hxpos]
      ring
private theorem middleLevelInverseTerm_le {x q u : Real}
    (hx : 1 <= x) (hq : 1 <= q) (hrootU : middleLevelRoot x <= u) :
    x * q / Real.sqrt u <= x ^ (5 / 6 : Real) * q := by
  have hx0 : 0 <= x := by linarith
  have hxpos : 0 < x := by linarith
  have hq0 : 0 <= q := by linarith
  have huPos : 0 < u := (middleLevelRoot_pos hxpos).trans_le hrootU
  have hsqrtUPos : 0 < Real.sqrt u := Real.sqrt_pos.2 huPos
  have hden : x ^ (1 / 6 : Real) <= Real.sqrt u := by
    rw [← sqrt_middleLevelRoot hx0]
    exact Real.sqrt_le_sqrt hrootU
  have hproduct : x <= x ^ (5 / 6 : Real) * Real.sqrt u := by
    calc
      x = x ^ (5 / 6 : Real) * x ^ (1 / 6 : Real) := by
        rw [← Real.rpow_add hxpos]
        norm_num
      _ <= x ^ (5 / 6 : Real) * Real.sqrt u :=
        mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hx0 _)
  have hquotient : x / Real.sqrt u <= x ^ (5 / 6 : Real) :=
    (div_le_iff₀ hsqrtUPos).mpr hproduct
  calc
    x * q / Real.sqrt u = (x / Real.sqrt u) * q := by ring
    _ <= x ^ (5 / 6 : Real) * q :=
      mul_le_mul_of_nonneg_right hquotient hq0
private theorem middleLevelForwardTerm_le {x q u : Real}
    (hx : 1 <= x) (hq : 1 <= q) (hu : u <= middleLevelRoot x + 1) :
    u * Real.sqrt x * q <=
      x ^ (5 / 6 : Real) * q + Real.sqrt x * q ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hq0 : 0 <= q := by linarith
  have huScaled := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (Real.sqrt_nonneg x) hq0)
  have hqSq : q <= q ^ 2 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
  have hsqrtScaled := mul_le_mul_of_nonneg_left hqSq (Real.sqrt_nonneg x)
  calc
    u * Real.sqrt x * q = u * (Real.sqrt x * q) := by ring
    _ <= (middleLevelRoot x + 1) * (Real.sqrt x * q) := huScaled
    _ = (middleLevelRoot x * Real.sqrt x) * q + Real.sqrt x * q := by ring
    _ <= (middleLevelRoot x * Real.sqrt x) * q + Real.sqrt x * q ^ 2 := by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_left hsqrtScaled (middleLevelRoot x * Real.sqrt x * q)
    _ = x ^ (5 / 6 : Real) * q + Real.sqrt x * q ^ 2 := by
      rw [middleLevelRoot_mul_sqrt hxpos]
private theorem middleLevelShortTerm_le {x q u : Real}
    (hx : 1 <= x) (hq : 1 <= q) (hqCubeX : q ^ 3 <= x)
    (hu : u <= middleLevelRoot x + 1) :
    u * q ^ 2 <= x + Real.sqrt x * q ^ 2 := by
  have hx0 : 0 <= x := by linarith
  have hq0 : 0 <= q := by linarith
  have hroot0 : 0 <= middleLevelRoot x := middleLevelRoot_nonneg hx0
  have hqRoot := le_middleLevelRoot_of_cube_le hx0 hq0 hqCubeX
  have hqSq := pow_le_pow_left₀ hq0 hqRoot 2
  have hrootScaled := mul_le_mul_of_nonneg_left hqSq hroot0
  have hrootTerm : middleLevelRoot x * q ^ 2 <= x := by
    calc
      middleLevelRoot x * q ^ 2 <=
          middleLevelRoot x * middleLevelRoot x ^ 2 := hrootScaled
      _ = middleLevelRoot x ^ 3 := by ring
      _ = x := middleLevelRoot_cube hx0
  have hsqrtOne : 1 <= Real.sqrt x := by
    have hsqrt := Real.sqrt_le_sqrt hx
    simpa using hsqrt
  have hlast := mul_le_mul_of_nonneg_right hsqrtOne (sq_nonneg q)
  have huScaled := mul_le_mul_of_nonneg_right hu (sq_nonneg q)
  calc
    u * q ^ 2 <= (middleLevelRoot x + 1) * q ^ 2 := huScaled
    _ = middleLevelRoot x * q ^ 2 + q ^ 2 := by ring
    _ <= x + Real.sqrt x * q ^ 2 := add_le_add hrootTerm (by simpa using hlast)
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
private theorem middleLevelCutoff_one_le (X : Nat) (hX : 2 <= X) :
    1 <= middleLevelCutoff X := by
  apply Nat.one_le_ceil_iff.mpr
  apply middleLevelRoot_pos
  exact_mod_cast (show 0 < X by omega)
private theorem middleLevelRoot_le_cutoff (X : Nat) :
    middleLevelRoot (X : Real) <= (middleLevelCutoff X : Real) := by
  exact Nat.le_ceil _
private theorem middleLevelCutoff_lt_root_add_one (X : Nat) :
    (middleLevelCutoff X : Real) < middleLevelRoot (X : Real) + 1 := by
  exact Nat.ceil_lt_add_one (middleLevelRoot_nonneg (by positivity))
private theorem middleLevelCutoff_le (X : Nat) (hX : 2 <= X) :
    middleLevelCutoff X <= X := by
  apply Nat.ceil_le.mpr
  apply middleLevelRoot_le_self
  exact_mod_cast (show 1 <= X by omega)
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
private theorem upperLevelXSqrtQ_le {x q : Real}
    (hx : 1 <= x) (hq : 1 <= q) (hxCube : x <= q ^ 3) :
    x * Real.sqrt q <= x ^ (5 / 6 : Real) * q := by
  have hx0 : 0 <= x := by linarith
  have hxpos : 0 < x := by linarith
  have hq0 : 0 <= q := by linarith
  have hsixth := upperLevelSixth_le_sqrt hx0 hq0 hxCube
  have hscaled := mul_le_mul_of_nonneg_right hsixth (Real.sqrt_nonneg q)
  have hroot : x ^ (1 / 6 : Real) * Real.sqrt q <= q := by
    nlinarith [Real.sq_sqrt hq0]
  have hfactor : x = x ^ (5 / 6 : Real) * x ^ (1 / 6 : Real) := by
    rw [← Real.rpow_add hxpos]
    norm_num
  calc
    x * Real.sqrt q =
        (x ^ (5 / 6 : Real) * x ^ (1 / 6 : Real)) * Real.sqrt q :=
      congrArg (fun t : Real => t * Real.sqrt q) hfactor
    _ = x ^ (5 / 6 : Real) * (x ^ (1 / 6 : Real) * Real.sqrt q) := by ring
    _ <= x ^ (5 / 6 : Real) * q :=
      mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hx0 _)
private theorem upperLevelRatioSqrtTerm_eq {x q : Real}
    (hx : 0 < x) (hq : Ne q 0) :
    upperLevelRatio x q * Real.sqrt x * q =
      x ^ (5 / 6 : Real) * (x ^ (2 / 3 : Real) / q) := by
  have hpowers :
      x ^ (5 / 6 : Real) * x ^ (2 / 3 : Real) = x * Real.sqrt x := by
    rw [← Real.rpow_add hx]
    rw [show (5 / 6 : Real) + 2 / 3 = 1 + 1 / 2 by norm_num,
      Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [upperLevelRatio]
  field_simp
  nlinarith
private theorem upperLevelSmallTerm_le {x q u : Real}
    (hx : 1 <= x) (hq : 1 <= q) (hqSqX : q ^ 2 <= x) (hxCube : x <= q ^ 3)
    (hu : u <= upperLevelRatio x q + 1) :
    u * q ^ 2 * Real.sqrt q <=
      x ^ (5 / 6 : Real) * q + Real.sqrt x * q ^ 2 := by
  have hx0 : 0 <= x := by linarith
  have hq0 : 0 <= q := by linarith
  have hqne : Ne q 0 := by linarith
  have hqSq : q <= q ^ 2 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
  have hqX : q <= x := hqSq.trans hqSqX
  have hsqrt := Real.sqrt_le_sqrt hqX
  have huScaled := mul_le_mul_of_nonneg_right hu
    (show 0 <= q ^ 2 * Real.sqrt q by positivity)
  have hfirst := upperLevelXSqrtQ_le hx hq hxCube
  have hsecond := mul_le_mul_of_nonneg_left hsqrt (sq_nonneg q)
  calc
    u * q ^ 2 * Real.sqrt q = u * (q ^ 2 * Real.sqrt q) := by ring
    _ <= (upperLevelRatio x q + 1) * (q ^ 2 * Real.sqrt q) := huScaled
    _ = upperLevelRatio x q * q ^ 2 * Real.sqrt q + q ^ 2 * Real.sqrt q := by ring
    _ = x * Real.sqrt q + q ^ 2 * Real.sqrt q := by
      rw [upperLevelRatio_mul_sq hqne]
    _ <= x ^ (5 / 6 : Real) * q + q ^ 2 * Real.sqrt x :=
      add_le_add hfirst hsecond
    _ = x ^ (5 / 6 : Real) * q + Real.sqrt x * q ^ 2 := by ring
private theorem upperLevelInverseTerm_le {x q u : Real}
    (hx : 1 <= x) (hq : 1 <= q) (hRatioU : upperLevelRatio x q <= u) :
    x * q / Real.sqrt u <= Real.sqrt x * q ^ 2 := by
  have hx0 : 0 <= x := by linarith
  have hxpos : 0 < x := by linarith
  have hq0 : 0 <= q := by linarith
  have hqpos : 0 < q := by linarith
  have huPos : 0 < u := (upperLevelRatio_pos hxpos hqpos).trans_le hRatioU
  have hsqrtUPos : 0 < Real.sqrt u := Real.sqrt_pos.2 huPos
  have hden : Real.sqrt x / q <= Real.sqrt u := by
    rw [← sqrt_upperLevelRatio hx0 hq0]
    exact Real.sqrt_le_sqrt hRatioU
  have hproduct : x * q <= Real.sqrt x * q ^ 2 * Real.sqrt u := by
    calc
      x * q = Real.sqrt x * q ^ 2 * (Real.sqrt x / q) := by
        field_simp
        nlinarith [Real.sq_sqrt hx0]
      _ <= Real.sqrt x * q ^ 2 * Real.sqrt u :=
        mul_le_mul_of_nonneg_left hden (by positivity)
  exact (div_le_iff₀ hsqrtUPos).mpr hproduct
private theorem upperLevelForwardTerm_le {x q u : Real}
    (hx : 1 <= x) (hq : 1 <= q) (hxCube : x <= q ^ 3)
    (hu : u <= upperLevelRatio x q + 1) :
    u * Real.sqrt x * q <=
      x ^ (5 / 6 : Real) * q + Real.sqrt x * q ^ 2 := by
  have hx0 : 0 <= x := by linarith
  have hxpos : 0 < x := by linarith
  have hq0 : 0 <= q := by linarith
  have hqpos : 0 < q := by linarith
  have htwoThird := upperLevelTwoThird_le_sq hx0 hq0 hxCube
  have hquotient : x ^ (2 / 3 : Real) / q <= q :=
    (div_le_iff₀ hqpos).mpr (by simpa [pow_two] using htwoThird)
  have hfirst := mul_le_mul_of_nonneg_left hquotient
    (Real.rpow_nonneg hx0 (5 / 6 : Real))
  have hqSq : q <= q ^ 2 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
  have hsecond := mul_le_mul_of_nonneg_left hqSq (Real.sqrt_nonneg x)
  have huScaled := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (Real.sqrt_nonneg x) hq0)
  calc
    u * Real.sqrt x * q = u * (Real.sqrt x * q) := by ring
    _ <= (upperLevelRatio x q + 1) * (Real.sqrt x * q) := huScaled
    _ = upperLevelRatio x q * Real.sqrt x * q + Real.sqrt x * q := by ring
    _ = x ^ (5 / 6 : Real) * (x ^ (2 / 3 : Real) / q) +
        Real.sqrt x * q := by rw [upperLevelRatioSqrtTerm_eq hxpos (ne_of_gt hqpos)]
    _ <= x ^ (5 / 6 : Real) * q + Real.sqrt x * q ^ 2 :=
      add_le_add hfirst hsecond
private theorem upperLevelShortTerm_le {x q u : Real}
    (hx : 1 <= x) (hq : 1 <= q) (hu : u <= upperLevelRatio x q + 1) :
    u * q ^ 2 <= x + Real.sqrt x * q ^ 2 := by
  have hq0 : 0 <= q := by linarith
  have hqne : Ne q 0 := by linarith
  have hsqrtOne : 1 <= Real.sqrt x := by
    have hsqrt := Real.sqrt_le_sqrt hx
    simpa using hsqrt
  have hlast := mul_le_mul_of_nonneg_right hsqrtOne (sq_nonneg q)
  have huScaled := mul_le_mul_of_nonneg_right hu (sq_nonneg q)
  calc
    u * q ^ 2 <= (upperLevelRatio x q + 1) * q ^ 2 := huScaled
    _ = x + q ^ 2 := by rw [add_mul, upperLevelRatio_mul_sq hqne, one_mul]
    _ <= x + Real.sqrt x * q ^ 2 := by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_left (by simpa using hlast) x
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
private theorem upperLevelCutoff_one_le (X Q : Nat) (hX : 2 <= X) (hQ : 1 <= Q) :
    1 <= upperLevelCutoff X Q := by
  apply Nat.one_le_ceil_iff.mpr
  apply upperLevelRatio_pos
  · exact_mod_cast (show 0 < X by omega)
  · exact_mod_cast (show 0 < Q by omega)
private theorem upperLevelRatio_le_cutoff (X Q : Nat) :
    upperLevelRatio (X : Real) (Q : Real) <= (upperLevelCutoff X Q : Real) := by
  exact Nat.le_ceil _
private theorem upperLevelCutoff_lt_ratio_add_one (X Q : Nat) :
    (upperLevelCutoff X Q : Real) <
      upperLevelRatio (X : Real) (Q : Real) + 1 := by
  exact Nat.ceil_lt_add_one (upperLevelRatio_nonneg (by positivity))
private theorem upperLevelCutoff_le (X Q : Nat) (hQ : 1 <= Q) :
    upperLevelCutoff X Q <= X := by
  apply Nat.ceil_le.mpr
  apply upperLevelRatio_le_self
  · positivity
  · exact_mod_cast hQ
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
private theorem vaughanMean_le_of_cutoff_bounds
    (u X Q : Nat) (hu : 1 <= u) (huX : u <= X) (hX : 2 <= X) (hQ : 1 <= Q)
    (hsmall : (u : Real) * (Q : Real) ^ 2 * Real.sqrt (Q : Real) <=
      vaughanSourceScale X Q)
    (hinverse : (X : Real) * (Q : Real) / Real.sqrt (u : Real) <=
      vaughanSourceScale X Q)
    (hforward : (u : Real) * Real.sqrt (X : Real) * (Q : Real) <=
      vaughanSourceScale X Q)
    (hshort : (u : Real) * (Q : Real) ^ 2 <= vaughanSourceScale X Q) :
    vaughanMean X Q <=
      200000 * vaughanSourceScale X Q * vaughanLogScale X Q ^ 3 := by
  apply (vaughanMean_le_preoptimized u X Q hu hX hQ).trans
  dsimp [typeITwoSourceCore, typeIISourceCore]
  let S : Real := vaughanSourceScale X Q
  have hS : 0 <= S := by dsimp [S, vaughanSourceScale]; positivity
  have hXscale : (X : Real) <= S := by
    dsimp [S, vaughanSourceScale]
    have hmiddle : 0 <= (X : Real) ^ (5 / 6 : Real) * (Q : Real) := by positivity
    have hlast : 0 <= Real.sqrt (X : Real) * (Q : Real) ^ 2 := by positivity
    linarith
  have hsqrtScale : Real.sqrt (X : Real) * (Q : Real) ^ 2 <= S := by
    dsimp [S, vaughanSourceScale]
    have hfirst : 0 <= (X : Real) := by positivity
    have hmiddle : 0 <= (X : Real) ^ (5 / 6 : Real) * (Q : Real) := by positivity
    linarith
  have hsmall' : (u : Real) * (Q : Real) ^ 2 * Real.sqrt (Q : Real) <= S := by
    exact hsmall
  have hinverse' : (X : Real) * (Q : Real) / Real.sqrt (u : Real) <= S := by
    exact hinverse
  have hforward' : (u : Real) * Real.sqrt (X : Real) * (Q : Real) <= S := by
    exact hforward
  have hshort' : (u : Real) * (Q : Real) ^ 2 <= S := by exact hshort
  have habsorb := absorb_vaughan_terms
    (x := (X : Real))
    (a := (u : Real) * (Q : Real) ^ 2 * Real.sqrt (Q : Real))
    (b := (X : Real) * (Q : Real) / Real.sqrt (u : Real))
    (c := (u : Real) * Real.sqrt (X : Real) * (Q : Real))
    (d := Real.sqrt (X : Real) * (Q : Real) ^ 2)
    (short := (u : Real) * (Q : Real) ^ 2)
    (logX := Real.log (X : Real))
    (logXOne := Real.log ((X + 1 : Nat) : Real))
    (logTwoQ := Real.log (2 * (Q : Real)))
    (logu := Real.log (u : Real))
    (loguOne := Real.log ((u + 1 : Nat) : Real))
    (L := vaughanLogScale X Q) (S := S)
    (half_le_vaughanLogScale X Q hX hQ)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (Real.log_natCast_nonneg X) (Real.log_natCast_nonneg (X + 1))
    (by apply Real.log_nonneg; nlinarith [show (1 : Real) <= (Q : Real) by exact_mod_cast hQ])
    (Real.log_natCast_nonneg u) (Real.log_natCast_nonneg (u + 1)) hS
    hXscale hsmall' hinverse' hforward' hsqrtScale hshort'
    (log_X_le_vaughanLogScale X Q hX hQ)
    (log_X_add_one_le_two_vaughanLogScale X Q hX hQ)
    (log_twoQ_le_vaughanLogScale X Q hX hQ)
    (log_u_le_vaughanLogScale u X Q hu huX hX hQ)
    (log_u_add_one_le_two_vaughanLogScale u X Q huX hX hQ)
  dsimp [S] at habsorb
  simpa only [mul_assoc, mul_comm, mul_left_comm] using habsorb
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
private theorem vaughanMean_le_middleLevel
    (X Q : Nat) (hX : 2 <= X) (hQ : 1 <= Q) (hqCubeX : Q ^ 3 <= X) :
    vaughanMean X Q <=
      200000 * vaughanSourceScale X Q * vaughanLogScale X Q ^ 3 := by
  let u := middleLevelCutoff X
  have hxReal : (1 : Real) <= (X : Real) := by exact_mod_cast (show 1 <= X by omega)
  have hqReal : (1 : Real) <= (Q : Real) := by exact_mod_cast hQ
  have hqCubeXReal : (Q : Real) ^ 3 <= (X : Real) := by exact_mod_cast hqCubeX
  have hrootU : middleLevelRoot (X : Real) <= (u : Real) := by
    simpa [u] using middleLevelRoot_le_cutoff X
  have huRoot : (u : Real) <= middleLevelRoot (X : Real) + 1 := by
    exact (by simpa [u] using (middleLevelCutoff_lt_root_add_one X).le)
  have hx0 : (0 : Real) <= (X : Real) := by positivity
  have hmiddle :
      0 <= (X : Real) ^ (5 / 6 : Real) * (Q : Real) := by positivity
  have hlast : 0 <= Real.sqrt (X : Real) * (Q : Real) ^ 2 := by positivity
  have hmiddleLastScale :
      (X : Real) ^ (5 / 6 : Real) * (Q : Real) +
          Real.sqrt (X : Real) * (Q : Real) ^ 2 <= vaughanSourceScale X Q := by
    dsimp [vaughanSourceScale]
    linarith
  have hmiddleScale :
      (X : Real) ^ (5 / 6 : Real) * (Q : Real) <= vaughanSourceScale X Q := by
    dsimp [vaughanSourceScale]
    linarith
  have hxLastScale :
      (X : Real) + Real.sqrt (X : Real) * (Q : Real) ^ 2 <=
        vaughanSourceScale X Q := by
    dsimp [vaughanSourceScale]
    linarith
  apply vaughanMean_le_of_cutoff_bounds u X Q
  · simpa [u] using middleLevelCutoff_one_le X hX
  · simpa [u] using middleLevelCutoff_le X hX
  · exact hX
  · exact hQ
  · exact (middleLevelSmallTerm_le hxReal hqReal hqCubeXReal huRoot).trans
      hmiddleLastScale
  · exact (middleLevelInverseTerm_le hxReal hqReal hrootU).trans hmiddleScale
  · exact (middleLevelForwardTerm_le hxReal hqReal huRoot).trans hmiddleLastScale
  · exact (middleLevelShortTerm_le hxReal hqReal hqCubeXReal huRoot).trans hxLastScale
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
private theorem vaughanMean_le_smallLevel
    (X Q : Nat) (hX : 2 <= X) (hQ : 1 <= Q) (hqSixthX : Q ^ 6 <= X) :
    vaughanMean X Q <=
      200000 * vaughanSourceScale X Q * vaughanLogScale X Q ^ 3 := by
  let u := smallLevelCutoff Q
  have hqReal : (1 : Real) <= (Q : Real) := by exact_mod_cast hQ
  have hx0 : (0 : Real) <= (X : Real) := by positivity
  have hqSixthXReal : (Q : Real) ^ 6 <= (X : Real) := by exact_mod_cast hqSixthX
  have hxScale : (X : Real) <= vaughanSourceScale X Q := by
    dsimp [vaughanSourceScale]
    have hmiddle : 0 <= (X : Real) ^ (5 / 6 : Real) * (Q : Real) := by positivity
    have hlast : 0 <= Real.sqrt (X : Real) * (Q : Real) ^ 2 := by positivity
    linarith
  apply vaughanMean_le_of_cutoff_bounds u X Q
  · exact smallLevelCutoff_one_le Q hQ
  · exact smallLevelCutoff_le X Q hQ hqSixthX
  · exact hX
  · exact hQ
  · simpa [u, smallLevelCutoff, Nat.cast_pow] using
      (smallLevelSmallTerm_le hqReal hqSixthXReal).trans hxScale
  · calc
      (X : Real) * (Q : Real) / Real.sqrt (u : Real) = (X : Real) := by
        simpa [u, smallLevelCutoff, Nat.cast_pow] using
          (smallLevelInverseTerm_eq (x := (X : Real)) (q := (Q : Real)) hqReal)
      _ <= vaughanSourceScale X Q := hxScale
  · simpa [u, smallLevelCutoff, Nat.cast_pow] using
      (smallLevelForwardTerm_le hx0 hqReal hqSixthXReal).trans hxScale
  · simpa [u, smallLevelCutoff, Nat.cast_pow] using
      (smallLevelShortTerm_le hqReal hqSixthXReal).trans hxScale
end BombieriVinogradov.VaughanMeanValue
end
end

section
set_option autoImplicit false
noncomputable section
namespace BombieriVinogradov.VaughanMeanValue
private theorem vaughanMean_le_upperLevel
    (X Q : Nat) (hX : 2 <= X) (hQ : 1 <= Q)
    (hqSqX : Q ^ 2 <= X) (hxCube : X <= Q ^ 3) :
    vaughanMean X Q <=
      200000 * vaughanSourceScale X Q * vaughanLogScale X Q ^ 3 := by
  let u := upperLevelCutoff X Q
  have hxReal : (1 : Real) <= (X : Real) := by exact_mod_cast (show 1 <= X by omega)
  have hqReal : (1 : Real) <= (Q : Real) := by exact_mod_cast hQ
  have hqSqXReal : (Q : Real) ^ 2 <= (X : Real) := by exact_mod_cast hqSqX
  have hxCubeReal : (X : Real) <= (Q : Real) ^ 3 := by exact_mod_cast hxCube
  have hratioU : upperLevelRatio (X : Real) (Q : Real) <= (u : Real) := by
    simpa [u] using upperLevelRatio_le_cutoff X Q
  have huRatio : (u : Real) <= upperLevelRatio (X : Real) (Q : Real) + 1 := by
    exact (by simpa [u] using (upperLevelCutoff_lt_ratio_add_one X Q).le)
  have hx0 : (0 : Real) <= (X : Real) := by positivity
  have hmiddle :
      0 <= (X : Real) ^ (5 / 6 : Real) * (Q : Real) := by positivity
  have hlast : 0 <= Real.sqrt (X : Real) * (Q : Real) ^ 2 := by positivity
  have hmiddleLastScale :
      (X : Real) ^ (5 / 6 : Real) * (Q : Real) +
          Real.sqrt (X : Real) * (Q : Real) ^ 2 <= vaughanSourceScale X Q := by
    dsimp [vaughanSourceScale]
    linarith
  have hlastScale :
      Real.sqrt (X : Real) * (Q : Real) ^ 2 <= vaughanSourceScale X Q := by
    dsimp [vaughanSourceScale]
    linarith
  have hxLastScale :
      (X : Real) + Real.sqrt (X : Real) * (Q : Real) ^ 2 <=
        vaughanSourceScale X Q := by
    dsimp [vaughanSourceScale]
    linarith
  apply vaughanMean_le_of_cutoff_bounds u X Q
  · simpa [u] using upperLevelCutoff_one_le X Q hX hQ
  · simpa [u] using upperLevelCutoff_le X Q hQ
  · exact hX
  · exact hQ
  · exact (upperLevelSmallTerm_le hxReal hqReal hqSqXReal hxCubeReal huRatio).trans
      hmiddleLastScale
  · exact (upperLevelInverseTerm_le hxReal hqReal hratioU).trans hlastScale
  · exact (upperLevelForwardTerm_le hxReal hqReal hxCubeReal huRatio).trans
      hmiddleLastScale
  · exact (upperLevelShortTerm_le hxReal hqReal huRatio).trans hxLastScale
end BombieriVinogradov.VaughanMeanValue
end
end

set_option autoImplicit false
open BombieriVinogradov
open BombieriVinogradov.VaughanMeanValue

theorem _root_.P2MRelease.sol_BombieriVinogradov_VaughanMeanValue_vaughanMean_le_sourceScale_nat
    (X Q : Nat) (hX : 2 <= X) (hQ : 1 <= Q) :
    vaughanMean X Q <=
      200000 * vaughanSourceScale X Q * vaughanLogScale X Q ^ 3 := by
  by_cases hOuter : X <= Q ^ 2
  · have hbound := vaughanMean_le_outerRange X Q hX hQ hOuter
    have hS : 0 <= vaughanSourceScale X Q := by
      dsimp [vaughanSourceScale]
      positivity
    have hL : 0 <= vaughanLogScale X Q :=
      (by norm_num : (0 : Real) <= 1 / 2).trans
        (half_le_vaughanLogScale X Q hX hQ)
    have hproduct : 0 <= vaughanSourceScale X Q * vaughanLogScale X Q ^ 3 :=
      mul_nonneg hS (pow_nonneg hL 3)
    have hconstants := mul_le_mul_of_nonneg_right
      (by norm_num : (6480 : Real) <= 200000) hproduct
    exact hbound.trans (by simpa [mul_assoc] using hconstants)
  · have hInner : Q ^ 2 <= X := by omega
    by_cases hSmall : Q ^ 6 <= X
    · exact vaughanMean_le_smallLevel X Q hX hQ hSmall
    · by_cases hMiddle : Q ^ 3 <= X
      · exact vaughanMean_le_middleLevel X Q hX hQ hMiddle
      · have hUpper : X <= Q ^ 3 := by omega
        exact vaughanMean_le_upperLevel X Q hX hQ hInner hUpper
