/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.sigma11_finiteSourceLayer_lemma8_7`, Prove2Me theorem 9b397c13-07db-56b8-824d-72a07355b582
  https://prove2.me/theorems/9b397c13-07db-56b8-824d-72a07355b582
Submission 732f1898-8b41-4eac-8331-03844da2fd55 by bm,
  submitted 2026-12-23 07:36 UTC, accepted 2026-12-23 07:39 UTC.
Statement by bm, published 2026-12-23 07:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_sigma11_finiteSourceLayer_lemma8_7`;
  79 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteAbel
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinu_420f5f6f209f
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteSourceLayerLemma86
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma87DimensionOne
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma87Finite_5132f965aef2
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiMainRatioBound
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic
import Mathlib.Tactic.Linarith

section
open MeasureTheory Set
open scoped Interval
namespace MathlibNt.SieveTheory.SuzukiMainTermNormalization
/-- Derivative used in Suzuki's change of variables `t = log D / log x`. -/
private theorem hasDerivAt_log_div_log {D x : ℝ} (hx : x ≠ 0) (hlogx : Real.log x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log D / Real.log y)
      (- Real.log D / (x * (Real.log x) ^ 2)) x := by
  convert ((hasDerivAt_const x (Real.log D)).div
    (Real.hasDerivAt_log hx) hlogx) using 1 <;> try rfl
  ring
/-- Exact change of variables behind the dimension-one main term.  This is the
ordinary-integral form of the Stieltjes term `-∫ H(log D/log x) d(log z/log x)`.
The orientation is important: `x : w → z` corresponds to `t : σ → s`. -/
private theorem stieltjesMainTerm_changeOfVariables
    {D w z s σ : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hH : Continuous H) :
    (∫ x in w..z,
      H (Real.log D / Real.log x) *
        (Real.log z / (x * (Real.log x) ^ 2))) =
      (1 / s) * ∫ t in s..σ, H t := by
  have hσ : 0 < σ := hs.trans_le hsσ
  have hD0 : 0 < D := lt_trans (by norm_num) hD
  have hlogD : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
  have hzpos : 0 < z := by rw [hz]; positivity
  have hwpos : 0 < w := by rw [hw]; positivity
  have hlogz : Real.log z = Real.log D / s := by
    rw [hz, Real.log_rpow hD0]
    ring
  have hlogw : Real.log w = Real.log D / σ := by
    rw [hw, Real.log_rpow hD0]
    ring
  have hz1 : 1 < z := by
    rw [hz]
    exact Real.one_lt_rpow hD (by positivity)
  have hw1 : 1 < w := by
    rw [hw]
    exact Real.one_lt_rpow hD (by positivity)
  have hwz : w ≤ z := by
    rw [hw, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le
      (one_div_le_one_div_of_le hs hsσ)
  let f : ℝ → ℝ := fun x => Real.log D / Real.log x
  let f' : ℝ → ℝ := fun x => - Real.log D / (x * (Real.log x) ^ 2)
  have hf : ∀ x ∈ [[w, z]], HasDerivAt f (f' x) x := by
    intro x hx
    have hxIcc : x ∈ Icc w z := by simpa [uIcc_of_le hwz] using hx
    have hx1 : 1 < x := hw1.trans_le hxIcc.1
    exact hasDerivAt_log_div_log (ne_of_gt (lt_trans (by norm_num) hx1))
      (ne_of_gt (Real.log_pos hx1))
  have hf' : ContinuousOn f' [[w, z]] := by
    intro x hx
    have hxIcc : x ∈ Icc w z := by simpa [uIcc_of_le hwz] using hx
    have hx1 : 1 < x := hw1.trans_le hxIcc.1
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans (by norm_num) hx1)
    have hlogx : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
    apply ContinuousAt.continuousWithinAt
    dsimp [f']
    exact continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log hx0).pow 2))
      (mul_ne_zero hx0 (pow_ne_zero 2 hlogx))
  have hsubst := intervalIntegral.integral_comp_mul_deriv hf hf' hH
  have hfw : f w = σ := by
    dsimp [f]
    rw [hlogw]
    field_simp
  have hfz : f z = s := by
    dsimp [f]
    rw [hlogz]
    field_simp
  rw [hfw, hfz] at hsubst
  calc
    (∫ x in w..z,
        H (Real.log D / Real.log x) *
          (Real.log z / (x * (Real.log x) ^ 2))) =
        (-1 / s) * ∫ x in w..z, (H ∘ f) x * f' x := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x hx
          dsimp [f, f']
          rw [hlogz]
          field_simp
    _ = (-1 / s) * ∫ t in σ..s, H t := by rw [hsubst]
    _ = (1 / s) * ∫ t in s..σ, H t := by
      rw [intervalIntegral.integral_symm]
      ring
end MathlibNt.SieveTheory.SuzukiMainTermNormalization
end

section
open Set
namespace MathlibNt.SieveTheory.SuzukiPowerCoordinates
/-- Logarithm of the upper power-coordinate endpoint. -/
private theorem log_upper_endpoint
    {D s z : ℝ} (hD : 1 < D) (_hs : 0 < s)
    (hz : z = D ^ (1 / s)) :
    Real.log z = Real.log D / s := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  rw [hz, Real.log_rpow hD0]
  ring
/-- Logarithm of the lower power-coordinate endpoint. -/
private theorem log_lower_endpoint
    {D σ w : ℝ} (hD : 1 < D) (_hσ : 0 < σ)
    (hw : w = D ^ (1 / σ)) :
    Real.log w = Real.log D / σ := by
  exact log_upper_endpoint hD _hσ hw
/-- The power-coordinate endpoints satisfy `1 < w ≤ z`. -/
private theorem endpoints_order
    {D s σ w z : ℝ} (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ)) :
    1 < w ∧ w ≤ z := by
  have hσ : 0 < σ := hs.trans_le hsσ
  constructor
  · rw [hw]
    exact Real.one_lt_rpow hD (by positivity)
  · rw [hw, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le
      (one_div_le_one_div_of_le hs hsσ)
/-- Every point between the power-coordinate endpoints maps back into `[s, σ]`
under Suzuki's coordinate `x ↦ log D / log x`. -/
private theorem log_div_log_mem_Icc
    {D s σ w z x : ℝ} (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hx : x ∈ Set.Icc w z) :
    Real.log D / Real.log x ∈ Set.Icc s σ := by
  have hσ : 0 < σ := hs.trans_le hsσ
  have hord := endpoints_order hD hs hsσ hz hw
  have hx1 : 1 < x := hord.1.trans_le hx.1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogw : Real.log w = Real.log D / σ :=
    log_lower_endpoint hD hσ hw
  have hlogz : Real.log z = Real.log D / s :=
    log_upper_endpoint hD hs hz
  have hlogwx : Real.log w ≤ Real.log x :=
    Real.strictMonoOn_log.monotoneOn
      (zero_lt_one.trans hord.1) (zero_lt_one.trans hx1) hx.1
  have hlogxz : Real.log x ≤ Real.log z :=
    Real.strictMonoOn_log.monotoneOn
      (zero_lt_one.trans hx1)
      (zero_lt_one.trans (lt_of_lt_of_le hord.1 hord.2)) hx.2
  constructor
  · rw [le_div_iff₀ hlogx]
    rw [hlogz] at hlogxz
    simpa [mul_comm] using (le_div_iff₀ hs).mp hlogxz
  · rw [div_le_iff₀ hlogx]
    rw [hlogw] at hlogwx
    simpa [mul_comm] using (div_le_iff₀ hσ).mp hlogwx
/-- Suzuki's coordinate takes the upper endpoint `z` to `s`. -/
private theorem coordinate_at_upper
    {D s z : ℝ} (hD : 1 < D) (hs : 0 < s)
    (hz : z = D ^ (1 / s)) :
    Real.log D / Real.log z = s := by
  rw [log_upper_endpoint hD hs hz]
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hlogD0 : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
  field_simp
/-- Suzuki's coordinate takes the lower endpoint `w` to `σ`. -/
private theorem coordinate_at_lower
    {D σ w : ℝ} (hD : 1 < D) (hσ : 0 < σ)
    (hw : w = D ^ (1 / σ)) :
    Real.log D / Real.log w = σ := by
  exact coordinate_at_upper hD hσ hw
end MathlibNt.SieveTheory.SuzukiPowerCoordinates
end

section
namespace MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators
/-- Exact finite-node Abel identity.  It is intentionally stated for the list
`w :: interior ++ [z]`, so the two boundary values remain exactly `g w` and
`g z`, even when `w,z : ℝ` are not integers. -/
private theorem finiteNodeAbel {α A : Type*} [CommRing A]
    (R g : α → A) (w z : α) (interior : List α) :
    finiteNodeAtomSum R g (w :: interior ++ [z]) =
      R w * g w - R z * g z +
        finiteNodeVariationSum R g (w :: interior ++ [z]) := by
  induction interior generalizing w with
  | nil =>
      simp [finiteNodeAtomSum, finiteNodeVariationSum]
      ring
  | cons x xs ih =>
      simp only [List.cons_append]
      rw [finiteNodeAtomSum, finiteNodeVariationSum]
      have htail := ih x
      simp only [List.cons_append] at htail
      rw [htail]
      ring
/-- The atom sum is exactly the finite Stieltjes sum, up to the harmless
commutation of the two factors in each summand. -/
private theorem finiteNodeStieltjesSum_eq_atomSum {α A : Type*} [CommRing A]
    (F g : α → A) (nodes : List α) :
    finiteNodeStieltjesSum F g nodes = finiteNodeAtomSum F g nodes := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [finiteNodeStieltjesSum, finiteNodeAtomSum, ih]
          ring
/-- Variation is additive in the coefficient function. -/
private theorem finiteNodeVariationSum_add {α A : Type*} [CommRing A]
    (F E g : α → A) (nodes : List α) :
    finiteNodeVariationSum (fun x => F x + E x) g nodes =
      finiteNodeVariationSum F g nodes + finiteNodeVariationSum E g nodes := by
  induction nodes with
  | nil => simp [finiteNodeVariationSum]
  | cons x xs ih =>
      cases xs with
      | nil => simp [finiteNodeVariationSum]
      | cons y ys =>
          rw [finiteNodeVariationSum, finiteNodeVariationSum,
            finiteNodeVariationSum, ih]
          ring
/-- Boundary plus variation of the main ratio telescopes exactly to its finite
Stieltjes sum.  This is unconditional finite algebra. -/
private theorem finiteNodeMainRatio_boundary_variation
    (w u z : ℝ) (interior : List ℝ) (g : ℝ → ℝ) :
    finiteNodeLogRatio z w * g w - finiteNodeLogRatio z u * g u +
        finiteNodeVariationSum (finiteNodeLogRatio z) g
          (w :: interior ++ [u]) =
      finiteNodeMainRatioSum z g (w :: interior ++ [u]) := by
  rw [finiteNodeMainRatioSum, finiteNodeStieltjesSum_eq_atomSum,
    finiteNodeAbel]
/-- Exact finite-node split for `R(x) = log z / log x + E(x)`.

The main boundary and variation terms have been telescoped into the finite
Stieltjes sum.  Every error contribution is retained explicitly as two endpoint
terms plus the finite variation of `g`; there are no analytic assumptions. -/
private theorem finiteNodeAbel_mainRatio_errorVariation
    (R E g : ℝ → ℝ) (w u z : ℝ) (interior : List ℝ)
    (hR : ∀ x, R x = finiteNodeLogRatio z x + E x) :
    finiteNodeAtomSum R g (w :: interior ++ [u]) =
      finiteNodeMainRatioSum z g (w :: interior ++ [u]) +
        (E w * g w - E u * g u +
          finiteNodeVariationSum E g (w :: interior ++ [u])) := by
  let M : ℝ → ℝ := finiteNodeLogRatio z
  have hfun : R = fun x => M x + E x := by
    funext x
    exact hR x
  calc
    finiteNodeAtomSum R g (w :: interior ++ [u]) =
        R w * g w - R u * g u +
          finiteNodeVariationSum R g (w :: interior ++ [u]) :=
      finiteNodeAbel R g w u interior
    _ = (M w * g w - M u * g u +
          finiteNodeVariationSum M g (w :: interior ++ [u])) +
        (E w * g w - E u * g u +
          finiteNodeVariationSum E g (w :: interior ++ [u])) := by
      rw [hfun, finiteNodeVariationSum_add]
      ring
    _ = finiteNodeMainRatioSum z g (w :: interior ++ [u]) +
        (E w * g w - E u * g u +
          finiteNodeVariationSum E g (w :: interior ++ [u])) := by
      rw [finiteNodeMainRatio_boundary_variation]
private theorem finiteNodeVariationSum_mono_of_pairwise
    {α : Type*} (E B g : α → ℝ) (nodes : List α)
    (h : nodes.Pairwise (fun x y => E y * (g y - g x) ≤ B y * (g y - g x))) :
    finiteNodeVariationSum E g nodes ≤ finiteNodeVariationSum B g nodes := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [finiteNodeVariationSum, finiteNodeVariationSum]
          exact add_le_add ((List.pairwise_cons.mp h).1 y (by simp))
            (ih (List.pairwise_cons.mp h).2)
private theorem finiteNodeVariationSum_smul_left
    {α : Type*} (C : ℝ) (B g : α → ℝ) (nodes : List α) :
    finiteNodeVariationSum (fun x => C * B x) g nodes =
      C * finiteNodeVariationSum B g nodes := by
  induction nodes with
  | nil => simp [finiteNodeVariationSum]
  | cons x xs ih =>
      cases xs with
      | nil => simp [finiteNodeVariationSum]
      | cons y ys =>
          rw [finiteNodeVariationSum, finiteNodeVariationSum, ih]
          ring
private theorem finiteNodeAtomSum_le_telescope
    {α : Type*} (R g t : α → ℝ) (C : ℝ) (w z : α) (interior : List α)
    (h : (w :: interior ++ [z]).Pairwise
      (fun x y => (R x - R y) * g x ≤ C * (t x - t y))) :
    finiteNodeAtomSum R g (w :: interior ++ [z]) ≤ C * (t w - t z) := by
  induction interior generalizing w with
  | nil => simpa [finiteNodeAtomSum] using h
  | cons x xs ih =>
      simp only [List.cons_append] at h ⊢
      have hfirst := (List.pairwise_cons.mp h).1 x (by simp)
      have htail := ih x (List.pairwise_cons.mp h).2
      change (R w - R x) * g w + finiteNodeAtomSum R g (x :: xs ++ [z]) ≤
        C * (t w - t z)
      calc
        (R w - R x) * g w + finiteNodeAtomSum R g (x :: xs ++ [z]) ≤
            C * (t w - t x) + C * (t x - t z) := add_le_add hfirst htail
        _ = C * (t w - t z) := by ring
end MathlibNt.SieveTheory.LinearSieve
end

section
open MeasureTheory Set
open scoped Interval
namespace MathlibNt.SieveTheory.LinearSieve
private lemma deriv_M {z x : ℝ} (hx : 1 < x) :
    HasDerivAt (M z) (- dens z x) x := by
  have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx)
  have hl : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have h := (Real.hasDerivAt_log hx0).inv hl |>.const_mul (Real.log z)
  have hd : Real.log z * (-x⁻¹ / Real.log x ^ 2) =
      -(Real.log z / (x * Real.log x ^ 2)) := by
    field_simp
  exact_mod_cast h.congr_deriv hd
private lemma dens_continuousOn {z x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    ContinuousOn (dens z) (uIcc x y) := by
  rw [uIcc_of_le hxy]
  intro t ht
  have ht1 : 1 < t := hx.trans_le ht.1
  have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans ht1)
  have hlt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
  apply ContinuousAt.continuousWithinAt
  exact continuousAt_const.div
    (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
    (mul_ne_zero ht0 (pow_ne_zero 2 hlt))
private lemma M_sub_M_eq_integral {z x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    M z x - M z y = ∫ t in x..y, dens z t := by
  have hderiv : ∀ t ∈ uIcc x y, HasDerivAt (M z) (- dens z t) t := by
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact deriv_M (hx.trans_le ht.1)
  have hint : IntervalIntegrable (fun t => - dens z t) volume x y :=
    (dens_continuousOn hx hxy).neg.intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at h
  linarith
private lemma integrand_intervalIntegrable {z x y : ℝ} {g : ℝ → ℝ}
    (hx : 1 < x) (hxy : x ≤ y) (hg : MonotoneOn g (Icc x y)) :
    IntervalIntegrable (fun t => g t * dens z t) volume x y := by
  apply (show IntervalIntegrable g volume x y by
    apply MonotoneOn.intervalIntegrable
    simpa [uIcc_of_le hxy] using hg).mul_continuousOn
  exact dens_continuousOn hx hxy
private lemma local_mainRatio_le_integral {z x y : ℝ} {g : ℝ → ℝ}
    (hx : 1 < x) (hxy : x ≤ y) (hz : 1 < z)
    (hg : MonotoneOn g (Icc x y)) :
    g x * (M z x - M z y) ≤ ∫ t in x..y, g t * dens z t := by
  rw [M_sub_M_eq_integral hx hxy, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hxy
  · exact (dens_continuousOn hx hxy).const_mul (g x) |>.intervalIntegrable
  · exact integrand_intervalIntegrable hx hxy hg
  · intro t ht
    apply mul_le_mul_of_nonneg_right (hg (left_mem_Icc.mpr hxy) ht ht.1)
    exact div_nonneg (Real.log_pos hz).le
      (mul_nonneg (by linarith [hx, ht.1]) (sq_nonneg (Real.log t)))
/-- A finite left-node Stieltjes sum for `log z / log x` is bounded by the
corresponding continuous main integral.  The list includes the genuine
endpoints, and only sortedness and monotonicity are used. -/
private theorem finiteNodeMainRatioSum_le_integral
    {w z : ℝ} (g : ℝ → ℝ) (interior : List ℝ)
    (hw : 1 < w) (hwz : w ≤ z)
    (hnodes : (w :: interior ++ [z]).Pairwise (· ≤ ·))
    (hg : MonotoneOn g (Icc w z)) :
    finiteNodeMainRatioSum z g (w :: interior ++ [z]) ≤
      ∫ x in w..z, g x * (Real.log z / (x * (Real.log x) ^ 2)) := by
  change finiteNodeStieltjesSum (M z) g (w :: interior ++ [z]) ≤
    ∫ x in w..z, g x * dens z x
  have hz : 1 < z := hw.trans_le hwz
  induction interior generalizing w with
  | nil =>
      simpa [finiteNodeStieltjesSum] using
        local_mainRatio_le_integral hw hwz hz hg
  | cons x xs ih =>
      have hnodes' := hnodes
      change (w :: (x :: (xs ++ [z]))).Pairwise (· ≤ ·) at hnodes'
      rw [List.pairwise_cons] at hnodes'
      have hwx : w ≤ x := hnodes'.1 x (by simp)
      have htail : (x :: xs ++ [z]).Pairwise (· ≤ ·) := hnodes'.2
      have htail' := htail
      change (x :: (xs ++ [z])).Pairwise (· ≤ ·) at htail'
      rw [List.pairwise_cons] at htail'
      have hxz : x ≤ z := htail'.1 z (by simp)
      have hx : 1 < x := hw.trans_le hwx
      have hgwx : MonotoneOn g (Icc w x) := by
        intro a ha b hb hab
        exact hg ⟨ha.1, ha.2.trans hxz⟩ ⟨hb.1, hb.2.trans hxz⟩ hab
      have hgxz : MonotoneOn g (Icc x z) := by
        intro a ha b hb hab
        exact hg ⟨hwx.trans ha.1, ha.2⟩ ⟨hwx.trans hb.1, hb.2⟩ hab
      calc
        finiteNodeStieltjesSum (M z) g (w :: x :: xs ++ [z]) =
            g w * (M z w - M z x) +
              finiteNodeStieltjesSum (M z) g (x :: xs ++ [z]) := rfl
        _ ≤ (∫ t in w..x, g t * dens z t) +
              (∫ t in x..z, g t * dens z t) :=
          add_le_add (local_mainRatio_le_integral hw hwx hz hgwx)
            (ih hx hxz htail hgxz)
        _ = ∫ t in w..z, g t * dens z t :=
          intervalIntegral.integral_add_adjacent_intervals
            (integrand_intervalIntegrable hw hwx hgwx)
            (integrand_intervalIntegrable hx hxz hgxz)
end MathlibNt.SieveTheory.LinearSieve
end

section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel
open MeasureTheory intervalIntegral
open scoped Interval
noncomputable section
private lemma eps_succ_add (n : ℕ) : eps (n + 1) + eps n = 1 := by
  unfold eps
  omega
private lemma eps_succ_succ_add (n : ℕ) : eps (n + 2) + eps (n + 1) = 1 := by
  simpa [Nat.add_assoc] using eps_succ_add (n + 1)
private lemma parityDomain_subset_closedDomain (β : ℝ) (n : ℕ) :
    parityDomain β n ⊆ closedDomain β n := by
  intro s hs
  change β - ((n % 2 : ℕ) : ℝ) ≤ s
  unfold parityDomain at hs
  split at hs
  · simp only [Set.mem_Ioi] at hs
    norm_num [*]
    linarith
  · simp only [Set.mem_Ici] at hs ⊢
    have hn : n % 2 = 0 := by omega
    rw [hn]
    norm_num at hs ⊢
    exact hs
private lemma closedDomain_pos {β : ℝ} (hβ : 1 < β) {n : ℕ} {s : ℝ}
    (hs : s ∈ closedDomain β n) : 0 < s := by
  unfold closedDomain eps at hs
  simp only [Set.mem_Ici] at hs
  have heN : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have he : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_lt_succ heN)
  linarith
private lemma lower_mem (β s : ℝ) (n : ℕ) :
    lower β s n ∈ Set.Icc (β + eps n) (β + n) := by
  unfold lower
  constructor
  · apply le_min
    · exact le_max_right _ _
    · have : eps n ≤ n := by
        unfold eps
        omega
      have hcast : (eps n : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      simpa [add_comm] using add_le_add_left hcast β
  · exact min_le_right _ _
private lemma lower_mono (β : ℝ) (n : ℕ) : Monotone (fun s => lower β s n) := by
  intro s t hst
  exact min_le_min_right _ (max_le_max_right _ hst)
private lemma lower_continuous (β : ℝ) (n : ℕ) : Continuous (fun s => lower β s n) := by
  unfold lower
  exact (continuous_id.max continuous_const).min continuous_const
/-- Continuity of a variable-lower-endpoint integral, requiring continuity
only on the compact interval actually traversed. -/
private lemma continuousOn_integral_to_const {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (fun x => ∫ t in x..b, f t) (Set.Icc a b) := by
  have hInt : IntegrableOn f (Set.uIcc a b) := by
    simpa only [Set.uIcc_of_le hab] using hf.integrableOn_Icc
  simpa only [Set.uIcc_of_le hab] using
    intervalIntegral.continuousOn_primitive_interval_left hInt
private lemma shifted_mem_previous {β : ℝ} {n : ℕ} {t : ℝ}
    (ht : β + eps (n + 2) ≤ t) : t - 1 ∈ closedDomain β (n + 1) := by
  unfold closedDomain
  simp only [Set.mem_Ici]
  have he := eps_succ_succ_add n
  have heR : (eps (n + 2) : ℝ) + eps (n + 1) = 1 := by exact_mod_cast he
  linarith
private lemma regular_zero (β : ℝ) : Regular β 0 := by
  constructor
  · exact continuousOn_const
  · simp [layer]
  · intro a ha b hb hab
    simp [layer]
private lemma regular_one {β : ℝ} (hβ : 1 < β) : Regular β 1 := by
  let a : ℝ := β - 1
  let b : ℝ := β + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hF : ContinuousOn (fun x => ∫ _t in x..b, (1 : ℝ)) (Set.Icc a b) :=
    continuousOn_integral_to_const hab continuousOn_const
  have hmin_cont : ContinuousOn (fun s => min s b) (closedDomain β 1) :=
    (continuous_id.min continuous_const).continuousOn
  have hmin_map : Set.MapsTo (fun s => min s b) (closedDomain β 1) (Set.Icc a b) := by
    intro s hs
    change a ≤ min s b ∧ min s b ≤ b
    constructor
    · apply le_min
      · simpa [closedDomain, eps, a] using hs
      · exact hab
    · exact min_le_right _ _
  have hnum : ContinuousOn (fun s => ∫ _t in min s b..b, (1 : ℝ))
      (closedDomain β 1) := by
    change ContinuousOn ((fun x => ∫ _t in x..b, (1 : ℝ)) ∘ fun s => min s b)
      (closedDomain β 1)
    exact hF.comp hmin_cont hmin_map
  constructor
  · rw [show layer β 1 = (fun s => s⁻¹ * ∫ _t in min s b..b, (1 : ℝ)) by
      funext s; rfl]
    exact (continuousOn_id.inv₀ (fun s hs => ne_of_gt (closedDomain_pos hβ hs))).mul hnum
  · intro s hs
    rw [layer]
    exact mul_nonneg (le_of_lt (inv_pos.mpr (closedDomain_pos hβ hs)))
      (intervalIntegral.integral_nonneg (min_le_right _ _) (by simp))
  · intro s hs t ht hst
    have hspos := closedDomain_pos hβ hs
    have htpos := closedDomain_pos hβ ht
    simp only [layer]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul,
      ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
    apply intervalIntegral.integral_mono_interval
        (min_le_min_right b hst) (min_le_right _ _) le_rfl
    · filter_upwards [] with x
      norm_num
    · exact continuous_const.intervalIntegrable _ _
private lemma regular_step {β : ℝ} (hβ : 1 < β) (n : ℕ)
    (ih : Regular β (n + 1)) : Regular β (n + 2) := by
  let a : ℝ := β + eps (n + 2)
  let b : ℝ := β + (n + 2)
  let g : ℝ → ℝ := fun t => layer β (n + 1) (t - 1)
  have hab : a ≤ b := by
    dsimp [a, b]
    have : eps (n + 2) ≤ n + 2 := by unfold eps; omega
    have hcast : (eps (n + 2) : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast this
    simpa [add_comm, Nat.cast_add, Nat.cast_ofNat] using add_le_add_left hcast β
  have hg : ContinuousOn g (Set.Icc a b) := by
    apply ih.continuous.comp (continuous_id.sub continuous_const).continuousOn
    intro t ht
    exact shifted_mem_previous ht.1
  have hg_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ g t := by
    intro t ht
    exact ih.nonneg _ (shifted_mem_previous ht.1)
  have hF : ContinuousOn (fun x => ∫ t in x..b, g t) (Set.Icc a b) :=
    continuousOn_integral_to_const hab hg
  have hnum : Continuous (fun s => ∫ t in lower β s (n + 2)..b, g t) := by
    apply hF.comp_continuous (lower_continuous β (n + 2))
    intro s
    simpa [a, b] using lower_mem β s (n + 2)
  constructor
  · have hinv : ContinuousOn (fun s : ℝ => s⁻¹) (closedDomain β (n + 2)) :=
      continuousOn_id.inv₀ (fun s hs => ne_of_gt (closedDomain_pos hβ hs))
    rw [show layer β (n + 2) =
      (fun s => s⁻¹ * ∫ t in lower β s (n + 2)..b, g t) by funext s; rfl]
    exact hinv.mul hnum.continuousOn
  · intro s hs
    rw [layer]
    have hl := lower_mem β s (n + 2)
    have hI : 0 ≤ ∫ t in lower β s (n + 2)..(β + (n + 2 : ℕ)),
        layer β (n + 1) (t - 1) :=
      intervalIntegral.integral_nonneg hl.2 (by
        intro t ht
        apply hg_nonneg t
        constructor
        · exact hl.1.trans ht.1
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using ht.2)
    exact mul_nonneg (le_of_lt (inv_pos.mpr (closedDomain_pos hβ hs)))
      (by simpa [Nat.cast_add, Nat.cast_ofNat] using hI)
  · intro s hs t ht hst
    have hspos := closedDomain_pos hβ hs
    have htpos := closedDomain_pos hβ ht
    simp only [layer]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul,
      ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
    have hmono :
        (∫ x in lower β t (n + 2)..(β + (n + 2 : ℕ)), layer β (n + 1) (x - 1)) ≤
        ∫ x in lower β s (n + 2)..(β + (n + 2 : ℕ)), layer β (n + 1) (x - 1) := by
      apply intervalIntegral.integral_mono_interval
          (lower_mono β (n + 2) hst) (lower_mem β t (n + 2)).2 le_rfl
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
        apply hg_nonneg x
        constructor
        · exact (lower_mem β s (n + 2)).1.trans hx.1.le
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using hx.2
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (lower_mem β s (n + 2)).2]
        apply hg.mono
        intro x hx
        constructor
        · exact (lower_mem β s (n + 2)).1.trans hx.1
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using hx.2
    simpa [Nat.cast_add, Nat.cast_ofNat] using hmono
/-- κ=1 basic regularity on the closed envelope; hence, in particular, on the
exact source parity domain. -/
private theorem regular {β : ℝ} (hβ : 1 < β) (n : ℕ) : Regular β n := by
  induction n using Nat.twoStepInduction with
  | zero => exact regular_zero β
  | one => exact regular_one hβ
  | more n _ ih => exact regular_step hβ n ih
private theorem continuousOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ContinuousOn (layer β n) (parityDomain β n) :=
  (regular hβ n).continuous.mono (parityDomain_subset_closedDomain β n)
private theorem nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ∀ s ∈ parityDomain β n, 0 ≤ layer β n s := by
  intro s hs
  exact (regular hβ n).nonneg s (parityDomain_subset_closedDomain β n hs)
private theorem weighted_antitoneOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    AntitoneOn (fun s => s * layer β n s) (parityDomain β n) :=
  (regular hβ n).weighted_antitone.mono (parityDomain_subset_closedDomain β n)
/-- The unweighted assertion in Proposition 9.2(iii) follows from weighted
antitonicity, positivity of the domain, and nonnegativity of the layer. -/
private theorem antitoneOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    AntitoneOn (layer β n) (parityDomain β n) := by
  intro s hs t ht hst
  have hs' := parityDomain_subset_closedDomain β n hs
  have ht' := parityDomain_subset_closedDomain β n ht
  have hweighted := (regular hβ n).weighted_antitone hs' ht' hst
  have hscale : s * layer β n t ≤ t * layer β n t :=
    mul_le_mul_of_nonneg_right hst ((regular hβ n).nonneg t ht')
  nlinarith [hscale.trans hweighted, closedDomain_pos hβ hs']
/-- The specialized κ=1 model is definitionally the source-correct general layer. -/
private theorem layer_eq_suzukiLayer (β : ℝ) (n : ℕ) (s : ℝ) :
    layer β n s = MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer 1 β n s := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one =>
      simp [layer, MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer,
        MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.baseLower,
        MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.dPowDensity]
  | more n _ ih =>
      rw [layer, MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer]
      have hinv : s⁻¹ = (s ^ (1 : ℝ))⁻¹ := by norm_num
      rw [← hinv]
      have hlower : lower β s (n + 2) =
          MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.recursionLower β s (n + 2) := rfl
      rw [hlower]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      dsimp
      rw [ih]
      norm_num [MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.dPowDensity]
end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel
end

section
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta
set_option maxHeartbeats 6000000
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open Real Finset
open MeasureTheory intervalIntegral
open scoped Classical
open scoped Asymptotics
namespace Internal
end Internal
open Internal
/-- Suzuki equation `(8.1)` in dimension one follows directly from the generic
local-product condition; no prime-specific PNT or Mertens theorem is used. -/
private theorem suzukiDimensionOneError_le
    {S : BoundingSieve} {K w z : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hw : 2 ≤ w) (hwz : w ≤ z) :
    suzukiDimensionOneError S w z ≤
      K / Real.log w * (Real.log z / Real.log w) := by
  have h := hlocal w z hw hwz
  unfold suzukiDimensionOneError suzukiLocalRatio
  calc
    (∏ p ∈ S.prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - S.nu p)⁻¹) - Real.log z / Real.log w ≤
      (Real.log z / Real.log w * (1 + K / Real.log w)) -
        Real.log z / Real.log w := sub_le_sub_right h _
    _ = K / Real.log w * (Real.log z / Real.log w) := by ring
/-- If `y` is the node immediately after a supported prime `p`, the successive
node atom is exactly Suzuki's source prime atom.  The hypotheses only express
that no supported prime lies strictly between these two nodes. -/
private theorem suzukiFiniteNodeAtom_eq_primeAtom
    (S : BoundingSieve) (z y : ℝ) (p : ℕ)
    (hp : p ∈ S.prodPrimes.primeFactors) (hpz : (p : ℝ) < z)
    (hpy : (p : ℝ) < y)
    (hgap : ∀ q ∈ S.prodPrimes.primeFactors,
      p < q → (q : ℝ) < y → False) :
    suzukiFiniteNodeAtom S z p y = suzukiFinitePrimeAtom S z p := by
  classical
  let tail := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => y ≤ (q : ℝ) ∧ (q : ℝ) < z)
  have hfilter :
      S.prodPrimes.primeFactors.filter
          (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z) =
        insert p tail := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, tail]
    constructor
    · rintro ⟨hq, hpq, hqz⟩
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right
        refine ⟨hq, ?_, hqz⟩
        have hpqNat : p ≤ q := by exact_mod_cast hpq
        have hpq' : p < q := lt_of_le_of_ne hpqNat (Ne.symm hqp)
        by_contra hqy
        exact hgap q hq hpq' (lt_of_not_ge hqy)
    · rintro (rfl | ⟨hq, hyq, hqz⟩)
      · exact ⟨hp, le_rfl, hpz⟩
      · exact ⟨hq, hpy.le.trans hyq, hqz⟩
  have hpnot : p ∉ tail := by
    simp [tail, not_le.mpr hpy]
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
  have hden : 1 - S.nu p ≠ 0 :=
    ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p hprime hpdiv))
  rw [suzukiFiniteNodeAtom, suzukiFinitePrimeAtom,
    suzukiLocalRatio, suzukiLocalRatio, hfilter,
    Finset.prod_insert hpnot]
  field_simp
  ring
@[simp] private theorem suzukiLocalRatio_self
    (S : BoundingSieve) (z : ℝ) :
    suzukiLocalRatio S z z = 1 := by
  have hempty :
      S.prodPrimes.primeFactors.filter
        (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
    ext p
    simp
  rw [suzukiLocalRatio, hempty]
  simp
private lemma suzukiFiniteNodeAtomSum_eq
    (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) (nodes : List ℝ) :
    suzukiFiniteNodeAtomSum S z g nodes =
      LinearSieve.finiteNodeAtomSum (fun x => suzukiLocalRatio S x z) g nodes := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [suzukiFiniteNodeAtomSum, LinearSieve.finiteNodeAtomSum, suzukiFiniteNodeAtom,
            ih]
private theorem suzukiFiniteNodeAtomSum_tail_eq_primeSum
    (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) (x : ℕ)
    (hx : x ∈ S.prodPrimes.primeFactors) (hxz : (x : ℝ) < z) :
    ∀ s : Finset ℕ,
      s = S.prodPrimes.primeFactors.filter
        (fun q : ℕ => (x : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) →
      suzukiFiniteNodeAtomSum S z g
          ((x : ℝ) :: (s.sort (· ≤ ·)).map (fun q : ℕ => (q : ℝ)) ++ [z]) =
        suzukiFinitePrimeAtom S z x * g x +
          ∑ q ∈ s, suzukiFinitePrimeAtom S z q * g q := by
  classical
  intro s
  revert x
  refine Finset.strongInductionOn s ?_
  intro s ih x hx hxz hs
  by_cases hne : s.Nonempty
  · let y : ℕ := s.min' hne
    have hy_mem : y ∈ s := Finset.min'_mem s hne
    have hy_data : y ∈ S.prodPrimes.primeFactors ∧
        (x : ℝ) < (y : ℝ) ∧ (y : ℝ) < z := by
      rw [hs] at hy_mem
      exact Finset.mem_filter.mp hy_mem
    have hxy_nat : x < y := by exact_mod_cast hy_data.2.1
    have hy_min : ∀ q ∈ s, y ≤ q := by
      intro q hq
      exact Finset.min'_le s q hq
    have hy_not : y ∉ s.erase y := by simp
    have hcons : Finset.cons y (s.erase y) hy_not = s := by
      ext q
      simp [hy_mem]
    have hsort : s.sort (· ≤ ·) = y :: (s.erase y).sort (· ≤ ·) := by
      calc
        s.sort (· ≤ ·) = (Finset.cons y (s.erase y) hy_not).sort (· ≤ ·) :=
          congrArg (fun t : Finset ℕ => t.sort (· ≤ ·)) hcons.symm
        _ = y :: (s.erase y).sort (· ≤ ·) :=
          Finset.sort_cons (· ≤ ·)
            (fun q hq => hy_min q (Finset.mem_of_mem_erase hq)) hy_not
    have hedge : suzukiFiniteNodeAtom S z x y = suzukiFinitePrimeAtom S z x := by
      apply suzukiFiniteNodeAtom_eq_primeAtom S z y x hx hxz hy_data.2.1
      intro q hq hxq hqy
      have hqs : q ∈ s := by
        rw [hs]
        exact Finset.mem_filter.mpr ⟨hq, by exact_mod_cast hxq, lt_trans (by exact_mod_cast hqy) hy_data.2.2⟩
      have hyq : y ≤ q := hy_min q hqs
      exact (not_lt_of_ge (by exact_mod_cast hyq : (y : ℝ) ≤ (q : ℝ))) hqy
    have herase : s.erase y = S.prodPrimes.primeFactors.filter
        (fun q : ℕ => (y : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q
      constructor
      · intro hq
        have hqs : q ∈ s := Finset.mem_of_mem_erase hq
        have hqne : q ≠ y := (Finset.mem_erase.mp hq).1
        have hyq : y < q := lt_of_le_of_ne (hy_min q hqs) (Ne.symm hqne)
        rw [hs] at hqs
        have hqd := Finset.mem_filter.mp hqs
        exact Finset.mem_filter.mpr ⟨hqd.1, by exact_mod_cast hyq, hqd.2.2⟩
      · intro hq
        have hqd := Finset.mem_filter.mp hq
        have hxy : (x : ℝ) < (y : ℝ) := hy_data.2.1
        have hqs : q ∈ s := by
          rw [hs]
          exact Finset.mem_filter.mpr ⟨hqd.1, lt_trans hxy hqd.2.1, hqd.2.2⟩
        exact Finset.mem_erase.mpr ⟨by
          intro hqy
          subst q
          exact (lt_irrefl (y : ℝ)) hqd.2.1, hqs⟩
    have herase_ssubset : s.erase y ⊂ s := Finset.erase_ssubset hy_mem
    have htail := ih (s.erase y) herase_ssubset y
      hy_data.1 hy_data.2.2 herase
    have htail' : suzukiFiniteNodeAtomSum S z g
          (↑y :: (((s.erase y).sort (· ≤ ·)).map
            (fun q : ℕ => (q : ℝ)) ++ [z])) =
        suzukiFinitePrimeAtom S z y * g y +
          ∑ q ∈ s.erase y, suzukiFinitePrimeAtom S z q * g q := by
      simpa only [List.cons_append] using htail
    rw [hsort]
    simp only [List.map_cons, List.cons_append]
    rw [suzukiFiniteNodeAtomSum, hedge, htail']
    congr 1
    rw [add_comm, Finset.sum_erase_add s
      (fun q => suzukiFinitePrimeAtom S z q * g q) hy_mem]
  · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hgap : ∀ q ∈ S.prodPrimes.primeFactors,
        x < q → (q : ℝ) < z → False := by
      intro q hq hxq hqz
      have hqs : q ∈ s := by
        rw [hs]
        exact Finset.mem_filter.mpr ⟨hq, by exact_mod_cast hxq, hqz⟩
      simp [hs_empty] at hqs
    have hedge := suzukiFiniteNodeAtom_eq_primeAtom S z z x hx hxz hxz hgap
    simp [hs_empty, suzukiFiniteNodeAtomSum, hedge]
/-- The real finite-node atom sum, with genuine endpoints `w,z`, is exactly
Suzuki's finite prime sum for `g x = H (log D / log x)`. -/
private theorem suzukiFiniteNodeAtomSum_eq_lemmaEightSixPrimeSum
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) (_hwz : w ≤ z) :
    suzukiFiniteNodeAtomSum S z (fun x => H (Real.log D / Real.log x))
        (suzukiFiniteNodes S w z) =
      suzukiLemmaEightSixPrimeSum S D w z H := by
  classical
  let carrier : Finset ℕ := S.prodPrimes.primeFactors.filter
    (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)
  let g : ℝ → ℝ := fun x => H (Real.log D / Real.log x)
  change suzukiFiniteNodeAtomSum S z g
      (w :: (carrier.sort (· ≤ ·)).map (fun p : ℕ => (p : ℝ)) ++ [z]) = _
  by_cases hne : carrier.Nonempty
  · let p : ℕ := carrier.min' hne
    have hp_mem : p ∈ carrier := Finset.min'_mem carrier hne
    have hp_data : p ∈ S.prodPrimes.primeFactors ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z := by
      dsimp [carrier] at hp_mem
      exact Finset.mem_filter.mp hp_mem
    have hp_min : ∀ q ∈ carrier, p ≤ q := by
      intro q hq
      exact Finset.min'_le carrier q hq
    have hp_not : p ∉ carrier.erase p := by simp
    have hcons : Finset.cons p (carrier.erase p) hp_not = carrier := by
      ext q
      simp [hp_mem]
    have hsort : carrier.sort (· ≤ ·) = p :: (carrier.erase p).sort (· ≤ ·) := by
      calc
        carrier.sort (· ≤ ·) =
            (Finset.cons p (carrier.erase p) hp_not).sort (· ≤ ·) :=
          congrArg (fun t : Finset ℕ => t.sort (· ≤ ·)) hcons.symm
        _ = p :: (carrier.erase p).sort (· ≤ ·) :=
          Finset.sort_cons (· ≤ ·)
            (fun q hq => hp_min q (Finset.mem_of_mem_erase hq)) hp_not
    have hfilter :
        S.prodPrimes.primeFactors.filter
            (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z) =
          S.prodPrimes.primeFactors.filter
            (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q
      constructor
      · intro hq
        have hqc : q ∈ carrier := by simpa [carrier] using hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
          by exact_mod_cast hp_min q hqc, (Finset.mem_filter.mp hq).2.2⟩
      · intro hq
        have hqd := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hqd.1, hp_data.2.1.trans hqd.2.1, hqd.2.2⟩
    have hfirst : suzukiFiniteNodeAtom S z w p = 0 := by
      unfold suzukiFiniteNodeAtom suzukiLocalRatio
      rw [hfilter]
      ring
    have herase : carrier.erase p = S.prodPrimes.primeFactors.filter
        (fun q : ℕ => (p : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q
      constructor
      · intro hq
        have hqc : q ∈ carrier := Finset.mem_of_mem_erase hq
        have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hpq : p < q := lt_of_le_of_ne (hp_min q hqc) (Ne.symm hqne)
        have hqd : q ∈ S.prodPrimes.primeFactors ∧ w ≤ (q : ℝ) ∧ (q : ℝ) < z := by
          simpa [carrier] using hqc
        exact Finset.mem_filter.mpr ⟨hqd.1, by exact_mod_cast hpq, hqd.2.2⟩
      · intro hq
        have hqd := Finset.mem_filter.mp hq
        have hqc : q ∈ carrier := by
          dsimp [carrier]
          exact Finset.mem_filter.mpr ⟨hqd.1,
            hp_data.2.1.trans (le_of_lt hqd.2.1), hqd.2.2⟩
        exact Finset.mem_erase.mpr ⟨by
          intro hqp
          subst q
          exact (lt_irrefl (p : ℝ)) hqd.2.1, hqc⟩
    have htail := suzukiFiniteNodeAtomSum_tail_eq_primeSum S z g p
      hp_data.1 hp_data.2.2 (carrier.erase p) herase
    rw [hsort]
    simp only [List.map_cons, List.cons_append]
    rw [suzukiFiniteNodeAtomSum, hfirst, zero_mul, zero_add]
    have htail' : suzukiFiniteNodeAtomSum S z g
          (↑p :: (((carrier.erase p).sort (· ≤ ·)).map
            (fun q : ℕ => (q : ℝ)) ++ [z])) =
        suzukiFinitePrimeAtom S z p * g p +
          ∑ q ∈ carrier.erase p, suzukiFinitePrimeAtom S z q * g q := by
      simpa only [List.cons_append] using htail
    rw [htail']
    rw [add_comm, Finset.sum_erase_add carrier
      (fun q => suzukiFinitePrimeAtom S z q * g q) hp_mem]
    unfold suzukiFinitePrimeAtom suzukiLocalRatio
    unfold suzukiLemmaEightSixPrimeSum
    simp [carrier, g, Nat.cast_le, mul_assoc]
  · have hc_empty : carrier = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hw_filter : S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
      simpa [carrier] using hc_empty
    have hz_filter : S.prodPrimes.primeFactors.filter
        (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
      ext p
      simp
    have hedge : suzukiFiniteNodeAtom S z w z = 0 := by
      unfold suzukiFiniteNodeAtom suzukiLocalRatio
      rw [hw_filter, hz_filter]
      simp
    simp [hc_empty, carrier, suzukiFiniteNodeAtomSum, hedge, suzukiLemmaEightSixPrimeSum]
/-- The Suzuki transform is increasing in the underlying variable. -/
private theorem transformedH_monotoneOn
    {D w z s σ : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hw : 1 < w) (_hwz : w ≤ z)
    (hcoord : ∀ x ∈ Set.Icc w z, Real.log D / Real.log x ∈ Set.Icc s σ)
    (hH : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ)) :
    MonotoneOn (fun x => H (Real.log D / Real.log x)) (Set.Icc w z) := by
  intro x hx y hy hxy
  have hx1 : 1 < x := lt_of_lt_of_le hw hx.1
  have hy1 : 1 < y := lt_of_lt_of_le hx1 hxy
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hlogxy : Real.log x ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn (by exact hx1.trans' zero_lt_one)
      (by exact hy1.trans' zero_lt_one) hxy
  let tx := Real.log D / Real.log x
  let ty := Real.log D / Real.log y
  have htx : tx ∈ Set.Icc s σ := hcoord x hx
  have hty : ty ∈ Set.Icc s σ := hcoord y hy
  have htypos : 0 < ty := div_pos hlogD hlogy
  have htyle : ty ≤ tx := by
    dsimp [tx, ty]
    apply (div_le_div_iff₀ hlogy hlogx).2
    nlinarith
  have hprod : H tx * tx ≤ H ty * ty := hHt hty htx htyle
  have hHx : 0 ≤ H tx := hH tx htx
  have haux : H tx * ty ≤ H tx * tx := mul_le_mul_of_nonneg_left htyle hHx
  have := le_trans haux hprod
  nlinarith
private theorem suzukiSupportedPrimeNodes_pairwise
    (S : BoundingSieve) (w z : ℝ) :
    (suzukiSupportedPrimeNodes S w z).Pairwise (· ≤ ·) := by
  classical
  rw [suzukiSupportedPrimeNodes, List.pairwise_map]
  apply (Multiset.pairwise_sort _ (· ≤ ·)).imp
  intro a b hab
  exact_mod_cast hab
private theorem mem_suzukiSupportedPrimeNodes
    {S : BoundingSieve} {w z x : ℝ}
    (hx : x ∈ suzukiSupportedPrimeNodes S w z) : w ≤ x ∧ x < z := by
  classical
  rw [suzukiSupportedPrimeNodes, List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [Finset.mem_sort, Finset.mem_filter] at hp
  exact hp.2
private theorem suzukiFiniteNodes_pairwise
    (S : BoundingSieve) {w z : ℝ} (hwz : w ≤ z) :
    (suzukiFiniteNodes S w z).Pairwise (· ≤ ·) := by
  classical
  unfold suzukiFiniteNodes
  apply List.pairwise_cons.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases (List.mem_append.mp hx) with hx | hx
    · exact (mem_suzukiSupportedPrimeNodes hx).1
    · have : x = z := by simpa using hx
      subst x
      exact hwz
  apply List.pairwise_append.mpr
  refine ⟨suzukiSupportedPrimeNodes_pairwise S w z, ?_, ?_⟩
  · simp
  · intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst y
    exact (mem_suzukiSupportedPrimeNodes hx).2.le
private theorem mem_suzukiFiniteNodes_Icc
    {S : BoundingSieve} {w z x : ℝ} (hwz : w ≤ z)
    (hx : x ∈ suzukiFiniteNodes S w z) : x ∈ Set.Icc w z := by
  unfold suzukiFiniteNodes at hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with hxpre | hxz
  · rcases hxpre with rfl | hx
    · exact ⟨le_rfl, hwz⟩
    · exact ⟨(mem_suzukiSupportedPrimeNodes hx).1,
        (mem_suzukiSupportedPrimeNodes hx).2.le⟩
  · have : x = z := by simpa using hxz
    subst x
    exact ⟨hwz, le_rfl⟩
private theorem pairwise_imp_of_mem {α : Type*} {R T : α → α → Prop} {l : List α}
    (hR : l.Pairwise R)
    (hT : ∀ x ∈ l, ∀ y ∈ l, R x y → T x y) : l.Pairwise T := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.pairwise_cons] at hR ⊢
      refine ⟨?_, ih hR.2 ?_⟩
      · intro b hb
        exact hT a (by simp) b (by simp [hb]) (hR.1 b hb)
      · intro x hx y hy hxy
        exact hT x (by simp [hx]) y (by simp [hy]) hxy
@[simp] private theorem suzukiDimensionOneError_self
    (S : BoundingSieve) {z : ℝ} (hz : Real.log z ≠ 0) :
    suzukiDimensionOneError S z z = 0 := by
  simp [suzukiDimensionOneError, suzukiLocalRatio_self, hz]
/-- Exact finite-node decomposition of Suzuki's local Euler ratio into its
`log z / log x` main ratio and the dimension-one error. -/
private theorem suzukiFiniteNodeAbel_mainRatio_errorVariation
    (S : BoundingSieve) (w z : ℝ) (g : ℝ → ℝ) :
    LinearSieve.finiteNodeAtomSum (fun x => suzukiLocalRatio S x z) g
        (suzukiFiniteNodes S w z) =
      LinearSieve.finiteNodeMainRatioSum z g (suzukiFiniteNodes S w z) +
        (suzukiDimensionOneError S w z * g w -
          suzukiDimensionOneError S z z * g z +
          LinearSieve.finiteNodeVariationSum
            (fun x => suzukiDimensionOneError S x z) g
            (suzukiFiniteNodes S w z)) := by
  unfold suzukiFiniteNodes
  apply LinearSieve.finiteNodeAbel_mainRatio_errorVariation
  intro x
  simp only [suzukiDimensionOneError, LinearSieve.finiteNodeLogRatio]
  ring
/-- Source-faithful exact main/error split for the Suzuki Lemma 8.6 prime sum.
The upper endpoint error vanishes when `log z ≠ 0`. -/
private theorem suzukiLemmaEightSixPrimeSum_mainErrorSplit
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ)
    (hwz : w ≤ z) (hz : Real.log z ≠ 0) :
    suzukiLemmaEightSixPrimeSum S D w z H =
      LinearSieve.finiteNodeMainRatioSum z
        (fun x => H (Real.log D / Real.log x)) (suzukiFiniteNodes S w z) +
      (suzukiDimensionOneError S w z * H (Real.log D / Real.log w) +
        LinearSieve.finiteNodeVariationSum
          (fun x => suzukiDimensionOneError S x z)
          (fun x => H (Real.log D / Real.log x))
          (suzukiFiniteNodes S w z)) := by
  rw [← suzukiFiniteNodeAtomSum_eq_lemmaEightSixPrimeSum S D w z H hwz,
    suzukiFiniteNodeAtomSum_eq,
    suzukiFiniteNodeAbel_mainRatio_errorVariation,
    suzukiDimensionOneError_self S hz, zero_mul, sub_zero]
/-- Suzuki Lemma 8.6's finite error-variation estimate.  Only the one-sided
local-product error bound is used; no absolute-value estimate for `E` is needed. -/
private theorem suzukiFiniteErrorVariation_le
    {S : BoundingSieve} {D w z s σ K : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hw2 : 2 ≤ w) (hwz : w ≤ z)
    (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hH0 : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ))
    (hK : 0 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiFiniteErrorVariation S D w z H ≤ 2 * K * H s / Real.log w := by
  let t : ℝ → ℝ := fun x => Real.log D / Real.log x
  let g : ℝ → ℝ := fun x => H (t x)
  let E : ℝ → ℝ := fun x => suzukiDimensionOneError S x z
  have hσ : 0 < σ := hs.trans_le hsσ
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hw1 : 1 < w := lt_of_lt_of_le (by norm_num) hw2
  have hz1 : 1 < z := hw1.trans_le hwz
  have hlogw : 0 < Real.log w := Real.log_pos hw1
  have hlogz : 0 < Real.log z := Real.log_pos hz1
  have hend : t w = σ ∧ t z = s := ⟨
    SuzukiPowerCoordinates.coordinate_at_lower hD (hs.trans_le hsσ) hw,
    SuzukiPowerCoordinates.coordinate_at_upper hD hs hz⟩
  have htw : t w = σ := hend.1
  have htz : t z = s := hend.2
  have hcoord : ∀ x ∈ Set.Icc w z, t x ∈ Set.Icc s σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hs hsσ hz hw hx
  have hnodes : ∀ x ∈ suzukiFiniteNodes S w z, x ∈ Set.Icc w z := by
    intro x hx
    exact mem_suzukiFiniteNodes_Icc hwz hx
  have hpair : (suzukiFiniteNodes S w z).Pairwise (· ≤ ·) :=
    suzukiFiniteNodes_pairwise S hwz
  let C : ℝ := K / (s * Real.log D)
  let B : ℝ → ℝ := fun x => C * (t x)^2
  have hC0 : 0 ≤ C := div_nonneg hK (mul_nonneg hs.le hlogD.le)
  have hlogz_formula : Real.log z = Real.log D / s := by
    have hD0 : 0 < D := lt_trans (by norm_num) hD
    rw [hz, Real.log_rpow hD0]
    ring
  have hEmono : (suzukiFiniteNodes S w z).Pairwise
      (fun x y => E y * (g y - g x) ≤ B y * (g y - g x)) := by
    apply pairwise_imp_of_mem hpair
    intro x hx y hy hxy
    have hxi := hnodes x hx
    have hyi := hnodes y hy
    have hy1 : 1 < y := hw1.trans_le hyi.1
    have hinc : 0 ≤ g y - g x :=
      sub_nonneg.mpr
        (transformedH_monotoneOn hD hw1 hwz hcoord hH0 hHt hxi hyi hxy)
    have hy2 : 2 ≤ y := hw2.trans hyi.1
    have hEraw := suzukiDimensionOneError_le hlocal hy2 hyi.2
    have hE : E y ≤ B y := by
      dsimp [E, B, C, t]
      calc
        suzukiDimensionOneError S y z ≤ K / Real.log y * (Real.log z / Real.log y) := hEraw
        _ = K / (s * Real.log D) * (Real.log D / Real.log y)^2 := by
          rw [hlogz_formula]
          field_simp
    exact mul_le_mul_of_nonneg_right hE hinc
  have hvarmono := LinearSieve.finiteNodeVariationSum_mono_of_pairwise E B g
    (suzukiFiniteNodes S w z) hEmono
  have hquadEdge : (suzukiFiniteNodes S w z).Pairwise
      (fun x y => ((t x)^2 - (t y)^2) * g x ≤
        (2 * (s * H s)) * (t x - t y)) := by
    apply pairwise_imp_of_mem hpair
    intro x hx y hy hxy
    have hxi := hnodes x hx
    have hyi := hnodes y hy
    have htxi := hcoord x hxi
    have htyi := hcoord y hyi
    have hx1 : 1 < x := hw1.trans_le hxi.1
    have hy1 : 1 < y := hw1.trans_le hyi.1
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hy0 : 0 < y := lt_trans zero_lt_one hy1
    have hlogxy : Real.log x ≤ Real.log y :=
      Real.strictMonoOn_log.monotoneOn hx0 hy0 hxy
    have htytx : t y ≤ t x := by
      dsimp [t]
      apply (div_le_div_iff₀ (Real.log_pos hy1) (Real.log_pos hx1)).2
      nlinarith
    have htx0 : 0 ≤ t x := hs.le.trans htxi.1
    have hdiff0 : 0 ≤ t x - t y := sub_nonneg.mpr htytx
    have hHx0 : 0 ≤ H (t x) := hH0 _ htxi
    have hprod_xs : t x * H (t x) ≤ s * H s := by
      have hp := hHt (show s ∈ Set.Icc s σ from ⟨le_rfl, hsσ⟩) htxi htxi.1
      nlinarith
    have hsum : (t x + t y) * H (t x) ≤ 2 * (s * H s) := by
      have hsum0 : t x + t y ≤ 2 * t x := by linarith
      have hh := mul_le_mul_of_nonneg_right hsum0 hHx0
      nlinarith
    calc
      ((t x)^2 - (t y)^2) * g x =
          (t x - t y) * ((t x + t y) * H (t x)) := by
        dsimp [g]
        ring
      _ ≤ (t x - t y) * (2 * (s * H s)) :=
        mul_le_mul_of_nonneg_left hsum hdiff0
      _ = (2 * (s * H s)) * (t x - t y) := by ring
  have hatom := LinearSieve.finiteNodeAtomSum_le_telescope (fun x => (t x)^2) g t
    (2 * (s * H s)) w z (suzukiSupportedPrimeNodes S w z) hquadEdge
  rw [htw, htz] at hatom
  have hquad : σ^2 * H σ + LinearSieve.finiteNodeVariationSum (fun x => (t x)^2) g
      (suzukiFiniteNodes S w z) ≤ 2 * s * σ * H s := by
    have habel := LinearSieve.finiteNodeAbel (fun x => (t x)^2) g w z
      (suzukiSupportedPrimeNodes S w z)
    change LinearSieve.finiteNodeAtomSum (fun x => (t x)^2) g (suzukiFiniteNodes S w z) =
      (t w)^2 * g w - (t z)^2 * g z +
        LinearSieve.finiteNodeVariationSum (fun x => (t x)^2) g
          (suzukiFiniteNodes S w z) at habel
    simp only [htw, htz] at habel
    have hgw : g w = H σ := by dsimp [g]; rw [htw]
    have hgz : g z = H s := by dsimp [g]; rw [htz]
    rw [hgw, hgz] at habel
    calc
      σ^2 * H σ + LinearSieve.finiteNodeVariationSum (fun x => (t x)^2) g
          (suzukiFiniteNodes S w z) =
          LinearSieve.finiteNodeAtomSum (fun x => (t x)^2) g (suzukiFiniteNodes S w z) +
            s^2 * H s := by
          rw [habel]
          ring
      _ ≤ (2 * (s * H s)) * (σ - s) + s^2 * H s := by
        simpa [suzukiFiniteNodes] using add_le_add_right hatom (s^2 * H s)
      _ ≤ 2 * s * σ * H s := by
        have hHs0 : 0 ≤ H s := hH0 s ⟨le_rfl, hsσ⟩
        nlinarith [mul_nonneg hs.le hHs0]
  have hHs0 : 0 ≤ H s := hH0 s ⟨le_rfl, hsσ⟩
  have hHw0 : 0 ≤ g w := by
    dsimp [g]
    rw [htw]
    exact hH0 σ ⟨hsσ, le_rfl⟩
  have hEw_raw := suzukiDimensionOneError_le hlocal hw2 hwz
  have hEw : E w ≤ B w := by
    dsimp [E, B, C, t]
    calc
      suzukiDimensionOneError S w z ≤ K / Real.log w * (Real.log z / Real.log w) := hEw_raw
      _ = K / (s * Real.log D) * (Real.log D / Real.log w)^2 := by
        rw [hlogz_formula]
        field_simp
  have hboundary : E w * g w ≤ B w * g w :=
    mul_le_mul_of_nonneg_right hEw hHw0
  unfold suzukiFiniteErrorVariation
  dsimp only
  change E w * g w + LinearSieve.finiteNodeVariationSum E g (suzukiFiniteNodes S w z) ≤ _
  calc
    E w * g w + LinearSieve.finiteNodeVariationSum E g (suzukiFiniteNodes S w z) ≤
        B w * g w + LinearSieve.finiteNodeVariationSum B g (suzukiFiniteNodes S w z) :=
      add_le_add hboundary hvarmono
    _ = C * (σ^2 * H σ + LinearSieve.finiteNodeVariationSum (fun x => (t x)^2) g
          (suzukiFiniteNodes S w z)) := by
      dsimp [B, g]
      rw [htw]
      have hscale := LinearSieve.finiteNodeVariationSum_smul_left C (fun x => (t x)^2) g
        (suzukiFiniteNodes S w z)
      rw [hscale]
      ring
    _ ≤ C * (2 * s * σ * H s) := mul_le_mul_of_nonneg_left hquad hC0
    _ = 2 * K * H s / Real.log w := by
      have hlogw_formula : Real.log w = Real.log D / σ := by
        have hD0 : 0 < D := lt_trans (by norm_num) hD
        rw [hw, Real.log_rpow hD0]
        ring
      dsimp [C]
      rw [hlogw_formula]
      field_simp
/-- Suzuki Lemma 8.6 in dimension one, with the source-faithful main term
`(1/s) ∫ₛ^σ H(t) dt`.  It follows from the generic local Euler-product bound;
no prime-specific PNT or Mertens theorem is used. -/
private theorem suzukiLemmaEightSixDimensionOne
    {S : BoundingSieve} {D w z s σ K : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hw2 : 2 ≤ w)
    (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hHcont : Continuous H)
    (hH0 : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ))
    (hK : 0 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSixPrimeSum S D w z H ≤
      (1 / s) * (∫ t in s..σ, H t) + 2 * K * H s / Real.log w := by
  have hord := SuzukiPowerCoordinates.endpoints_order hD hs hsσ hz hw
  have hw1 : 1 < w := hord.1
  have hwz : w ≤ z := hord.2
  have hz1 : 1 < z := hw1.trans_le hwz
  have hlogz : Real.log z ≠ 0 := ne_of_gt (Real.log_pos hz1)
  have hcoord : ∀ x ∈ Set.Icc w z,
      Real.log D / Real.log x ∈ Set.Icc s σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hs hsσ hz hw hx
  let g : ℝ → ℝ := fun x => H (Real.log D / Real.log x)
  have hg : MonotoneOn g (Set.Icc w z) := by
    exact transformedH_monotoneOn hD hw1 hwz hcoord hH0 hHt
  have hmain0 := LinearSieve.finiteNodeMainRatioSum_le_integral g
    (suzukiSupportedPrimeNodes S w z) hw1 hwz
    (suzukiFiniteNodes_pairwise S hwz) hg
  have hmain : LinearSieve.finiteNodeMainRatioSum z g
      (suzukiFiniteNodes S w z) ≤
      ∫ x in w..z, g x * (Real.log z / (x * (Real.log x) ^ 2)) := by
    simpa only [suzukiFiniteNodes] using hmain0
  have hmainNorm :=
    SuzukiMainTermNormalization.stieltjesMainTerm_changeOfVariables
      (D := D) (w := w) (z := z) (s := s) (σ := σ) (H := H)
      hD hs hsσ hz hw hHcont
  have herr := suzukiFiniteErrorVariation_le
    (S := S) (D := D) (w := w) (z := z) (s := s) (σ := σ) (K := K) (H := H)
    hD hw2 hwz hs hsσ hz hw hH0 hHt hK hlocal
  have hsplit := suzukiLemmaEightSixPrimeSum_mainErrorSplit S D w z H hwz hlogz
  change suzukiLemmaEightSixPrimeSum S D w z H =
      LinearSieve.finiteNodeMainRatioSum z g (suzukiFiniteNodes S w z) +
        suzukiFiniteErrorVariation S D w z H at hsplit
  calc
    suzukiLemmaEightSixPrimeSum S D w z H =
        LinearSieve.finiteNodeMainRatioSum z g (suzukiFiniteNodes S w z) +
          suzukiFiniteErrorVariation S D w z H := hsplit
    _ ≤ (∫ x in w..z, g x *
          (Real.log z / (x * (Real.log x) ^ 2))) +
          2 * K * H s / Real.log w := add_le_add hmain herr
    _ = (1 / s) * (∫ t in s..σ, H t) + 2 * K * H s / Real.log w := by
      have hn : (∫ x in w..z, g x *
          (Real.log z / (x * (Real.log x) ^ 2))) =
          (1 / s) * ∫ t in s..σ, H t := by
        simpa only [g] using hmainNorm
      exact congrArg (fun r : ℝ => r + 2 * K * H s / Real.log w) hn
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open KappaOneModel
noncomputable section
private lemma parityDomain_eq_of_mod_eq {β : ℝ} {m n : ℕ}
    (h : m % 2 = n % 2) : parityDomain β m = parityDomain β n := by
  simp only [parityDomain, h]
private lemma sourceTerm_continuousOn {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
    ContinuousOn (fun s => if n % 2 = N % 2 then suzukiLayer 1 β n s else 0)
      (parityDomain β N) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, if_true]
    have hn := continuousOn_parityDomain hβ n
    rw [parityDomain_eq_of_mod_eq h] at hn
    exact hn.congr fun s _ => (layer_eq_suzukiLayer β n s).symm
  · simp only [h, if_false]
    exact continuousOn_const
private lemma sourceTerm_nonneg {β : ℝ} (hβ : 1 < β) (N n : ℕ)
    {s : ℝ} (hs : s ∈ parityDomain β N) :
    0 ≤ (if n % 2 = N % 2 then suzukiLayer 1 β n s else 0) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, if_true]
    rw [← layer_eq_suzukiLayer]
    apply nonneg_on_parityDomain hβ n s
    rwa [parityDomain_eq_of_mod_eq h]
  · simp [h]
private lemma sourceTerm_weighted_antitone {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
    AntitoneOn
      (fun s => s * (if n % 2 = N % 2 then suzukiLayer 1 β n s else 0))
      (parityDomain β N) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, if_true]
    have hn := weighted_antitoneOn_parityDomain hβ n
    rw [parityDomain_eq_of_mod_eq h] at hn
    intro s hs t ht hst
    simpa only [← layer_eq_suzukiLayer] using hn hs ht hst
  · simp only [h, if_false, mul_zero]
    intro s hs t ht hst
    exact le_rfl
private lemma sourceTerm_antitone {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
    AntitoneOn
      (fun s => if n % 2 = N % 2 then suzukiLayer 1 β n s else 0)
      (parityDomain β N) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, if_true]
    have hn := antitoneOn_parityDomain hβ n
    rw [parityDomain_eq_of_mod_eq h] at hn
    intro s hs t ht hst
    simpa only [← layer_eq_suzukiLayer] using hn hs ht hst
  · simp only [h, if_false]
    intro s hs t ht hst
    exact le_rfl
/-- Proposition 9.3, κ=1: the finite source layer is continuous on its exact
Suzuki parity domain. -/
private theorem finiteSourceLayer_continuousOn_parityDomain {β : ℝ} (hβ : 1 < β)
    (N : ℕ) : ContinuousOn (finiteSourceLayer 1 β N) (parityDomain β N) := by
  classical
  unfold finiteSourceLayer
  exact continuousOn_finsetSum _ fun n _ => sourceTerm_continuousOn hβ N n
/-- Proposition 9.3, κ=1: finite source layers are nonnegative on their exact
Suzuki parity domains. -/
private theorem finiteSourceLayer_nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β)
    (N : ℕ) {s : ℝ} (hs : s ∈ parityDomain β N) :
    0 ≤ finiteSourceLayer 1 β N s := by
  unfold finiteSourceLayer
  exact Finset.sum_nonneg fun n _ => sourceTerm_nonneg hβ N n hs
/-- Proposition 9.3, κ=1: the source-weighted finite layer is antitone on the
exact parity domain. -/
private theorem finiteSourceLayer_weighted_antitoneOn_parityDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    AntitoneOn (fun s => s * finiteSourceLayer 1 β N s) (parityDomain β N) := by
  intro s hs t ht hst
  unfold finiteSourceLayer
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ =>
    sourceTerm_weighted_antitone hβ N n hs ht hst
/-- Proposition 9.3, κ=1: the finite source layer itself is antitone on the
exact parity domain. -/
private theorem finiteSourceLayer_antitoneOn_parityDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    AntitoneOn (finiteSourceLayer 1 β N) (parityDomain β N) := by
  intro s hs t ht hst
  unfold finiteSourceLayer
  exact Finset.sum_le_sum fun n _ => sourceTerm_antitone hβ N n hs ht hst
end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end

section
open scoped Classical BigOperators
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
set_option maxHeartbeats 800000
private theorem suzuki_suffix_product_split
    (S : BoundingSieve) {p : ℕ} {v z : ℝ}
    (hpv : (p : ℝ) < v) (hvz : v ≤ z) :
    (∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) =
      (∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < v), (1 - S.nu q)⁻¹) *
      suzukiLocalRatio S v z := by
  classical
  let A := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => p ≤ q ∧ (q : ℝ) < v)
  let B := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => v ≤ (q : ℝ) ∧ (q : ℝ) < z)
  let C := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z)
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hqA hqB
    have hA := Finset.mem_filter.mp hqA
    have hB := Finset.mem_filter.mp hqB
    exact (not_lt_of_ge hB.2.1) hA.2.2
  have hcup : A ∪ B = C := by
    ext q
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hq, hpq, hqv⟩ | ⟨hq, hvq, hqz⟩)
      · exact ⟨hq, hpq, hqv.trans_le hvz⟩
      · exact ⟨hq, by exact_mod_cast (le_trans (le_of_lt hpv) hvq), hqz⟩
    · rintro ⟨hq, hpq, hqz⟩
      by_cases hqv : (q : ℝ) < v
      · exact Or.inl ⟨hq, hpq, hqv⟩
      · exact Or.inr ⟨hq, le_of_not_gt hqv, hqz⟩
  unfold suzukiLocalRatio
  change (∏ q ∈ C, (1 - S.nu q)⁻¹) =
    (∏ q ∈ A, (1 - S.nu q)⁻¹) * (∏ q ∈ B, (1 - S.nu q)⁻¹)
  rw [← hcup, Finset.prod_union hdis]
/-- Exact factorization used in Suzuki's proof of Lemma 8.7. -/
private theorem suzukiLemmaEightSevenPrimeSum_eq_localRatio_mul
    (S : BoundingSieve) (D w v z : ℝ) (H : ℝ → ℝ) (hvz : v ≤ z) :
    suzukiLemmaEightSevenPrimeSum S D w v z H =
      suzukiLocalRatio S v z * suzukiLemmaEightSixPrimeSum S D w v H := by
  classical
  unfold suzukiLemmaEightSevenPrimeSum suzukiLemmaEightSixPrimeSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpv := (Finset.mem_filter.mp hp).2.2
  rw [suzuki_suffix_product_split S hpv hvz]
  ring
private theorem suzukiLocalRatio_nonneg
    (S : BoundingSieve) (v z : ℝ) : 0 ≤ suzukiLocalRatio S v z := by
  classical
  unfold suzukiLocalRatio
  apply Finset.prod_nonneg
  intro p hp
  have hpS := (Finset.mem_filter.mp hp).1
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
  exact inv_nonneg.mpr (sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le)
private theorem exponent_pos_of_two_le_rpow
    {D x a : ℝ} (hD : 1 < D) (hx : 2 ≤ x) (ha : x = D ^ (1 / a)) :
    0 < a := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) hx
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have halog : Real.log x = Real.log D / a := by
    rw [ha, Real.log_rpow hD0]
    ring
  have hdiv : 0 < Real.log D / a := halog ▸ hlogx
  rcases (div_pos_iff.mp hdiv) with h | h
  · exact h.2
  · exact False.elim ((not_lt_of_ge hlogD.le) h.1)
private theorem coordinate_orders
    {D z v w s τ σ : ℝ}
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ)) :
    0 < s ∧ 0 < τ ∧ 0 < σ ∧ s ≤ τ ∧ τ ≤ σ := by
  have hs := exponent_pos_of_two_le_rpow hD hz2 hz
  have hτ := exponent_pos_of_two_le_rpow hD hv2 hv
  have hσ := exponent_pos_of_two_le_rpow hD hw2 hw
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogs : Real.log z = Real.log D / s := by
    rw [hz, Real.log_rpow hD0]
    ring
  have hlogτ : Real.log v = Real.log D / τ := by
    rw [hv, Real.log_rpow hD0]
    ring
  have hlogσ : Real.log w = Real.log D / σ := by
    rw [hw, Real.log_rpow hD0]
    ring
  have hw0 : 0 < w := lt_of_lt_of_le (by norm_num) hw2
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv2
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz2
  have hlog_wv : Real.log w ≤ Real.log v :=
    Real.strictMonoOn_log.monotoneOn hw0 hv0 hwv
  have hlog_vz : Real.log v ≤ Real.log z :=
    Real.strictMonoOn_log.monotoneOn hv0 hz0 hvz
  have hsτ : s ≤ τ := by
    rw [hlogτ, hlogs] at hlog_vz
    have hmul := (div_le_div_iff₀ hτ hs).mp hlog_vz
    nlinarith
  have hτσ : τ ≤ σ := by
    rw [hlogσ, hlogτ] at hlog_wv
    have hmul := (div_le_div_iff₀ hσ hτ).mp hlog_wv
    nlinarith
  exact ⟨hs, hτ, hσ, hsτ, hτσ⟩
/-- Suzuki Lemma 8.7, specialized to sieve dimension one (`κ = 1`).
The sum is over the middle range `w ≤ p < v`, but retains the suffix ratio
`V(p)/V(z)`.  The error is exactly `6 K² H(τ) / log w * (τ/s)`. -/
private theorem suzukiLemmaEightSevenDimensionOne
    {S : BoundingSieve} {D z v w s τ σ K : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hHcont : Continuous H)
    (hH0 : ∀ t ∈ Set.Icc τ σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc τ σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z H ≤
      (1 / s) * (∫ t in τ..σ, H t) +
        (6 * K ^ 2 * H τ / Real.log w) * (τ / s) := by
  have hord := coordinate_orders hD hz2 hv2 hw2 hwv hvz hz hv hw
  rcases hord with ⟨hs, hτ, hσ, hsτ, hτσ⟩
  have h86 := suzukiLemmaEightSixDimensionOne hD hw2 hτ hτσ hv hw
    hHcont hH0 hHt (show 0 ≤ K by linarith) hlocal
  have hratio0 := suzukiLocalRatio_nonneg S v z
  have hfac := suzukiLemmaEightSevenPrimeSum_eq_localRatio_mul S D w v z H hvz
  rw [hfac]
  calc
    suzukiLocalRatio S v z * suzukiLemmaEightSixPrimeSum S D w v H ≤
        suzukiLocalRatio S v z *
          ((1 / τ) * (∫ t in τ..σ, H t) + 2 * K * H τ / Real.log w) :=
      mul_le_mul_of_nonneg_left h86 hratio0
    _ ≤ (1 / s) * (∫ t in τ..σ, H t) +
        (6 * K ^ 2 * H τ / Real.log w) * (τ / s) := by
      let I : ℝ := ∫ t in τ..σ, H t
      have hw1 : 1 < w := lt_of_lt_of_le (by norm_num) hw2
      have hv1 : 1 < v := lt_of_lt_of_le (by norm_num) hv2
      have hlogw : 0 < Real.log w := Real.log_pos hw1
      have hlogv : 0 < Real.log v := Real.log_pos hv1
      have hHτ0 : 0 ≤ H τ := hH0 τ ⟨le_rfl, hτσ⟩
      have hI0 : 0 ≤ I := by
        dsimp [I]
        exact intervalIntegral.integral_nonneg hτσ hH0
      have hHle : ∀ t ∈ Set.Icc τ σ, H t ≤ H τ := by
        intro t ht
        have ht0 : 0 < t := hτ.trans_le ht.1
        have hHt0 : 0 ≤ H t := hH0 t ht
        have hprod := hHt (show τ ∈ Set.Icc τ σ from ⟨le_rfl, hτσ⟩) ht ht.1
        have hscale : H t * τ ≤ H t * t :=
          mul_le_mul_of_nonneg_left ht.1 hHt0
        have : H t * τ ≤ H τ * τ := by nlinarith
        nlinarith
      have hIle : I ≤ H τ * (σ - τ) := by
        have hmono := intervalIntegral.integral_mono_on hτσ
          (hHcont.intervalIntegrable τ σ)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => H τ) volume τ σ)
          hHle
        simpa [I, mul_comm] using hmono
      have hratio : suzukiLocalRatio S v z ≤
          (τ / s) * (1 + K / Real.log v) := by
        have hloc := hlocal v z hv2 hvz
        unfold suzukiLocalRatio
        calc
          (∏ p ∈ S.prodPrimes.primeFactors.filter
              (fun p : ℕ => v ≤ (p : ℝ) ∧ (p : ℝ) < z),
              (1 - S.nu p)⁻¹) ≤
              Real.log z / Real.log v * (1 + K / Real.log v) := hloc
          _ = (τ / s) * (1 + K / Real.log v) := by
            have hD0 : 0 < D := zero_lt_one.trans hD
            have hlogs : Real.log z = Real.log D / s := by
              rw [hz, Real.log_rpow hD0]
              ring
            have hlogτ : Real.log v = Real.log D / τ := by
              rw [hv, Real.log_rpow hD0]
              ring
            rw [hlogs, hlogτ]
            field_simp [ne_of_gt (Real.log_pos hD)]
      have hB0 : 0 ≤ (1 / τ) * I + 2 * K * H τ / Real.log w := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right hratio hB0
      have hlogv_formula : Real.log v = Real.log D / τ := by
        have hD0 : 0 < D := zero_lt_one.trans hD
        rw [hv, Real.log_rpow hD0]
        ring
      have hlogw_formula : Real.log w = Real.log D / σ := by
        have hD0 : 0 < D := zero_lt_one.trans hD
        rw [hw, Real.log_rpow hD0]
        ring
      have hcross : K / Real.log v * (I / s) ≤
          (K * H τ / Real.log w) * (τ / s) := by
        have hK0 : 0 ≤ K := by linarith
        have hστ : σ - τ ≤ σ := by linarith
        have hIσ : I ≤ H τ * σ :=
          hIle.trans (mul_le_mul_of_nonneg_left hστ hHτ0)
        let C : ℝ := K * τ / (Real.log D * s)
        have hC0 : 0 ≤ C := by
          dsimp [C]
          exact div_nonneg (mul_nonneg hK0 hτ.le)
            (mul_nonneg (Real.log_pos hD).le hs.le)
        have hmulI := mul_le_mul_of_nonneg_left hIσ hC0
        rw [hlogv_formula, hlogw_formula]
        have hs0 : s ≠ 0 := ne_of_gt hs
        have hτ0 : τ ≠ 0 := ne_of_gt hτ
        have hσ0' : σ ≠ 0 := ne_of_gt hσ
        have hlogD0 : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
        calc
          K / (Real.log D / τ) * (I / s) = C * I := by
            dsimp [C]
            field_simp
          _ ≤ C * (H τ * σ) := hmulI
          _ = (K * H τ / (Real.log D / σ)) * (τ / s) := by
            dsimp [C]
            field_simp
      have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
        have h := Real.log_two_gt_d9
        norm_num at h ⊢
        linarith
      have hlog2v : Real.log 2 ≤ Real.log v := by
        exact Real.strictMonoOn_log.monotoneOn (by norm_num)
          (zero_lt_one.trans hv1) hv2
      have hlogv23 : (2 / 3 : ℝ) < Real.log v := hlog2.trans_le hlog2v
      have honeK : 1 + K / Real.log v ≤ 2 * K := by
        have hdiv : K / Real.log v ≤ (3 / 2 : ℝ) * K := by
          rw [div_le_iff₀ hlogv]
          have hK0 : 0 ≤ K := by linarith
          nlinarith
        linarith
      have hA0 : 0 ≤ τ / s := div_nonneg hτ.le hs.le
      have herr0 : 0 ≤ 2 * K * H τ / Real.log w := by positivity
      have herrScale :
          (τ / s) * (1 + K / Real.log v) *
              (2 * K * H τ / Real.log w) ≤
            (4 * K^2 * H τ / Real.log w) * (τ / s) := by
        have hm := mul_le_mul_of_nonneg_left honeK hA0
        have hm' := mul_le_mul_of_nonneg_right hm herr0
        calc
          (τ / s) * (1 + K / Real.log v) *
              (2 * K * H τ / Real.log w) ≤
              ((τ / s) * (2 * K)) * (2 * K * H τ / Real.log w) := hm'
          _ = (4 * K^2 * H τ / Real.log w) * (τ / s) := by ring
      have hcoarse :
          (K * H τ / Real.log w) * (τ / s) +
              (4 * K^2 * H τ / Real.log w) * (τ / s) ≤
            (6 * K^2 * H τ / Real.log w) * (τ / s) := by
        have hunit : 0 ≤ (H τ / Real.log w) * (τ / s) := by positivity
        have hK0 : 0 ≤ K := by linarith
        calc
          (K * H τ / Real.log w) * (τ / s) +
              (4 * K^2 * H τ / Real.log w) * (τ / s) =
              (K + 4 * K^2) * ((H τ / Real.log w) * (τ / s)) := by ring
          _ ≤ (6 * K^2) * ((H τ / Real.log w) * (τ / s)) := by
            apply mul_le_mul_of_nonneg_right _ hunit
            nlinarith
          _ = (6 * K^2 * H τ / Real.log w) * (τ / s) := by ring
      calc
        suzukiLocalRatio S v z *
            ((1 / τ) * I + 2 * K * H τ / Real.log w) ≤
            (τ / s) * (1 + K / Real.log v) *
              ((1 / τ) * I + 2 * K * H τ / Real.log w) := hmul
        _ = (1 / s) * I + K / Real.log v * (I / s) +
              (τ / s) * (1 + K / Real.log v) *
                (2 * K * H τ / Real.log w) := by
              field_simp
        _ ≤ (1 / s) * I +
              (K * H τ / Real.log w) * (τ / s) +
              (4 * K^2 * H τ / Real.log w) * (τ / s) := by
            nlinarith
        _ ≤ (1 / s) * I +
              (6 * K^2 * H τ / Real.log w) * (τ / s) := by
            linarith
        _ = _ := rfl
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open Set
noncomputable section
private theorem suzukiParityDomainOne_upperClosed {β : ℝ} {N : ℕ} :
    ∀ {x y : ℝ}, x ∈ suzukiParityDomainOne β N → x ≤ y →
      y ∈ suzukiParityDomainOne β N := by
  intro x y hx hxy
  by_cases hpar : N % 2 = 1
  · simp [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar] at hx ⊢
    exact hx.trans_le hxy
  · have hzero : N % 2 = 0 := by omega
    simp [suzukiParityDomainOne, KappaOneModel.parityDomain, hzero] at hx ⊢
    exact hx.trans hxy
@[simp] private theorem finiteSourceLayerOneClamp_eq_of_le
    (β : ℝ) (N : ℕ) {s t : ℝ} (hst : s ≤ t) :
    finiteSourceLayerOneClamp β N s t = finiteSourceLayer 1 β N t := by
  simp [finiteSourceLayerOneClamp, max_eq_right hst]
/-- The clamp is globally continuous once its lower endpoint lies in the exact
source parity domain. -/
private theorem finiteSourceLayerOneClamp_continuous
    {β s : ℝ} (hβ : 1 < β) (N : ℕ)
    (hsdom : s ∈ suzukiParityDomainOne β N) :
    Continuous (finiteSourceLayerOneClamp β N s) := by
  unfold finiteSourceLayerOneClamp
  apply (finiteSourceLayer_continuousOn_parityDomain hβ N).comp_continuous
    (continuous_const.max continuous_id)
  intro t
  exact suzukiParityDomainOne_upperClosed hsdom (le_max_left s t)
end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end

section
open scoped Classical BigOperators
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open SuzukiFiniteContinuousLayers
set_option maxHeartbeats 800000
@[simp] private theorem finiteSourceLayerShiftClamp_eq_of_le
    (β : ℝ) (M : ℕ) {τ t : ℝ} (hτt : τ ≤ t) :
    finiteSourceLayerShiftClamp β M τ t = finiteSourceLayer 1 β M (t - 1) := by
  unfold finiteSourceLayerShiftClamp
  rw [finiteSourceLayerOneClamp_eq_of_le β M (by linarith)]
private theorem shifted_parityDomain_mono
    {β x y : ℝ} {M : ℕ}
    (hx : x - 1 ∈ suzukiParityDomainOne β M) (hxy : x ≤ y) :
    y - 1 ∈ suzukiParityDomainOne β M := by
  by_cases hpar : M % 2 = 1
  · simp only [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar,
      if_true, Set.mem_Ioi] at hx ⊢
    linarith
  · simp only [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar,
      if_false, Set.mem_Ici] at hx ⊢
    linarith
/-- The shifted clamp supplies exactly the global continuity, nonnegativity,
and `t H(t)` antitonicity required by Lemma 8.7. -/
private theorem finiteSourceLayerShiftClamp_lemmaEightSeven_conditions
    {β τ σ : ℝ} (hβ : 1 < β) (M : ℕ)
    (hτdom : τ - 1 ∈ suzukiParityDomainOne β M) (_hτσ : τ ≤ σ) :
    Continuous (finiteSourceLayerShiftClamp β M τ) ∧
      (∀ t ∈ Set.Icc τ σ, 0 ≤ finiteSourceLayerShiftClamp β M τ t) ∧
      AntitoneOn (fun t => finiteSourceLayerShiftClamp β M τ t * t)
        (Set.Icc τ σ) := by
  have hcont0 := finiteSourceLayerOneClamp_continuous hβ M hτdom
  have hcont : Continuous (finiteSourceLayerShiftClamp β M τ) := by
    unfold finiteSourceLayerShiftClamp
    exact hcont0.comp (continuous_id.sub continuous_const)
  refine ⟨hcont, ?_, ?_⟩
  · intro t ht
    rw [finiteSourceLayerShiftClamp_eq_of_le β M ht.1]
    exact finiteSourceLayer_nonneg_on_parityDomain hβ M
      (shifted_parityDomain_mono hτdom ht.1)
  · intro x hx y hy hxy
    change finiteSourceLayerShiftClamp β M τ y * y ≤
      finiteSourceLayerShiftClamp β M τ x * x
    rw [finiteSourceLayerShiftClamp_eq_of_le β M hx.1,
      finiteSourceLayerShiftClamp_eq_of_le β M hy.1]
    have hxdom := shifted_parityDomain_mono hτdom hx.1
    have hydom := shifted_parityDomain_mono hτdom hy.1
    have hw := finiteSourceLayer_weighted_antitoneOn_parityDomain hβ M
      hxdom hydom (by linarith : x - 1 ≤ y - 1)
    have hu := finiteSourceLayer_antitoneOn_parityDomain hβ M
      hxdom hydom (by linarith : x - 1 ≤ y - 1)
    nlinarith
/-- Lemma 8.7 instantiated with Suzuki's preceding finite source layer
`H(t)=T_{N-1}(t-1)`.  The only extra analytic device is the global clamp,
which disappears from the prime sum, integral, and endpoint value. -/
private theorem suzukiLemmaEightSeven_finiteSourceLayer_shift
    {S : BoundingSieve} {D z v w s τ σ K β : ℝ} {N : ℕ}
    (hβ : 1 < β)
    (hτdom : τ - 1 ∈ suzukiParityDomainOne β (N - 1))
    (hτσ : τ ≤ σ)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
      (1 / s) * (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) +
        (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
          Real.log w) * (τ / s) := by
  let H : ℝ → ℝ := finiteSourceLayerShiftClamp β (N - 1) τ
  obtain ⟨hcont, hnonneg, hanti⟩ :=
    finiteSourceLayerShiftClamp_lemmaEightSeven_conditions hβ (N - 1) hτdom hτσ
  have h87 := suzukiLemmaEightSevenDimensionOne hD hz2 hv2 hw2 hwv hvz
    hz hv hw hcont hnonneg hanti hK hlocal
  have hτpos : 0 < τ := by
    have hprevpos : 0 < τ - 1 :=
      KappaOneModel.closedDomain_pos hβ
        (KappaOneModel.parityDomain_subset_closedDomain β (N - 1) hτdom)
    linarith
  have hcoord : ∀ x ∈ Set.Icc w v,
      Real.log D / Real.log x ∈ Set.Icc τ σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hτpos hτσ hv hw hx
  have hprime : suzukiLemmaEightSevenPrimeSum S D w v z H =
      suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
    unfold suzukiLemmaEightSevenPrimeSum
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have ht := hcoord (p : ℝ) ⟨hp'.1, hp'.2.le⟩
    rw [show H (Real.log D / Real.log p) =
        finiteSourceLayer 1 β (N - 1) (Real.log D / Real.log p - 1) by
      exact finiteSourceLayerShiftClamp_eq_of_le β (N - 1) ht.1]
  have hint : (∫ t in τ..σ, H t) =
      ∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hτσ]
    intro t ht
    exact finiteSourceLayerShiftClamp_eq_of_le β (N - 1) ht.1
  rw [hprime, hint,
    finiteSourceLayerShiftClamp_eq_of_le β (N - 1) le_rfl] at h87
  exact h87
end MathlibNt.SieveTheory.SwitchingPrinciple
end

open scoped Classical BigOperators
open MeasureTheory Set
open MathlibNt
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple

open SuzukiFiniteContinuousLayers
set_option maxHeartbeats 800000

theorem _root_.P2MRelease.sol_MathlibNt_SieveTheory_SwitchingPrinciple_SuzukiLemma144KappaOne_sigma11_finiteSourceLayer_lemma8_7
    {S : BoundingSieve} {D z v w s τ σ K β : ℝ} {N : ℕ}
    (hβ : 1 < β)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hτσ : τ ≤ σ)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
      (1 / s) * (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) +
        (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
          Real.log w) * (τ / s) := by
  exact suzukiLemmaEightSeven_finiteSourceLayer_shift
    hβ hτdom hτσ hD hz2 hv2 hw2 hwv hvz hz hv hw hK hlocal
