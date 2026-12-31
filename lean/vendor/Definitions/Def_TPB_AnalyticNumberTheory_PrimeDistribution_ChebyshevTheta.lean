/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_AnalyticNumberTheory_PrimeDistribution_ChebyshevTheta`, Prove2Me definition 34f4397b-51a9-530c-a0df-f3043f8de1f4
  https://prove2.me/api/v1/definitions/34f4397b-51a9-530c-a0df-f3043f8de1f4
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:15 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:15 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Batteries.Tactic.Lemma
import Definitions.Def_TPB_AnalyticNumberTheory_PrimeDistribution_PrimeNumberTheorem
import Mathlib.Algebra.Group.Support
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombinationPrime
import Mathlib.Topology.ContinuousMap.Bounded.Basic

section
section
open Asymptotics Filter Real
/-- `√x · log x = o(x)` as `x → ∞`. -/
lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this
end
namespace AnalyticNumberTheory.PrimeDistribution
open Asymptotics Filter Real
open scoped Chebyshev
/-- A coarser theta estimate in the form used by partial summation. -/
theorem chebyshevTheta_error :
    (Chebyshev.theta - id) =O[atTop] fun x : ℝ => x / log x := by
  obtain ⟨c, hc, hpsi⟩ := chebyshevPsi_medium_error
  have hlog : ∀ᶠ x : ℝ in atTop, log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (Real.log_pos hx).ne'
  have hsqrt : sqrt =o[atTop] fun x : ℝ => x / log x := by
    apply (isLittleO_mul_iff_isLittleO_div (f := log) (g := sqrt) (h := id) hlog).mp
    simpa [mul_comm] using isLittleO_sqrt_mul_log
  have hpow :
      (fun x : ℝ => (log x ^ ((1 : ℝ) / 10)) ^ (-10 : ℝ))
        =ᶠ[atTop] fun x => log x ^ (-1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [← Real.rpow_mul (Real.log_nonneg hx)]
    norm_num
  have hdecay :
      (fun x : ℝ => exp (-c * log x ^ ((1 : ℝ) / 10)))
        =o[atTop] fun x => log x ^ (-1 : ℝ) := by
    exact
      ((isLittleO_exp_neg_mul_rpow_atTop hc (-10)).comp_tendsto
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_log_atTop)).congr'
        (Eventually.of_forall fun _ => rfl) hpow
  have hmedium :
      (fun x : ℝ => x * exp (-c * log x ^ ((1 : ℝ) / 10)))
        =o[atTop] fun x => x / log x := by
    simpa [Real.rpow_neg_one, div_eq_mul_inv] using
      (isBigO_refl id atTop).mul_isLittleO hdecay
  have hpsi' : (Chebyshev.psi - id) =O[atTop] fun x : ℝ => x / log x :=
    hpsi.trans hmedium.isBigO
  have hdelta : (Chebyshev.psi - Chebyshev.theta) =O[atTop]
      fun x : ℝ => x / log x :=
    Chebyshev.isBigO_psi_sub_theta_sqrt.trans hsqrt.isBigO
  calc
    Chebyshev.theta - id =
        (Chebyshev.psi - id) - (Chebyshev.psi - Chebyshev.theta) := by
      funext x
      simp only [Pi.sub_apply, id_eq]
      ring
    _ =O[atTop] fun x : ℝ => x / log x := hpsi'.sub hdelta
/-- The endpoint error in the Abel formula for reciprocal-prime sums. -/
theorem chebyshevTheta_endpoint_error :
    (fun x : ℝ => (Chebyshev.theta x - x) / (x * log x)) =O[atTop]
      fun x : ℝ => 1 / (log x) ^ 2 := by
  have hkernel : (fun x : ℝ => (x * log x)⁻¹) =O[atTop]
      fun x : ℝ => (x * log x)⁻¹ :=
    isBigO_refl _ _
  have h := chebyshevTheta_error.mul hkernel
  refine h.congr' ?_ ?_
  · exact Eventually.of_forall fun x => by simp [div_eq_mul_inv]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog : log x ≠ 0 := (Real.log_pos hx).ne'
    field_simp
end AnalyticNumberTheory.PrimeDistribution
end
