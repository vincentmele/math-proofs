/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_Arithmetic_MertensTheorem`, Prove2Me definition 9691f1af-28c6-574e-b792-e5219a9a1c2c
  https://prove2.me/api/v1/definitions/9691f1af-28c6-574e-b792-e5219a9a1c2c
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:17 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Batteries.Tactic.Lemma
import Definitions.Def_TPB_AnalyticNumberTheory_Mertens_Basic
import Definitions.Def_TPB_AnalyticNumberTheory_Mertens_PartialSummation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Group.Support
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.Exponent
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombinationPrime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Instances.AddCircle.Real

section
namespace MathlibNt.SieveTheory.MertensTheorem
open Filter Real Finset
open scoped Topology
/-- The sum of prime reciprocals: Σ_{p ≤ x} 1/p. -/
noncomputable def primeReciprocalSum (x : ℕ) : ℝ :=
  ((range (x + 1)).filter Nat.Prime).sum (fun p => 1 / (p : ℝ))
/-- The Chen-local reciprocal sum is definitionally the reusable ANT object. -/
theorem primeReciprocalSum_eq_analyticNumberTheory (x : ℕ) :
    primeReciprocalSum x = AnalyticNumberTheory.Mertens.primeReciprocalSum x := rfl
/-- **Mertens' second theorem**: there is a constant B₁ such that
  Σ_{p ≤ x} 1/p = log log x + B₁ + O(1/log x)

This underlies Lemma 1 in the proof of Chen's theorem.
One possible proof uses the prime number theorem and Abel summation,
but the PNT is not necessary: Mertens' theorem also has elementary proofs. -/
theorem mertens_second_theorem :
    ∃ B₁ : ℝ, ∃ C : ℝ,
      ∀ x : ℕ, 2 ≤ x →
        |primeReciprocalSum x - (log (log x) + B₁)| ≤ C / log x := by
  obtain ⟨C, hC, hbound⟩ :=
    AnalyticNumberTheory.Mertens.mertensSecond_nat
  refine ⟨AnalyticNumberTheory.Mertens.mertensSecondConstant, C, ?_⟩
  intro x hx
  simpa only [primeReciprocalSum_eq_analyticNumberTheory] using hbound x hx
/-- The floor of the real power used as an exact natural cutoff. -/
noncomputable def rpowFloor (N : ℕ) (a : ℝ) : ℕ :=
  Nat.floor ((N : ℝ) ^ a)
/-- The reciprocal-prime sum with a test function on logarithmic scale.

The `Ioc` endpoints are literal floors of the real powers.  Thus, when `N ≥ 1`,
membership is exactly `N ^ a < p ∧ p ≤ N ^ b`; no endpoint error is hidden in
the definition. -/
noncomputable def weightedPrimeReciprocalLogSum
    (f : ℝ → ℝ) (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc (rpowFloor N a) (rpowFloor N b)).filter Nat.Prime,
    f (log p / log N) / p
/-- The arithmetic coefficient whose prefix sum is Mertens'
`primeReciprocalSum`. -/
private noncomputable def primeReciprocalCoeff (p : ℕ) : ℝ :=
  if p.Prime then 1 / (p : ℝ) else 0
/-- Derivative of a test function pulled back to logarithmic scale. -/
noncomputable def logScaleDeriv (f' : ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  f' (log t / log N) / (t * log N)
/-- Mertens' prefix with the common, scale-dependent term removed. -/
private noncomputable def normalizedPrimeReciprocalPrefix
    (B : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  primeReciprocalSum (rpowFloor N x) - (log (log (N : ℝ)) + B)
/-- The prime product: Π_{p ≤ x} (1 - 1/p). -/
noncomputable def primeProduct (x : ℕ) : ℝ :=
  ((range (x + 1)).filter Nat.Prime).prod (fun p => 1 - 1 / (p : ℝ))
/-- Local logarithmic correction for each prime p ≥ 2:
|log(1 - 1/p) + 1/p| ≤ 2/p². -/
private lemma log_one_sub_prime_bound {p : ℕ} (hp : p.Prime) :
    |log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)| ≤ 2 / (p : ℝ) ^ 2 := by
  exact AnalyticNumberTheory.Mertens.abs_log_primeFactor_add_le hp
/-- **Order form of Mertens' product formula**: primeProduct x = Θ(1/log x);
there are positive constants c₁, c₂ such that
c₁/log x ≤ Π_{p ≤ x}(1 - 1/p) ≤ c₂/log x.

This weaker version of `mertens_product_formula`, which has the exact constant
e^{-γ}, follows directly from Mertens' second theorem via
-log Π = Σ 1/p + O(1). It does not require the Euler-Mascheroni constant identity.
Proof outline:
  1. log Π = Σ log(1 - 1/p), and |log(1 - 1/p) + 1/p| ≤ 2/p².
  2. Thus -log Π = Σ 1/p + E(x), with
     |E(x)| ≤ Σ 2/p² ≤ 2·Σ_{n≥1} 1/n² < ∞.
  3. Mertens' second theorem gives Σ 1/p = log log x + B₁ + O(1/log x).
  4. Hence Π = exp(-B₁ - δ - E)/log x, where |δ| and |E| are bounded,
     so Π = Θ(1/log x). -/
theorem primeProduct_asymptotic_order :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ x : ℕ, 2 ≤ x →
      c₁ / log x ≤ primeProduct x ∧ primeProduct x ≤ c₂ / log x := by
  obtain ⟨B₁, C₁, hM⟩ := mertens_second_theorem
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hC1 : 0 ≤ C₁ := by
    have hb := hM 2 (by norm_num)
    have hnonneg : 0 ≤ C₁ / log 2 := le_trans (abs_nonneg _) hb
    simpa using (le_div_iff₀ hlog2).mp hnonneg
  -- Convergence of Σ_{n ≥ 1} 1/n² bounds the prime subsum of 2/p².
  have hsum2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num : (1 : ℕ) < 2)
  have hbound : ∃ T : ℝ, 0 ≤ T ∧
      ∀ s : Finset ℕ, s.sum (fun p => 2 / (p : ℝ) ^ 2) ≤ T := by
    refine ⟨2 * ∑' n : ℕ, (1 / (n : ℝ) ^ 2 : ℝ), ?_, ?_⟩
    · exact mul_nonneg (by norm_num) (tsum_nonneg (fun n => by positivity))
    · intro s
      calc
        s.sum (fun p => 2 / (p : ℝ) ^ 2) = 2 * s.sum (fun p => 1 / (p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          congr 1
          ext p
          ring
        _ ≤ 2 * (∑' n : ℕ, (1 / (n : ℝ) ^ 2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left
            (Summable.sum_le_tsum s (fun n _hn => by positivity) hsum2) (by norm_num)
  obtain ⟨T, hT0, hbound⟩ := hbound
  -- Local logarithmic correction at each prime.
  have hlocal : ∀ p : ℕ, p.Prime →
      |log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)| ≤ 2 / (p : ℝ) ^ 2 :=
    by
    intro p hp
    exact log_one_sub_prime_bound hp
  refine ⟨exp (-B₁ - T - C₁ / log 2), exp (-B₁ + T + C₁ / log 2), ?_, ?_⟩
  · exact Real.exp_pos _
  · intro x hx
    have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
    have hlogxpos : 0 < log x := Real.log_pos hx1
    have hprod_pos : 0 < primeProduct x := by
      unfold primeProduct
      exact Finset.prod_pos (fun p hp => by
        have hp' : p.Prime := (mem_filter.mp hp).2
        have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp'.one_lt
        exact sub_pos.mpr ((div_lt_one₀ (lt_trans zero_lt_one hp1)).mpr hp1))
    -- log Π = Σ log(1 - 1/p)
    have hlogprod : log (primeProduct x) =
        ((range (x + 1)).filter Nat.Prime).sum (fun p => log (1 - 1 / (p : ℝ))) := by
      unfold primeProduct
      rw [Real.log_prod]
      intro p hp
      have hp' : p.Prime := (mem_filter.mp hp).2
      have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp'.one_lt
      exact ne_of_gt (sub_pos.mpr
        ((div_lt_one₀ (lt_trans zero_lt_one hp1)).mpr hp1))
    -- E(x) := Σ_{p ≤ x} (-log(1-1/p) - 1/p), |E(x)| ≤ T
    let E : ℝ := ((range (x + 1)).filter Nat.Prime).sum
      (fun p => -log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))
    have hneglog : -log (primeProduct x) = primeReciprocalSum x + E := by
      unfold E primeReciprocalSum
      rw [hlogprod]
      rw [← Finset.sum_neg_distrib]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    have hEabs : |E| ≤ T := by
      unfold E
      calc
        |((range (x + 1)).filter Nat.Prime).sum
            (fun p => -log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))|
            ≤ ((range (x + 1)).filter Nat.Prime).sum
              (fun p => |(-log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))|) :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ((range (x + 1)).filter Nat.Prime).sum (fun p => 2 / (p : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro p hp
            have hp' : p.Prime := (mem_filter.mp hp).2
            have h := hlocal p hp'
            rw [← abs_neg] at h
            rwa [show (-(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) =
                -log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) by ring] at h
        _ ≤ T := hbound _
    -- δ := S(x) - (log log x + B₁), |δ| ≤ C₁/log x
    let δ : ℝ := primeReciprocalSum x - (log (log x) + B₁)
    have hδ_le : |δ| ≤ C₁ / log x := by
      simpa [δ] using (hM x hx)
    have hδ_le2 : |δ| ≤ C₁ / log 2 := by
      have hlelog : log 2 ≤ log x :=
        (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2)
          (by exact_mod_cast (by omega : 0 < x))).2 (by exact_mod_cast hx)
      exact le_trans hδ_le (div_le_div_of_nonneg_left hC1 hlog2 hlelog)
    -- Π = exp(-B₁ - δ - E) / log x
    have hlogP : log (primeProduct x) = -(log (log x) + B₁ + δ + E) := by
      have h1 : -log (primeProduct x) = log (log x) + B₁ + δ + E := by
        rw [hneglog]
        unfold δ
        ring
      linarith only [h1]
    have hP' : primeProduct x = exp (-B₁ - δ - E) / log x := by
      rw [← Real.exp_log hprod_pos]
      have hsplit : -(log (log x) + B₁ + δ + E) = -log (log x) + (-B₁ - δ - E) := by ring
      rw [hlogP, hsplit, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity : 0 < log x)]
      rw [div_eq_mul_inv]
      ring
    -- Bounds: exp(-B₁ - T - C₁/log2) ≤ exp(-B₁-δ-E) ≤ exp(-B₁ + T + C₁/log2).
    have hlower : -B₁ - T - C₁ / log 2 ≤ -B₁ - δ - E := by
      have hδ : δ ≤ |δ| := le_abs_self _
      have hE : E ≤ |E| := le_abs_self _
      linarith only [hδ, hE, hδ_le2, hEabs]
    have hupper : -B₁ - δ - E ≤ -B₁ + T + C₁ / log 2 := by
      have hδ' : -δ ≤ |δ| := neg_le_abs δ
      have hE' : -E ≤ |E| := neg_le_abs E
      linarith only [hδ', hE', hδ_le2, hEabs]
    have hP_low : exp (-B₁ - T - C₁ / log 2) ≤ exp (-B₁ - δ - E) :=
      Real.exp_le_exp.mpr hlower
    have hP_up : exp (-B₁ - δ - E) ≤ exp (-B₁ + T + C₁ / log 2) :=
      Real.exp_le_exp.mpr hupper
    rw [hP']
    constructor
    · exact div_le_div_of_nonneg_right hP_low (le_of_lt hlogxpos)
    · exact div_le_div_of_nonneg_right hP_up (le_of_lt hlogxpos)
/-- Goldbach sieve product V(z, N) = Π_{p < z, p ∤ N} (1 - 1/(p-1)). -/
noncomputable def goldbachSieveProduct (N z : ℕ) : ℝ :=
  ((range z).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N)).prod
    (fun p => 1 - 1 / ((p : ℝ) - 1))
end MathlibNt.SieveTheory.MertensTheorem
end
