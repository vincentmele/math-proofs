/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights`, Prove2Me definition 93e373f2-ccad-5c92-9d63-ee049705500f
  https://prove2.me/api/v1/definitions/93e373f2-ccad-5c92-9d63-ee049705500f
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:51 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:51 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic
import Mathlib.Tactic.Linarith

section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
/-- A coefficient sequence has upper-sieve level support when it vanishes on
divisors of `P` outside the strict natural-number level `D`. -/
def HasUpperLevelSupport (P D : ℕ) (muPlus : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, d ∣ P → ¬d < D → muPlus d = 0
/-- The upper Möbius condition restricted to divisors of a fixed finite prime
product.  This is the exact amount of positivity used by a finite sieve. -/
def IsUpperMoebiusOn (P : ℕ) (muPlus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P →
    (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, muPlus d
/-- The lower Möbius condition needed by a sieve with the *fixed* finite
product `P`.  Requiring it for all natural numbers, as `IsLowerMoebius` does,
is unnecessarily strong for a finite sieve. -/
def IsLowerMoebiusOn (P : ℕ) (muMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P →
    ∑ d ∈ n.divisors, muMinus d ≤ if n = 1 then 1 else 0
/-- A coefficient sequence has level support if it vanishes outside the
divisors below the level. -/
def HasLowerLevelSupport (P D : ℕ) (muMinus : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, d ∣ P → ¬ d < D → muMinus d = 0
/-- The standard lower Rosser test on a finite set of distinct primes.  For a
prime `p` in an even position of the decreasing list, the filter is precisely
the prefix `p₁,…,p₂l`; thus its test is
`p₁⋯p₂l₋₁ * p₂l^3 < D`. -/
def LowerRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D
/-- The lower Rosser test for the prime factors of a natural number. -/
def LowerRosserAdmissible (D d : ℕ) : Prop :=
  LowerRosserAdmissibleSet D d.primeFactors
noncomputable def lowerRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ LowerRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0
/-- The explicit finite lower Rosser/Jurkat coefficient.  The `d < D` clause
is part of the finite-level convention; the source admissibility test is
`LowerRosserAdmissible`. -/
noncomputable def lowerRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ LowerRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0
/-- The odd lower-Rosser boundary exposed when a new least prime is inserted. -/
def LowerRosserBoundarySet (D q : ℕ) (s : Finset ℕ) : Prop :=
  ¬Even s.card ∧
    s.prod id < D ∧ LowerRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      LowerRosserAdmissibleSet D (insert q s))
/-- The finite lower Rosser density sum over subsets of a prescribed prime set.
This is the lower-sieve counterpart of `upperRosserSetDensitySum`. -/
noncomputable def lowerRosserSetDensitySum
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.powerset, lowerRosserSetWeight D s * ∏ p ∈ s, nu p
/-- The lower Rosser density on the relative Euler-product scale. -/
noncomputable def lowerRosserSetRelativeDensity
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : ℝ :=
  lowerRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p)
/-- The cubic-boundary mass lost when the new least prime `q` is inserted. -/
noncomputable def lowerRosserBoundaryMass
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.powerset.filter (fun s ↦
      ¬Even s.card ∧ s.prod id < D ∧
        LowerRosserAdmissibleSet D s ∧ D ≤ s.prod id * q ^ 3),
    ∏ p ∈ s, nu p
/-- The total (unnormalized) boundary loss in a finite sequence of least-prime
insertions. Earlier losses are multiplied by all Euler factors inserted later. -/
noncomputable def lowerRosserBoundaryAccum
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : List ℕ → ℝ
  | [] => 0
  | q :: qs =>
      (1 - nu q) * lowerRosserBoundaryAccum nu D P qs +
        nu q * lowerRosserBoundaryMass nu D q (qs.foldr insert P)
/-- A finite Rosser certificate is the combinatorial toggle-min conclusion:
even admissible subsets inject into odd admissible subsets.  Its consequence
is exactly the lower divisor-sum inequality needed by `BoundingSieve`. -/
def IsLowerRosserCertificate (P D : ℕ) : Prop :=
  IsLowerMoebiusOn P (lowerRosserWeight P D)
end MathlibNt.SieveTheory.LinearSieve
end
