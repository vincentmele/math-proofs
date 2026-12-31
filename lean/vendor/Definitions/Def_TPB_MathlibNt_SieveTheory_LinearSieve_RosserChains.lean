/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_RosserChains`, Prove2Me definition 148f866b-016f-5b52-8768-d02a05670a8c
  https://prove2.me/api/v1/definitions/148f866b-016f-5b52-8768-d02a05670a8c
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:52 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:52 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights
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
/-- The standard upper Rosser test on a finite set of distinct primes.  The
test is imposed at odd positions in the decreasing list: at
`p = p_{2l+1}` it says `p₁⋯p_{2l} * p_{2l+1}^3 < D`. -/
def UpperRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D
/-- The upper Rosser test for the prime factors of a natural number. -/
def UpperRosserAdmissible (D d : ℕ) : Prop :=
  UpperRosserAdmissibleSet D d.primeFactors
/-- The upper Rosser coefficient attached to a finite set of distinct primes. -/
noncomputable def upperRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ UpperRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0
/-- The even Rosser boundary exposed when a new least prime is inserted: the
old set is active, but adjoining `q` crosses either the level or an odd-position
Rosser constraint. -/
def UpperRosserBoundarySet (D q : ℕ) (s : Finset ℕ) : Prop :=
  Even s.card ∧
    s.prod id < D ∧ UpperRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      UpperRosserAdmissibleSet D (insert q s))
/-- The ordered odd-chain region underlying one lower Rosser boundary term. -/
def LowerRosserBoundaryChain (D q : ℕ) (l : List ℕ) : Prop :=
  l.SortedGT ∧ ¬Even l.length ∧ l.prod < D ∧
    (∀ i : Fin l.length, ¬Even i.val →
      (l.take i.val).prod * (l.get i) ^ 3 < D) ∧
    D ≤ l.prod * q ^ 3
/-- The explicit ordered-chain region underlying one upper Rosser boundary
term.  This is the finite region that is later reindexed and compared with the
Buchstab nested integrals. -/
def UpperRosserBoundaryChain (D q : ℕ) (l : List ℕ) : Prop :=
  l.SortedGT ∧ Even l.length ∧ l.prod < D ∧
    (∀ i : Fin l.length, Even i.val →
      (l.take i.val).prod * (l.get i) ^ 3 < D) ∧
    D ≤ l.prod * q ^ 3
/-- Canonical decreasing-list representatives of all lower boundary subsets of
`P`; every represented list has odd length. -/
noncomputable def lowerRosserBoundaryChains
    (D q : ℕ) (P : Finset ℕ) : Finset (List ℕ) :=
  (P.powerset.filter (LowerRosserBoundarySet D q)).image
    (fun s => s.sort (· ≥ ·))
/-- The selected density mass of lower Rosser boundary chains at zero-based
pair-depth `k`, i.e. of exact odd length `2*k+1`. -/
noncomputable def lowerRosserBoundaryChainsFixedPairDepth0Density
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ l ∈ (lowerRosserBoundaryChains D q P).filter
      (fun l => l.length = 2 * k + 1),
    (l.map nu).prod
end MathlibNt.SieveTheory.LinearSieve
end
