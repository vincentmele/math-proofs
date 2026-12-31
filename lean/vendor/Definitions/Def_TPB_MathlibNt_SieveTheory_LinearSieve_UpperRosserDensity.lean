/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_UpperRosserDensity`, Prove2Me definition ec36fb09-e19a-5497-8303-28961e797679
  https://prove2.me/api/v1/definitions/ec36fb09-e19a-5497-8303-28961e797679
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:53 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:53 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_RosserChains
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
/-- The finite upper Rosser density sum over subsets of a prescribed prime set. -/
noncomputable def upperRosserSetDensitySum
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.powerset, upperRosserSetWeight D s * ∏ p ∈ s, nu p
/-- Canonical decreasing-list representatives of all boundary subsets of `P`.
Unlike a powerset, this carrier exposes the chain length and indexed prefixes
used by the Buchstab iteration. -/
noncomputable def upperRosserBoundaryChains
    (D q : ℕ) (P : Finset ℕ) : Finset (List ℕ) :=
  (P.powerset.filter (UpperRosserBoundarySet D q)).image
    (fun s => s.sort (· ≥ ·))
/-- The selected density mass of upper Rosser boundary chains of exact length
`2k`.  This is the discrete quantity compared depth-by-depth with
`upperRosserBoundaryMassAux`. -/
noncomputable def upperRosserBoundaryChainsFixedDepthDensity
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ l ∈ (upperRosserBoundaryChains D q P).filter
      (fun l => l.length = 2 * k),
    (l.map nu).prod
/-- The exact fixed-depth boundary density on the relative Euler-product scale.
Keeping the quotient intact is essential in the depth tail: replacing its
denominator by a pointwise local-product majorant loses the full sieve-product
factor required by the fundamental lemma. -/
noncomputable def upperRosserBoundaryChainsFixedDepthRelativeDensity
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  upperRosserBoundaryChainsFixedDepthDensity nu D q P k /
    ∏ p ∈ P, (1 - nu p)
/-- The explicit finite upper Rosser coefficient, with the standard odd-position
Rosser admissibility test and strict level support built into its definition. -/
noncomputable def upperRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ UpperRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0
/-- The finite upper Rosser certificate is precisely the upper-Möbius condition
on divisors of the chosen squarefree prime product. -/
def IsUpperRosserCertificate (P D : ℕ) : Prop :=
  IsUpperMoebiusOn P (upperRosserWeight P D)
end MathlibNt.SieveTheory.LinearSieve
end
