/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Strip_SurvivorSpec`, Prove2Me definition 01ab2846-362d-5669-87ed-7ec0a3332b49
  https://prove2.me/api/v1/definitions/01ab2846-362d-5669-87ed-7ec0a3332b49
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:37 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Strip_Spec
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Topology.Algebra.InfiniteSum.Real

section
namespace Strip.Survivor
open Finset Real Filter Classical
noncomputable section
def keep (X p : ℕ) := (2*X+2)^3 < (p+2).minFac^11
def rows (X : ℕ) := (primes X).filter (keep X)
def classSize (X d : ℕ) := ∑ p ∈ primes X, if d ∣ p+2 then (1:ℝ) else 0
def mean (X d : ℕ) := (d.totient:ℝ)⁻¹ * (primes X).card
def remainder (X d : ℕ) := classSize X d - mean X d
def low (X : ℕ) (θ : ℝ) :=
  (Icc 1 X).filter fun (d : ℕ) => Odd d ∧ (d:ℝ) ≤ (X:ℝ)^θ
def smallError (X : ℕ) (θ : ℝ) := ∑ d ∈ low X θ, |remainder X d|
end
end Strip.Survivor
end
