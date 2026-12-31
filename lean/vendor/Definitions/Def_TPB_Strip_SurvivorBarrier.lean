/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Strip_SurvivorBarrier`, Prove2Me definition 8ff9627c-a7d8-5912-b54e-4aa92aea831b
  https://prove2.me/api/v1/definitions/8ff9627c-a7d8-5912-b54e-4aa92aea831b
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:40 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Strip_SurvivorRosser
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Real

section
namespace Strip.Survivor.Barrier
open Finset Real Filter Classical
noncomputable section
def g (q : ℕ) : ℝ := ((q:ℝ)-1)⁻¹
def V (P : Finset ℕ) := ∏ q ∈ P, (1 - g q)
def avg (P : Finset ℕ) (f : Finset ℕ → ℝ) := ∑ s ∈ P.powerset, f s * ∏ q ∈ s, g q
def coef (X : ℕ) (D : Finset ℕ → ℝ) (s : Finset ℕ) :=
  if valid X D s then sign s else 0
def value (X : ℕ) (D : Finset ℕ → ℝ) (P : Finset ℕ) := avg P (coef X D)
def Pair (P : Finset ℕ) (f : Finset ℕ → ℝ) : Prop :=
  ∀ q ∈ P, ∀ s ⊆ P, (∀ r ∈ s, q < r) → f s + f (insert q s) ≤ 0
end
end Strip.Survivor.Barrier
end
