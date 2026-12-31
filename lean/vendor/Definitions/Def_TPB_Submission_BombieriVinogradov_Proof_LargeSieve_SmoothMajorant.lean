/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Proof_LargeSieve_SmoothMajorant`, Prove2Me definition ebce2108-e55a-51de-8a41-da27917f0ee9
  https://prove2.me/api/v1/definitions/ebce2108-e55a-51de-8a41-da27917f0ee9
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:18 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Farey
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_FareyRow
import Definitions.Def_TPB_Submission_BombieriVinogradov_Proof_LargeSieve_Fejer
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

section
set_option autoImplicit false
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
/-- The two-window additive phase matrix. -/
def doubledPhaseMatrix {ι : Type*} (L : Nat) (x : ι -> Real)
    (r : Fin L × Fin L) (i : ι) : Complex :=
  additivePhase ((r.1 : Nat) * x i) * additivePhase (-((r.2 : Nat) * x i))
/-- The dual additive sum at one nonnegative frequency. -/
def fareyDualSample {Q : Nat} (b : FareyIndex Q -> Complex) (n : Nat) : Complex :=
  ∑ i ∈ fareyIndices Q,
    additivePhase ((n : Real) * (fareyValue i : Real)) * b i
/-- Embed an original frequency and one averaging shift into the doubled window. -/
def doubledWindowEmbedding (N : Nat) :
    Fin N × Fin N -> Fin (2 * N) × Fin (2 * N) := fun p =>
  (⟨p.1.1 + p.2.1, by omega⟩, ⟨p.2.1, by omega⟩)
/-- The coefficient-side additive sum at one Farey point. -/
def fareyAdditiveSample {Q : Nat} (a : Nat -> Complex) (N : Nat)
    (i : FareyIndex Q) : Complex :=
  ∑ n ∈ range N,
    a n * additivePhase ((n : Real) * (fareyValue i : Real))
end BombieriVinogradov.LargeSieve
end
end
