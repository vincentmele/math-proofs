/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `Helfgott_WeightedCounting`, Prove2Me definition efbb429d-4b5d-4867-b8cc-58c6c4781548
  https://prove2.me/api/v1/definitions/efbb429d-4b5d-4867-b8cc-58c6c4781548
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By raresbuhai, published 2026-10-04 20:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-10-04 20:26 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Analysis.Fourier.AddCircle

open scoped BigOperators

namespace Helfgott

noncomputable def expSum (a : ℕ → ℂ) (α : AddCircle (1 : ℝ)) : ℂ :=
  ∑' n : ℕ, a n * fourier (n : ℤ) α

def tripleIndices (N : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)) ×ˢ Finset.range (N + 1)).filter
    (fun t => t.1.1 + t.1.2 + t.2 = N)

noncomputable def tripleCount (a b c : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ t ∈ tripleIndices N, a t.1.1 * b t.1.2 * c t.2

end Helfgott
