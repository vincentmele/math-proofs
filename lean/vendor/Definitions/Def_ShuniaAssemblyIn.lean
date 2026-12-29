/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `ShuniaAssemblyIn`, Prove2Me definition e5284d32-2882-535f-941e-54b5e96dc4a6
  https://prove2.me/api/v1/definitions/e5284d32-2882-535f-941e-54b5e96dc4a6
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 14:56 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 14:56 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly

/-!
# Class-constrained assembly data (Proposition 6.3 of Shunia, *Infinitely many Williams numbers*)

`AssemblyDataIn C X cls` is `AssemblyData C X` together with the requirement that
`p₀` and every prime appearing in the pool, correction list, or pair rows lies in a
prescribed class `cls`. This is the data needed by the class-constrained assembly
(Section 6.7, Proposition 6.3). All fields of `AssemblyData` are inherited unchanged.
-/

namespace ShuniaWilliams

structure AssemblyDataIn (C X : ℝ) (cls : ℕ → Prop) extends AssemblyData C X where
  all_in : cls p₀ ∧ (∀ f ∈ pool, cls f) ∧ (∀ p ∈ corr, cls p) ∧
    (∀ r ∈ blockPrimes pairs corr.length, cls r)

end ShuniaWilliams
