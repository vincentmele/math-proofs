/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `Helfgott_PrimePowerRemoval`, Prove2Me definition d9bf3229-bd2d-4678-80f8-3e51bbce1541
  https://prove2.me/api/v1/definitions/d9bf3229-bd2d-4678-80f8-3e51bbce1541
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By raresbuhai, published 2026-10-04 20:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-10-04 20:59 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_Helfgott_WeightedCounting
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

open scoped BigOperators

namespace Helfgott

def IsOddPrime (n : ℕ) : Prop := Nat.Prime n ∧ Odd n

noncomputable def badTripleIndices (N : ℕ) : Finset ((ℕ × ℕ) × ℕ) := by
  classical
  exact (tripleIndices N).filter
    (fun t => ¬ (IsOddPrime t.1.1 ∧ IsOddPrime t.1.2 ∧ IsOddPrime t.2))

noncomputable def weightedTripleTerm (a b : ℕ → ℝ) (t : (ℕ × ℕ) × ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt t.1.1 : ℝ) *
    (ArithmeticFunction.vonMangoldt t.1.2 : ℝ) *
    (ArithmeticFunction.vonMangoldt t.2 : ℝ) * (a t.1.1 * a t.1.2 * b t.2)

end Helfgott
