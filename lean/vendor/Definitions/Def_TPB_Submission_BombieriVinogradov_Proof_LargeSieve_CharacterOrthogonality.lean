/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Proof_LargeSieve_CharacterOrthogonality`, Prove2Me definition 705a9cec-53d3-5f39-aeec-24b7a22c956d
  https://prove2.me/api/v1/definitions/705a9cec-53d3-5f39-aeec-24b7a22c956d
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:17 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
noncomputable local instance unitFintype (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
end BombieriVinogradov.LargeSieve
end
end
