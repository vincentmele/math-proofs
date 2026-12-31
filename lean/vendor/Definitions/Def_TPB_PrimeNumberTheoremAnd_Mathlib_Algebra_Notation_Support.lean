/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_PrimeNumberTheoremAnd_Mathlib_Algebra_Notation_Support`, Prove2Me definition de811cad-0d9e-5f10-9b87-3da483c0fff3
  https://prove2.me/api/v1/definitions/de811cad-0d9e-5f10-9b87-3da483c0fff3
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:53 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:53 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Algebra.Notation.Support

section
namespace Function
variable {α : Type*} [Zero α]
theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp
theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id
end Function
end
