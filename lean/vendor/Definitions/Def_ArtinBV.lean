/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `ArtinBV`, Prove2Me definition 83645d5b-b2ea-4509-b7e8-b0992a85c88f
  https://prove2.me/api/v1/definitions/83645d5b-b2ea-4509-b7e8-b0992a85c88f
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By dbenbenn, published 2026-10-08 16:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-10-08 16:41 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib

namespace ArtinPrimitiveRoots

open ArithmeticFunction Finset

/-- The Chebyshev function of a residue class, `ψ(X; q, a) = ∑_{n ≤ X, n ≡ a (mod q)} Λ(n)`. -/
noncomputable def psiAP (X q a : ℕ) : ℝ :=
  ∑ n ∈ (Ioc 0 X).filter (fun n => n ≡ a [MOD q]), Λ n

/-- The twisted Chebyshev function `ψ(X, χ) = ∑_{n ≤ X} Λ(n) χ(n)` of a Dirichlet character `χ`. -/
noncomputable def psiChar {d : ℕ} (χ : DirichletCharacter ℂ d) (X : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 X, (Λ n : ℂ) * χ n

/-- The primitive Dirichlet characters modulo `d` (those of conductor `d`). -/
noncomputable def primChars (d : ℕ) : Finset (DirichletCharacter ℂ d) :=
  univ.filter (fun χ => χ.conductor = d)

/-- The truncation `n ↦ f(n) 1_{n ≤ U}` of an arithmetic function `f`. -/
noncomputable def trunc (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

end ArtinPrimitiveRoots
