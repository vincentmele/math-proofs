/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_MvDefs`, Prove2Me definition c9171b71-2399-5d11-8bd0-012b86474f28
  https://prove2.me/api/v1/definitions/c9171b71-2399-5d11-8bd0-012b86474f28
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:40 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-!
# Dirichlet polynomials (MeanValue; the paper lines 1062-1065, 1102-1113). Definitions only.

`dpoly N a t = ∑_{1 ≤ n ≤ N} a_n n^{it}`, with `n^{it}` the complex power `(n : ℂ) ^ ((t : ℂ) * Complex.I)`.
`Ps P Pset v t = P^{-1} ∑_{p ∈ Pset} v_p p^{it}` is the prime polynomial of lem:sparse; the character `χ(p)` of
the paper is absorbed in `v_p` (only `|v_p χ(p)| ≤ 1` is used).
-/

namespace ArcsMV

/-- `∑_{1 ≤ n ≤ N} a_n n^{it}`. -/
noncomputable def dpoly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((t : ℂ) * Complex.I)

/-- `P^{-1} ∑_{p ∈ Pset} v_p p^{it}` (lem:sparse). -/
noncomputable def Ps (P : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((P : ℂ))⁻¹ * ∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * Complex.I)

end ArcsMV

end HughesCSP
