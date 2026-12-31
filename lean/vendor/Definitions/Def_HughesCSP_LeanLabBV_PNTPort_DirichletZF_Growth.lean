/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_LeanLabBV_PNTPort_DirichletZF_Growth`, Prove2Me definition 16e32a3f-a487-5527-9b5f-8b6de2dbdedb
  https://prove2.me/api/v1/definitions/16e32a3f-a487-5527-9b5f-8b6de2dbdedb
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-22 13:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-22 13:23 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-!
# Growth of `L(s, χ)` in the half plane `Re s > 0`, `χ` non-principal

Lab proof, unit U-5110. AI wrote this file. Known mathematics, no cited input.

For a non-principal Dirichlet character `χ` mod `N`:
* `norm_sum_Icc_le`: `‖∑_{1 ≤ k ≤ n} χ(k)‖ ≤ N` for every `n`;
* `LFunction_eq_integral`: `L(s, χ) = s ∫_1^∞ A(t) t^{-s-1} dt` for `Re s > 0`, where
  `A(t) = ∑_{1 ≤ k ≤ t} χ(k)`, by partial summation on `Re s > 1` and the identity theorem;
* `norm_LFunction_le`: `‖L(s, χ)‖ ≤ N ‖s‖ / Re s` for `Re s > 0`.
This is the growth input the Borel-Caratheodory route to a zero-free region needs.
-/

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Finset Filter Asymptotics MeasureTheory Set

open scoped LSeries.notation

variable {N : ℕ}

/-- `A(t) = ∑_{1 ≤ k ≤ t} χ(k)`. -/
noncomputable def A (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊t⌋₊, χ k

/-- The cut off partial sum function, `A` on `(1, ∞)` and `0` elsewhere. -/
noncomputable def g (χ : DirichletCharacter ℂ N) : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (A χ)

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP
