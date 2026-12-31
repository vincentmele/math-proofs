/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_LeanLabBV_PNTPort_DirichletZF_Page`, Prove2Me definition b5abddec-8bd1-5004-bad8-3b62f0bedfe1
  https://prove2.me/api/v1/definitions/b5abddec-8bd1-5004-bad8-3b62f0bedfe1
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-22 13:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-22 13:31 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_LogDeriv
import Batteries.Tactic.Lemma
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-!
# At most one zero of `L(s, χ)` close to `s = 1`, uniformly in the modulus

Lab proof, unit U-5110. AI wrote this file. Known mathematics, the Landau-Page step behind
the exceptional zero, no cited input; `ShiftZeroBound` comes from the ported StrongPNT file,
Apache-2.0, the PrimeNumberTheoremAnd contributors.

With `L_N = log B(0) = log(6NZ)`, there is an absolute `c > 0` such that for every
non-principal `χ` mod `N` the zeros `β + iγ` of `L(s, χ)` with `β ≥ 1 - c/L_N` and
`|γ| ≤ c/L_N` number at most one, counted with multiplicity: `page_count`, and
`page_two_zeros`, two distinct zeros cannot both lie in the box. The proof is the positivity of
`-ζ'/ζ(σ) - Re L'/L(σ, χ) = ∑ Λ(n)(1 + Re χ(n)) n^{-σ}` against the Borel-Caratheodory sum
over zeros.
-/

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter Metric Classical

open scoped LSeries.notation

variable {N : ℕ} [NeZero N]

/-- The zeros of `fShift χ t` within `3/4`, as a finset. -/
noncomputable def Tset {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) : Finset ℂ :=
  (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1) (fShift_finite_zeros hχ t)).toFinset

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP
