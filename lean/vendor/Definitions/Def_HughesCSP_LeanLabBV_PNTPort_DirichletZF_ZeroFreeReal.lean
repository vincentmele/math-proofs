/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_LeanLabBV_PNTPort_DirichletZF_ZeroFreeReal`, Prove2Me definition 47fe58c2-3143-51fd-8f56-44c3bcccdff5
  https://prove2.me/api/v1/definitions/47fe58c2-3143-51fd-8f56-44c3bcccdff5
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
# The zero-free region for every non-principal `χ`, away from the real axis

Lab proof, unit U-5110. AI wrote this file. Known mathematics, no cited input. It uses
`ShiftTwoBound` and `ZeroWindowFinite` from the ported StrongPNT file, Apache-2.0, the
PrimeNumberTheoremAnd contributors.

* `norm_logDeriv_euler_le`: `‖logDeriv(1 - p^{-s})‖ ≤ log p` for a prime `p` and `Re s ≥ 1`;
* `logDeriv_trivChar_sub_zeta`: `‖L'/L(s, χ₀) - ζ'/ζ(s)‖ ≤ log N` for `Re s > 1`, from
  `L(s, χ₀) = ζ(s) ∏_{p | N} (1 - p^{-s})`;
* `trivChar_shiftTwo_bound`: `-Re L'/L(1 + d + 2it, χ₀) ≤ C log |t| + log N`, `|t| ≥ 2`;
* `zero_free_real`: an absolute `c > 0` with `β ≤ 1 - c / log B(γ)` for every zero `β + iγ`,
  `|γ| ≥ 2`, of `L(s, χ)`, `χ` real non-principal;
* `zero_free_nonprincipal`: the same for every non-principal `χ`, `|γ| ≥ 2`.
The range `|γ| < 2` for real `χ`, where an exceptional zero may sit, is not covered.
-/

namespace LeanLabBV.PNTPort.DirichletZF

open Complex Set Filter

/-- One Euler factor of the principal character. -/
noncomputable def Ef (p : ℕ) (s : ℂ) : ℂ := 1 - (p : ℂ) ^ (-s)

/-- `P(s) = ∏_{p | N} (1 - p^{-s})`. -/
noncomputable def Pfac (N : ℕ) : ℂ → ℂ := ∏ p ∈ N.primeFactors, Ef p

end LeanLabBV.PNTPort.DirichletZF

end HughesCSP
