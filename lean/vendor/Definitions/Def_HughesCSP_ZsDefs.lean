/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_ZsDefs`, Prove2Me definition 982c2077-8487-5e6c-8f03-7eab82786cab
  https://prove2.me/api/v1/definitions/982c2077-8487-5e6c-8f03-7eab82786cab
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:43 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_MvTargets
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-!
# lem:zetasum and the second claim of lem:sparse (ZetaSum; the paper lines 1085-1122). Definitions.

* `FordZeta`: the first inequality of [Ford, Theorem 1] (arXiv:1910.08209), verbatim:
 `|ζ(σ + it)| ≤ 76.2 t^{4.45 (1-σ)^{3/2}} log^{2/3} t` for `t ≥ 3`, `1/2 ≤ σ ≤ 1`. A named input, not proved here.
* `ZAt δ C0 c C x0`: the bound of lem:zetasum with explicit constants.
-/

namespace ArcsZS

open ArcsMV

/-- lem:zetasum with explicit constants: for `x ≥ x0`, `N ≥ x^δ`, `1 ≤ |u| ≤ x^{C0}` and `N ≤ a`, `b ≤ 2N`,
`|∑_{a ≤ n ≤ b} n^{iu}| ≤ C (N/|u| + N^{1-c})`. -/
def ZAt (δ C0 c C x0 : ℝ) : Prop :=
  ∀ x : ℝ, x0 ≤ x → ∀ N u a b : ℝ, x ^ δ ≤ N → 1 ≤ |u| → |u| ≤ x ^ C0 → N ≤ a → b ≤ 2 * N →
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤ C * (N / |u| + N ^ (1 - c))

end ArcsZS

end HughesCSP
