/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `V2T33_TIIDefs2`, Prove2Me definition 634cd1ef-f620-5561-9cbc-85d4d6fc43aa
  https://prove2.me/api/v1/definitions/634cd1ef-f620-5561-9cbc-85d4d6fc43aa
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By Barry_Wu, published 2026-12-12 02:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-12 02:41 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_V2T9_T2Defs
import Definitions.Def_TGRZ_TG17b_Zeta3
import Definitions.Def_V2T30_TIIDefs
import Definitions.Def_TGRZ_TypeIDefs2

open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

open Real Finset ArithmeticFunction

/-- `∑_{W' < p ≤ W} (log p) e(βp)` over primes. -/
noncomputable def primeExpSum (W' W β : ℝ) : ℂ :=
  ∑ p ∈ (Ioc ⌊W'⌋₊ ⌊W⌋₊).filter Nat.Prime, (Real.log p : ℂ) * Helfgott.ebook (β * p)

/-- `∑_{A₀ < m ≤ A₁, m odd} ‖∑_{W' < p ≤ W} (log p) e(αmp)‖²`. -/
noncomputable def oddSqSum (α W' W A₀ A₁ : ℝ) : ℝ :=
  ∑ m ∈ Ioc ⌊A₀⌋ ⌊A₁⌋, if Odd m then ‖primeExpSum W' W (α * m)‖ ^ 2 else 0

/-- `S₂(U', W', W) = ∑_{U' < m ≤ x/W, m odd} |∑_{W' < p ≤ W} (log p) e(αmp)|²` [H, (5.38)], `v = 2`. -/
noncomputable def S2 (α x U' W' W : ℝ) : ℝ := oddSqSum α W' W U' (x / W)

/-- `S₁(U, W)` [H, (5.6)] with `v = 2`. -/
noncomputable def S1 (x U W : ℝ) : ℝ :=
  ∑ m ∈ Ioc ⌊max U (x / (2 * W))⌋₊ ⌊x / W⌋₊,
    if Odd m then (∑ d ∈ m.divisors.filter (fun d : ℕ => U < (d : ℝ)), (moebius d : ℝ)) ^ 2 else 0

/-- The integrand `G(W)` of our version of [H, (6.20)–(6.37)]. -/
noncomputable def G637 (x U V : ℝ) (q : ℕ) (β W : ℝ) : ℝ :=
  x / √(8 * Nat.totient q) * β / 2 * (1 / W) +
    x / √(8 * Nat.totient q) * β / 2 * Real.log (2 * q) * (1 / (W * Real.log (W / (2 * q)))) +
    x / √(8 * Nat.totient q) / (2 * β) * (H2 (x / (W * U)) / W) +
    x / √(8 * Nat.totient q) / (2 * β) * (zeta3 * √x / U) * (1 / (W * √W)) +
    √(kap1 x U V * q * x / (2 * Nat.totient q)) * (√W / W) +
    √(kap1 x U V * q * x / (2 * Nat.totient q)) * √(Real.log (2 * q)) *
      (√W / (W * √(Real.log (W / (2 * q))))) +
    1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) * (1 / (W * √W))

end TernaryGoldbach.MinorArcs
