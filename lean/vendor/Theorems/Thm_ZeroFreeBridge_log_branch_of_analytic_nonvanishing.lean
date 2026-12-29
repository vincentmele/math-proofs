/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ZeroFreeBridge.log_branch_of_analytic_nonvanishing`, Prove2Me theorem 93118d6a-6a46-42ae-8da5-65aa02895b7d
  https://prove2.me/theorems/93118d6a-6a46-42ae-8da5-65aa02895b7d
Statement by Johan Mercedes, published 2026-10-28 07:46 UTC.
Proof used: accepted submission 08e59a53-e886-490d-a04f-5f119795db5a by Johan Mercedes,
  submitted 2026-10-28 07:46 UTC, accepted 2026-10-28 07:47 UTC;
  its module is `vendor/Proofs/Sol_ZeroFreeBridge_log_branch_of_analytic_nonvanishing.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-28 07:46 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ZeroFreeBridge_log_branch_of_analytic_nonvanishing`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ZeroFreeBridge_log_branch_of_analytic_nonvanishing
/- PHASE 4 (dVP frontier, obligation (i-b') FOUNDATION): the analytic log branch of a
   zero-free function on a disk.

   The entire part `E = logDeriv g = g'/g` (from obligation (i-a)) is bounded via
   Borel-Caratheodory + Cauchy, but BC works with the REAL PART of a holomorphic function,
   and Cauchy bounds a DERIVATIVE by VALUES.  Both need `E` realised as the derivative of an
   analytic `h` with `Re h = log‖g‖`.  On a DISK a zero-free holomorphic `g` admits exactly
   such an `h` (a global branch of `log g`), built here WITHOUT the covering-map machinery:

     * `logDeriv g = g'/g` is holomorphic on the disk (denominator nonvanishing), so by Morera
       (`DifferentiableOn.isExactOn_ball`) it has a PRIMITIVE `h` with `h' = logDeriv g`;
     * pin `h c = Complex.log (g c)`;
     * `φ = g · exp(-h)` has `φ' = exp(-h)·(g' - g·(g'/g)) = 0`, so `φ` is constant on the
       convex disk, `= φ c = g c / g c = 1`; hence `exp∘h = g`;
     * `‖g‖ = ‖exp h‖ = exp(Re h)` gives `Re h = log‖g‖`.

   Output packages `h` differentiable, `deriv h = logDeriv g`, `exp∘h = g`, `Re h = log‖g‖` —
   the object BC and Cauchy consume to bound `‖E‖ ≤ A·L`.  Function-agnostic (any analytic
   zero-free `g`).  conjecture1_proved = False (NOT a proof of RH).
-/


open Complex Metric

section
namespace ZeroFreeBridge
end ZeroFreeBridge
open ZeroFreeBridge




theorem ZeroFreeBridge.log_branch_of_analytic_nonvanishing {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (hne : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ h : ℂ → ℂ, (∀ z ∈ ball c r, HasDerivAt h (logDeriv g z) z) ∧
      h c = Complex.log (g c) ∧
      (∀ z ∈ ball c r, Complex.exp (h z) = g z) ∧
      (∀ z ∈ ball c r, (h z).re = Real.log ‖g z‖) := by p2m_close @P2MRelease.sol_ZeroFreeBridge_log_branch_of_analytic_nonvanishing
