/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217e_facts`, Prove2Me theorem c7722abf-e10c-589d-90a0-9dfce8719f2e
  https://prove2.me/theorems/c7722abf-e10c-589d-90a0-9dfce8719f2e
Statement by vincentmele, published 2026-12-25 04:39 UTC.
Proof used: accepted submission 4ec26515-7b5f-4f37-aa13-7f47a04b3df4 by vincentmele,
  submitted 2026-12-25 04:42 UTC, accepted 2026-12-25 04:43 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217e_facts.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_facts`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217e_facts
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217e_facts (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (w M₀ : ℕ) (hw : 1 ≤ w) (hM₀ : 1 ≤ M₀)
    (α e₁ C X₀ CL : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (he₁ : 0 < e₁) (he₁h : α + e₁ < 1 / 2)
    (hCL : 0 ≤ CL) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, (X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
      (w : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
      (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
      4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
      18 * (Real.log x) ^ 3 * (w : ℝ) ≤ x ∧
      (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
        10 ^ 4 * C * (Nat.totient w : ℝ) *
          (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * (w : ℝ))) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
      4 ≤ x ^ α * Real.log x ∧
      ∀ k : ℕ, (k : ℝ) ≤ Real.log x →
        (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
          Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ k) ≤ (CL + 1) * x ^ α) ∧
        2 * (k : ℝ) ≤ x ^ α * Real.log x ∧
        Real.log (40 * ((k : ℝ) + 1)) + (CL + 1) * x ^ α + 1 ≤ x ^ α * Real.log x / 16) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_facts

end ABCarmichaelOmega
