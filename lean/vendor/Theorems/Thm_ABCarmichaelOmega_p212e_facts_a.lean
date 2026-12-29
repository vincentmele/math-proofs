/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p212e_facts_a`, Prove2Me theorem cbebbc18-5f3d-5855-b65e-601bb80fed7d
  https://prove2.me/theorems/cbebbc18-5f3d-5855-b65e-601bb80fed7d
Statement by vincentmele, published 2026-12-25 00:37 UTC.
Proof used: accepted submission cdd7823e-ad5f-4dc2-9185-cbf1fdeb8839 by vincentmele,
  submitted 2026-12-25 00:56 UTC, accepted 2026-12-25 00:57 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p212e_facts_a.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:37 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_facts_a`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_facts_a
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_facts_a (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (w M₀ : ℕ) (hw : 1 ≤ w) (hM₀ : 1 ≤ M₀)
    (α e₁ C X₀ CL : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (he₁ : 0 < e₁) (he₁α : e₁ ≤ α / 4)
    (he₁8 : e₁ ≤ 1 / 32) (he₁h : α + e₁ < 1 / 2) (hCL : 0 ≤ CL) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, (X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
      (w : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
      (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
      4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
      ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log x ∧
      18 * (Real.log x) ^ 3 * (w : ℝ) ≤ x ∧
      (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
        Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ (⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1)) ≤ (CL + 1) * x ^ α) ∧
      (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
        10 ^ 4 * C * (Nat.totient w : ℝ) *
          (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * (w : ℝ))) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
      (∀ N : ℝ, x ^ (1 - e₁) ≤ N →
        60 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1) * (135 * x / (N * Real.log x)) * (0.71 : ℝ) ^ (⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1) ≤ 1) ∧
      4 ≤ x ^ α * Real.log x ∧
      2 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ α * Real.log x ∧
      36 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ (1 - e₁) ∧
      4 * x ^ (1 - α) ≤ x ^ (1 - e₁) / 2 ∧
      16 * ((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) * x ^ (1 - α) ≤ 0.09 * x ^ (1 - e₁) ∧
      Real.log (40 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1)) + (CL + 1) * x ^ α + 1 ≤ x ^ α * Real.log x / 16) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_facts_a

end ABCarmichaelOmega
