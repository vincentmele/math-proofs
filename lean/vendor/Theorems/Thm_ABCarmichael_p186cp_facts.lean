/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cp_facts`, Prove2Me theorem 9290df6c-8fd9-5aab-b8f0-1726a6c192a6
  https://prove2.me/theorems/9290df6c-8fd9-5aab-b8f0-1726a6c192a6
Statement by vincentmele, published 2026-12-23 04:41 UTC.
Proof used: accepted submission 3adce84c-6d8f-42cf-a17b-ac4ec654b057 by vincentmele,
  submitted 2026-12-23 04:50 UTC, accepted 2026-12-23 04:51 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cp_facts.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cp_facts`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_facts
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_facts (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (w M₀ : ℕ) (hw : 1 ≤ w) (hM₀ : 1 ≤ M₀)
    (B₀ α e e₁ C X₀ CL : ℝ) (hB₀ : 1 ≤ B₀)
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (he : 0 < e) (he₁ : 0 < e₁) (he₁e : e₁ ≤ e / 4)
    (he₁8 : e₁ ≤ 1 / 8) (he₁α : α + e₁ < 1 / 2) (hCL : 0 ≤ CL) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, (X₀ ≤ x ∧ 3 ≤ x ∧ 60 ≤ Real.log x ∧
  B₀ + (w : ℝ) + M₀ + c + |(a : ℝ)| + 3 ≤ x ^ α ∧
  (c : ℝ) + |(a : ℝ)| + 1 ≤ Real.sqrt x ∧
  4 * ((c : ℝ) + |(a : ℝ)| + 1) ≤ x ∧
  ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log x ∧
  18 * (Real.log x) ^ 3 * w ≤ x ∧
  (∀ L : ℕ, 1 ≤ L → Real.log L ≤ CL * x ^ α →
    Real.log ((M₀ : ℝ) * L * ((c : ℝ) * x + |(a : ℝ)|) ^ ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1))) ≤ (CL + 1) * x ^ α) ∧
  (∀ N : ℕ, x ^ (1 - e₁) ≤ N → ∀ D : ℝ, 0 < D → Real.log D ≤ (CL + 1) * x ^ α →
    10 ^ 4 * C * (Nat.totient w : ℝ) *
      (Real.sqrt x * (Real.log x) ^ 2 * Real.log (3 * D * w)) ≤ (1 / 3 : ℝ) ^ 2 * N) ∧
  ((Real.log x) ^ (-(1 : ℝ) / 3)) ≤ 1 / 2 ∧ ((Real.log x) ^ (-(1 : ℝ) / 3)) ≤ e / 12 ∧
  4 ≤ x ^ α * Real.log x ∧
  ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ ((Real.log x) ^ (-(1 : ℝ) / 3)) * (x ^ α * Real.log x) ∧
  48 * ((⌈3 * (Real.log 1620 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) ≤ x ^ (1 - e₁) ∧ 8 * (x ^ α * Real.log x) ≤ x ^ (1 - e₁) ∧
  Real.log 8 + (CL + 1) * x ^ α ≤ x ^ α * Real.log x / 4 ∧
  Real.log 8 + (CL + 1) * x ^ α ≤ (((Real.log x) ^ (-(1 : ℝ) / 3))) ^ 2 * (x ^ α * Real.log x) / 3 ∧
  (1 - α - e / 2) * Real.log x ≤
    Real.log (x ^ (1 - e₁) / 2 / (2 * (x ^ α * Real.log x))) ∧
  Real.log 2 + (CL + 1) * x ^ α ≤ e / 4 * (x ^ α * Real.log x) * Real.log x) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_facts

end ABCarmichael
