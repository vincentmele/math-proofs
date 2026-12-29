/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.type_patterns`, Prove2Me theorem 137605e0-4185-500e-8f0a-46346cf40f4f
  https://prove2.me/theorems/137605e0-4185-500e-8f0a-46346cf40f4f
Statement by vincentmele, published 2026-12-24 16:49 UTC.
Proof used: accepted submission 4346e527-e0d9-4350-b16d-f1c469c49682 by vincentmele,
  submitted 2026-12-24 19:31 UTC, accepted 2026-12-24 19:32 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_type_patterns.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:49 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_type_patterns`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_type_patterns


namespace WilliamsVariants

theorem type_patterns (n : ℕ) (hn : ShuniaWilliams.IsWilliamsNumber n) :
    (∀ p ∈ n.primeFactors, 2 ≤ lev n p ∧ lev n p ≤ lev n n) ∧
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n - p) →
      lev n q ≤ lev n p ∧ ((q ^ 2 - 1) ∣ (n - q) ↔ lev n q = lev n p)) ∧
    ((∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, lev n p = lev n q) →
      ((∀ p ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n - p)) ↔ Odd n.primeFactors.card) ∧
      ((∀ p ∈ n.primeFactors, ¬ (p ^ 2 - 1) ∣ (n - p)) ↔ Even n.primeFactors.card)) ∧
    (∀ e₀ : ℕ, (∀ p ∈ n.primeFactors, e₀ ≤ lev n p) → (∃ q ∈ n.primeFactors, e₀ < lev n q) →
      Even (n.primeFactors.filter (fun p => lev n p = e₀)).card) ∧
    ((n % 4 = 3 ∨ n % 3 = 2) → Odd n.primeFactors.card) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_type_patterns

end WilliamsVariants
