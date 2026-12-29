/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.count_beta0`, Prove2Me theorem 857e512f-4186-5672-b985-435c9bdbf451
  https://prove2.me/theorems/857e512f-4186-5672-b985-435c9bdbf451
Statement by vincentmele, published 2026-12-25 00:28 UTC.
Proof used: accepted submission 8d972ae7-9abe-4f26-9372-0a279748339d by vincentmele,
  submitted 2026-12-25 01:12 UTC, accepted 2026-12-25 01:13 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_count_beta0.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_count_beta0`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_count_beta0
open ABCarmichael

namespace ABCarmichaelOmega

theorem count_beta0 :
    GRHStatement → ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (Even a ∨ Odd b) →
      (∀ α : ℝ, beta0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
        ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
          (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤ countExact a b ((R : ℝ) ^ ((R : ℝ) / α)) R) ∧
      (∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
        ∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧ n.primeFactors.card = R) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_count_beta0

end ABCarmichaelOmega
