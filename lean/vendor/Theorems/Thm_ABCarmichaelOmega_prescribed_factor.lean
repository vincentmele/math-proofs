/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.prescribed_factor`, Prove2Me theorem baf4dd2f-6cd5-565a-b227-a07ff4c7155d
  https://prove2.me/theorems/baf4dd2f-6cd5-565a-b227-a07ff4c7155d
Statement by vincentmele, published 2026-12-25 00:29 UTC.
Proof used: accepted submission 4bca692e-81dc-4427-8faf-559549f4b538 by vincentmele,
  submitted 2026-12-25 01:14 UTC, accepted 2026-12-25 01:15 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_prescribed_factor.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 00:29 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_prescribed_factor`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_prescribed_factor
open ABCarmichael

namespace ABCarmichaelOmega

theorem prescribed_factor :
    GRHStatement → ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (Even a ∨ Odd b) →
    ∀ m₀ : ℕ, 1 ≤ m₀ → Squarefree m₀ → Odd m₀ → Nat.Coprime m₀ b.natAbs →
      (∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1) →
    ∀ α : ℝ, beta0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
        (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤
          ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧
            n.primeFactors.card = m₀.primeFactors.card + R ∧
            (n : ℝ) ≤ (m₀ : ℝ) * (R : ℝ) ^ ((R : ℝ) / α)}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_prescribed_factor

end ABCarmichaelOmega
