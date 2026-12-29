/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.prescribed_factor`, Prove2Me theorem f6c2a76c-ad3d-5c25-97bb-01c4f1cce50b
  https://prove2.me/theorems/f6c2a76c-ad3d-5c25-97bb-01c4f1cce50b
Statement by vincentmele, published 2026-12-22 20:43 UTC.
Proof used: accepted submission 05f85b26-82da-4f08-ad7d-93afc6db9607 by vincentmele,
  submitted 2026-12-23 06:27 UTC, accepted 2026-12-23 08:05 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_prescribed_factor.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_prescribed_factor`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_prescribed_factor
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem prescribed_factor (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Even a ∨ Odd b)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hsq : Squarefree m₀) :
    ((∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n) →
      (Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
        ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ)) →
      (∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n)) ∧
    (GRHStatement →
      (Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
        ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_prescribed_factor

end ABCarmichael
