/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.forced_conditions`, Prove2Me theorem 7b48e8ae-706b-57a4-ad98-11c46becdac9
  https://prove2.me/theorems/7b48e8ae-706b-57a4-ad98-11c46becdac9
Statement by vincentmele, published 2026-12-22 20:30 UTC.
Proof used: accepted submission 3441987f-3f2b-4454-907d-f10f3d85a152 by vincentmele,
  submitted 2026-12-22 21:23 UTC, accepted 2026-12-22 21:23 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_forced_conditions.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:30 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_forced_conditions`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_forced_conditions
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem forced_conditions (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hn : IsABCarmichael a b n) :
    (∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → (ℓ : ℤ) ∣ b → ℓ ∣ n) ∧
    (∀ p ∈ n.primeFactors, Nat.Coprime n b.natAbs → Int.gcd ((p : ℤ) - a) b = 1) ∧
    (∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → ℓ ∣ n → (ℓ : ℤ) ∣ b) ∧
    (Odd a → (2 : ℤ) ∣ (n : ℤ) - b) ∧
    (Even a → Odd b → Odd n) ∧
    (Nat.Coprime n b.natAbs → (Even a ∨ Odd b) ∧ Odd n) := by
  p2m_close @P2MRelease.sol_ABCarmichael_forced_conditions

end ABCarmichael
