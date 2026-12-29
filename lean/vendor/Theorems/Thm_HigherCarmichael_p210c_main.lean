/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210c_main`, Prove2Me theorem 03fffdd0-2d21-53db-a045-449beda5ca2d
  https://prove2.me/theorems/03fffdd0-2d21-53db-a045-449beda5ca2d
Statement by vincentmele, published 2026-12-24 17:03 UTC.
Proof used: accepted submission 6874928e-154d-4fe9-b2c4-5a2de26aafae by vincentmele,
  submitted 2026-12-24 17:10 UTC, accepted 2026-12-24 17:10 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210c_main.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210c_main`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210c_main
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_main (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ (P : Finset ℕ) (m : ℕ → ℕ),
      (∀ p ∈ P, m p ≠ 0 ∧ (m p : ℝ) ≤ x ^ 5) →
      (∀ ℓ : ℕ, ((P.filter (fun p => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ m p)).image (fun p => p % ℓ)).card ≤ 4) →
      (∀ p ∈ P, ∀ q ∈ P,
        (∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m p → ℓ ∣ m q → p % ℓ = q % ℓ) →
          p ≡ q [MOD Nat.gcd (m p) (m q)]) →
      ∃ P₁ ⊆ P, x ^ (-ε) * (P.card : ℝ) ≤ (P₁.card : ℝ) ∧ ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD m p] := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210c_main

end HigherCarmichael
