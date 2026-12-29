/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.prime_in_class`, Prove2Me theorem 997727e7-b8d4-5aff-bbe7-39ece3768761
  https://prove2.me/theorems/997727e7-b8d4-5aff-bbe7-39ece3768761
Statement by vincentmele, published 2026-12-24 16:24 UTC.
Proof used: accepted submission 58518292-c2b2-44ed-aa5c-fed2a577ffee by vincentmele,
  submitted 2026-12-24 16:46 UTC, accepted 2026-12-24 16:47 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_prime_in_class.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_prime_in_class`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_prime_in_class
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem prime_in_class (hGRH : ABCarmichael.GRHStatement) :
    ∃ Z₀ : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ g : ℕ, Nat.Coprime g L → ∀ Z : ℝ, Z₀ ≤ Z →
      ∃ p₀ : ℕ, p₀.Prime ∧ p₀ ≡ g [MOD L] ∧
        ((L : ℝ) * Z) ^ 6 / 2 < (p₀ : ℝ) ∧ (p₀ : ℝ) < ((L : ℝ) * Z) ^ 6 := by p2m_close @P2MRelease.sol_HigherCarmichael_prime_in_class

end HigherCarmichael
