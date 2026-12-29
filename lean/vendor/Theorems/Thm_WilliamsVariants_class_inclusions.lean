/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.class_inclusions`, Prove2Me theorem f67ea2eb-9387-528d-b3c9-7ef92e067d58
  https://prove2.me/theorems/f67ea2eb-9387-528d-b3c9-7ef92e067d58
Statement by vincentmele, published 2026-12-24 16:49 UTC.
Proof used: accepted submission b7b6bb7d-be83-44b4-b002-60643d7713b7 by vincentmele,
  submitted 2026-12-24 19:28 UTC, accepted 2026-12-24 19:29 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_class_inclusions.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:49 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_class_inclusions`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_class_inclusions


namespace WilliamsVariants

theorem class_inclusions :
    (∀ w : ℕ, IsRigidOrderTwo w →
      IsSuperCarmichael w ∧ ShuniaWilliams.IsCarmichael w ∧ ShuniaWilliams.IsCarmichaelOfOrder 2 w ∧
        Odd w ∧ IsQTwo w) ∧
    (∀ N : ℕ, IsSuperCarmichael N → ShuniaWilliams.IsCarmichael N ∧ Odd N ∧ N % 12 = 1) ∧
    (∀ n : ℕ, ShuniaWilliams.IsWilliamsNumber n → IsQTwo n) ∧
    (∀ n : ℕ, ShuniaWilliams.IsCarmichaelOfOrder 2 n → IsQTwo n) ∧
    (∀ n : ℕ, IsQTwo n → Odd n ∧ ∀ p ∈ n.primeFactors, Nat.Coprime n (p ^ 2 - 1)) ∧
    (∀ n : ℕ, ShuniaWilliams.IsWilliamsNumber n → ¬ IsSuperCarmichael n) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_class_inclusions

end WilliamsVariants
