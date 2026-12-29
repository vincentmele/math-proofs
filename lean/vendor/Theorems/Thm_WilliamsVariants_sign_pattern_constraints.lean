/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.sign_pattern_constraints`, Prove2Me theorem 0dc0cb9a-e5ff-5ad4-9f54-bcd33eb37532
  https://prove2.me/theorems/0dc0cb9a-e5ff-5ad4-9f54-bcd33eb37532
Statement by vincentmele, published 2026-12-24 16:50 UTC.
Proof used: accepted submission cce72035-57fa-4531-8543-c7781132a2bd by vincentmele,
  submitted 2026-12-24 19:31 UTC, accepted 2026-12-24 19:31 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_sign_pattern_constraints.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_sign_pattern_constraints`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_sign_pattern_constraints


namespace WilliamsVariants

theorem sign_pattern_constraints (n : ℕ) :
    (HasSignPattern 1 (-1) n ↔ ShuniaWilliams.IsWilliamsNumber n) ∧
    (HasSignPattern 1 1 n ↔ IsSuperCarmichael n) ∧
    (HasSignPattern (-1) 1 n →
      Odd n ∧ n % 12 = 1 ∧ Even n.primeFactors.card ∧ ∀ p ∈ n.primeFactors, p % 12 = 11) ∧
    (HasSignPattern (-1) (-1) n → Odd n ∧ n % 12 = 11) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_sign_pattern_constraints

end WilliamsVariants
