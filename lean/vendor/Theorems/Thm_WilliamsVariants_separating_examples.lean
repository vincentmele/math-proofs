/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.separating_examples`, Prove2Me theorem d1bda6c6-1177-5914-9b7d-1f57422bb331
  https://prove2.me/theorems/d1bda6c6-1177-5914-9b7d-1f57422bb331
Statement by vincentmele, published 2026-12-24 16:50 UTC.
Proof used: accepted submission 3b1e0307-a5aa-4db2-bf83-810a5cf7691e by vincentmele,
  submitted 2026-12-24 19:29 UTC, accepted 2026-12-24 19:29 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_separating_examples.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_separating_examples`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_separating_examples


namespace WilliamsVariants

theorem separating_examples :
    (IsQTwo 8569 ∧ ¬ ShuniaWilliams.IsCarmichael 8569) ∧
    (IsSuperCarmichael 582920080863121 ∧ ¬ IsRigidOrderTwo 582920080863121) ∧
    IsRigidOrderTwo 443372888629441 := by
  p2m_close @P2MRelease.sol_WilliamsVariants_separating_examples

end WilliamsVariants
