/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.frobenius_inert_instances`, Prove2Me theorem c11bea01-6b65-52ab-b834-2977dcfa0c9e
  https://prove2.me/theorems/c11bea01-6b65-52ab-b834-2977dcfa0c9e
Statement by vincentmele, published 2026-12-24 16:51 UTC.
Proof used: accepted submission 8cbb3952-2b1a-48ff-a043-15ca350ec81a by vincentmele,
  submitted 2026-12-24 19:27 UTC, accepted 2026-12-24 19:27 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_frobenius_inert_instances.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:51 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_frobenius_inert_instances`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_frobenius_inert_instances


namespace WilliamsVariants

theorem frobenius_inert_instances :
    (∀ p : ℕ, p.Prime → p % 48 = 35 →
      jacobiSym (-4) p = -1 ∧ jacobiSym 8 p = -1 ∧ jacobiSym (-3) p = -1 ∧ jacobiSym 24 p = -1) ∧
    (∀ r : ℕ, r.Prime → r % 8 = 5 → ∀ t : ℕ, r ∣ t ^ 2 + 1 →
      ∀ p : ℕ, p.Prime → p % 48 = 35 → p % r = t % r → jacobiSym (r : ℤ) p = -1) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_frobenius_inert_instances

end WilliamsVariants
