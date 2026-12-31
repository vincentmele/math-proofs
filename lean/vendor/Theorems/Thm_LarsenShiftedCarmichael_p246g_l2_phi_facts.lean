/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246g_l2_phi_facts`, Prove2Me theorem ae234f99-2293-50eb-9c04-30095db9a561
  https://prove2.me/theorems/ae234f99-2293-50eb-9c04-30095db9a561
Statement by vincentmele, published 2026-12-29 17:42 UTC.
Proof used: accepted submission 5a22530d-6e88-4572-8f29-049b6215d73a by vincentmele,
  submitted 2026-12-29 17:51 UTC, accepted 2026-12-29 17:52 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246g_l2_phi_facts.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_phi_facts`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246g_l2_phi_facts

namespace LarsenShiftedCarmichael

theorem p246g_l2_phi_facts :
    (∀ m n : ℕ, Nat.totient (m * n) ≤ n * Nat.totient m) ∧
    (∀ m : ℕ, 0 < m → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (Nat.totient (m * ∏ p ∈ s, p) : ℝ) =
        Nat.totient m * ∏ p ∈ s, ((Nat.totient (m * p) : ℝ) / Nat.totient m)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_phi_facts

end LarsenShiftedCarmichael
