/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210n_interp`, Prove2Me theorem f42ae864-9c9d-53c1-a889-a2d977941bbe
  https://prove2.me/theorems/f42ae864-9c9d-53c1-a889-a2d977941bbe
Statement by vincentmele, published 2026-12-24 17:22 UTC.
Proof used: accepted submission 56475bd7-8380-4dfb-a868-f6348c6e7ce5 by vincentmele,
  submitted 2026-12-24 17:26 UTC, accepted 2026-12-24 17:27 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210n_interp.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210n_interp`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210n_interp
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210n_interp (Q : ℕ → Prop) (a κ e : ℝ) (ha : 0 < a) (hκ : 0 < κ) (he : 0 < e)
    (h : ∀ᶠ x : ℝ in atTop, ∃ m : ℕ, x ^ a ≤ (m : ℝ) ∧ (m : ℝ) ≤ x ^ a + 1 ∧
      ∃ F : Finset ℕ, (∀ n ∈ F, Q n ∧ (n : ℝ) ≤ x ^ (e * m)) ∧ x ^ (κ * m) ≤ (F.card : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (κ / e - ε) ≤ ({n : ℕ | Q n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210n_interp

end HigherCarmichael
