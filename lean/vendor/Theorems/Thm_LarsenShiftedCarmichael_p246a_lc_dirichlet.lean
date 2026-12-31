/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246a_lc_dirichlet`, Prove2Me theorem d206612d-71f4-5fdf-a4fd-0be57e76cdda
  https://prove2.me/theorems/d206612d-71f4-5fdf-a4fd-0be57e76cdda
Statement by vincentmele, published 2026-12-30 19:08 UTC.
Proof used: accepted submission f84ac112-2859-4a11-8273-54c40702246c by vincentmele,
  submitted 2026-12-30 19:15 UTC, accepted 2026-12-30 19:17 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246a_lc_dirichlet.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:08 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_dirichlet`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246a_lc_dirichlet

namespace LarsenShiftedCarmichael

theorem p246a_lc_dirichlet (K π n : ℕ) (hK : 0 < K) (hKp : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ K → ℓ ≤ 3)
    (hπ : Nat.Coprime π K) (hn : n ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % K = π % K ∧
      ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ n → p % ℓ = 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_dirichlet

end LarsenShiftedCarmichael
