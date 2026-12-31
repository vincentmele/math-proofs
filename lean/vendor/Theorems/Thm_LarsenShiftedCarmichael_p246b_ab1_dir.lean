/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246b_ab1_dir`, Prove2Me theorem 31177d60-77d5-5f43-85ab-519c3a9ba4ad
  https://prove2.me/theorems/31177d60-77d5-5f43-85ab-519c3a9ba4ad
Statement by vincentmele, published 2026-12-31 02:34 UTC.
Proof used: accepted submission f3da1794-6bb2-4f56-a189-79fa9d37f1a9 by vincentmele,
  submitted 2026-12-31 02:48 UTC, accepted 2026-12-31 02:50 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246b_ab1_dir.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_dir`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246b_ab1_dir

namespace LarsenShiftedCarmichael

theorem p246b_ab1_dir (K π n s : ℕ) (hK : 0 < K) (hKp : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ K → ℓ ≤ 3)
    (hπ : Nat.Coprime π K) (hn : n ≠ 0) (hs : s = 1 ∨ s = 2) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % K = π % K ∧
      ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ n → p % ℓ = s := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_dir

end LarsenShiftedCarmichael
