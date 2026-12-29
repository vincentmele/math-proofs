/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.grh_primes_one_mod`, Prove2Me theorem 0743545c-1f3d-5905-a828-cfe987a80c61
  https://prove2.me/theorems/0743545c-1f3d-5905-a828-cfe987a80c61
Statement by vincentmele, published 2026-12-27 02:18 UTC.
Proof used: accepted submission e9ef8f00-91f0-48be-91e3-7d680cacd036 by vincentmele,
  submitted 2026-12-27 13:07 UTC, accepted 2026-12-27 13:11 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_grh_primes_one_mod.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:18 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_grh_primes_one_mod`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_grh_primes_one_mod

namespace GP2aLowerHalf

theorem grh_primes_one_mod (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2) :
    ∃ Yθ : ℝ, ∀ Y : ℝ, Yθ ≤ Y → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y ^ θ →
      0.29 * Y / ((d : ℝ) * Real.log Y) ≤
        ({p : ℕ | p.Prime ∧ 0.55 * Y < p ∧ (p : ℝ) < 0.95 * Y ∧ p ≡ 1 [MOD d]}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_grh_primes_one_mod

end GP2aLowerHalf
