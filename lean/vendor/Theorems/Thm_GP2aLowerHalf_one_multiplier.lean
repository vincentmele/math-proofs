/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.one_multiplier`, Prove2Me theorem 0b99cb2e-0d5a-5987-bc2c-8ec47d3e8e25
  https://prove2.me/theorems/0b99cb2e-0d5a-5987-bc2c-8ec47d3e8e25
Statement by vincentmele, published 2026-12-27 02:19 UTC.
Proof used: accepted submission bb72d7de-8690-4236-be8c-6d693e6e12d8 by vincentmele,
  submitted 2026-12-27 13:07 UTC, accepted 2026-12-27 13:09 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_one_multiplier.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_one_multiplier`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_one_multiplier

namespace GP2aLowerHalf

theorem one_multiplier (Y T₀ : ℝ) (hY : 2 ≤ Y) (hT₀ : 1 ≤ T₀) (hT₀Y : T₀ < Y) (Ds : Finset ℕ)
    (hDs : ∀ d ∈ Ds, T₀ ≤ d) (Rd : ℕ → Finset ℕ)
    (hRd : ∀ d ∈ Ds, ∀ p ∈ Rd d, p.Prime ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]) :
    ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y / T₀ ∧
      T₀ / Y * ∑ d ∈ Ds, ((Rd d).card : ℝ) ≤ ((Ds.filter fun d => d * h + 1 ∈ Rd d).card : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_one_multiplier

end GP2aLowerHalf
