/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244g_final`, Prove2Me theorem 12991643-b214-54e5-ab86-ecbf5f9b3b8a
  https://prove2.me/theorems/12991643-b214-54e5-ab86-ecbf5f9b3b8a
Statement by vincentmele, published 2026-12-27 13:02 UTC.
Proof used: accepted submission 48022518-9b6e-4669-8a8c-f72fb7d56fe6 by vincentmele,
  submitted 2026-12-27 13:27 UTC, accepted 2026-12-27 13:28 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244g_final.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_final`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244g_final

namespace GP2aLowerHalf

theorem p244g_final (E e₁ b ν' q s C : ℝ) (hE : E < e₁) (he₀ : 0 ≤ e₁) (he₁ : e₁ ≤ 1) (hb₀ : 0 ≤ b)
    (hb : b < 1) (hν' : 0 ≤ ν') (hq₀ : 0 ≤ q) (hνq : ν' + q < 1) (hq : 2 * q < 1) (hs : s < 1)
    (hC : 0 ≤ C) :
    ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ k R lam W : ℝ, 1 ≤ k → k ≤ Λ ^ b → 1 ≤ R →
      R ≤ Λ ^ ν' + 1 → 0 ≤ lam → lam ≤ C * Λ ^ q → W ≤ C * Λ ^ s →
      E * Λ ≤ e₁ * (Λ - R * lam) - k * Real.log (2 * k) -
        (Real.log 10 + (W + 7 * lam ^ 2) + Real.log (7 * lam + 1) + Real.log R / 2) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_final

end GP2aLowerHalf
