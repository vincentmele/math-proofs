/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244h_flat_one_scale`, Prove2Me theorem 7cd3fade-1c33-5d23-a4e1-9cbd0ca5748f
  https://prove2.me/theorems/7cd3fade-1c33-5d23-a4e1-9cbd0ca5748f
Statement by vincentmele, published 2026-12-27 13:04 UTC.
Proof used: accepted submission 07691140-cd77-47ef-ab54-2e552161ecfa by vincentmele,
  submitted 2026-12-27 13:29 UTC, accepted 2026-12-27 13:30 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244h_flat_one_scale.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244h_flat_one_scale`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244h_flat_one_scale

namespace GP2aLowerHalf

theorem p244h_flat_one_scale (hGRH : ABCarmichael.GRHStatement) (B : ℝ) (hB : 2 < B) (hVS : VS B)
    (τ : ℝ) (hτ : 0 < τ) (β : ℝ) (hβ : 0 < β) (ε : ℝ) (hε : 0 < ε) :
    ∃ Ystar : ℝ, ∀ Y : ℝ, Ystar ≤ Y → ∀ R : ℕ,
      Real.log Y ^ (B - 1 + τ) ≤ (R : ℝ) → (R : ℝ) ≤ Real.log Y ^ (1 / τ) →
        Y ^ ((1 - 1 / B - ε) * R) ≤
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧
            (carmLambda n : ℝ) ≤ (Y ^ R) ^ β}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244h_flat_one_scale

end GP2aLowerHalf
