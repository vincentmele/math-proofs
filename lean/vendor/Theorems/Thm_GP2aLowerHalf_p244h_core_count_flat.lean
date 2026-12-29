/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244h_core_count_flat`, Prove2Me theorem 18903327-074a-5d8d-ba43-cb98db5e8631
  https://prove2.me/theorems/18903327-074a-5d8d-ba43-cb98db5e8631
Statement by vincentmele, published 2026-12-27 13:03 UTC.
Proof used: accepted submission 25850996-a51b-4769-9faf-4b6f55d57fdc by vincentmele,
  submitted 2026-12-27 13:19 UTC, accepted 2026-12-27 13:23 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244h_core_count_flat.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244h_core_count_flat`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244h_core_count_flat

namespace GP2aLowerHalf

theorem p244h_core_count_flat (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ B τ ε Y : ℝ, 2 < B → 0 < τ → 0 < ε → ε < 1 / 2 →
      Admissible C₁ X₀ B τ ε Y → ∀ R : ℕ, Rminus B τ Y ≤ (R : ℝ) → (R : ℝ) ≤ Rplus τ Y →
        Y ^ ((1 - 1 / B - ε) * R) ≤
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧
            (carmLambda n : ℝ) ≤ Dmod B Y}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244h_core_count_flat

end GP2aLowerHalf
