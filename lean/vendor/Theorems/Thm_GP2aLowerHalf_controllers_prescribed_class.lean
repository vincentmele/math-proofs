/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.controllers_prescribed_class`, Prove2Me theorem 7c5b6eed-f86d-5589-9dda-53aa1b57dc6b
  https://prove2.me/theorems/7c5b6eed-f86d-5589-9dda-53aa1b57dc6b
Statement by vincentmele, published 2026-12-27 02:23 UTC.
Proof used: accepted submission 7cb7d27f-1a32-4152-aa2f-fa482038dccb by vincentmele,
  submitted 2026-12-27 13:42 UTC, accepted 2026-12-27 13:47 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_controllers_prescribed_class.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_controllers_prescribed_class`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_controllers_prescribed_class

namespace GP2aLowerHalf

theorem controllers_prescribed_class (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ (Y η : ℝ) (P : Finset ℕ) (M R : ℕ), CtrlHyp C₁ X₀ Y η P M R →
      ∃ qs : Fin (ctrlKappa Y η P.card) → ℕ, Function.Injective qs ∧
        (∀ j, (qs j).Prime ∧ 0.55 * Y < qs j ∧ (qs j : ℝ) < 0.95 * Y ∧ ¬ qs j ∣ M) ∧
        ∃ P' : Finset ℕ, P' ⊆ P ∧ (∀ j, qs j ∉ P') ∧ P'.card = ctrlNPrime Y η P.card M ∧
          (ctrlLprime M qs : ℝ) ≤ ctrlD Y η P.card M ∧
          (∀ r ∈ P', Nat.Coprime r (ctrlLprime M qs) ∧ (r - 1) ∣ ctrlLprime M qs) ∧
          (∀ j, Nat.Coprime (qs j) (ctrlLprime M qs) ∧ (qs j - 1) ∣ ctrlLprime M qs) ∧
          ∀ g : ℤ, IsCoprime g (ctrlLprime M qs : ℤ) →
            ctrlBound Y η P.card M R ≤ (ctrlPairCount P' qs (ctrlLprime M qs) g R : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_controllers_prescribed_class

end GP2aLowerHalf
