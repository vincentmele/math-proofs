/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244f_combin`, Prove2Me theorem 58a0d2a5-b8f3-582e-b8d9-e63805cbacfe
  https://prove2.me/theorems/58a0d2a5-b8f3-582e-b8d9-e63805cbacfe
Statement by vincentmele, published 2026-12-27 12:58 UTC.
Proof used: accepted submission 65a4bdc8-cf29-456c-8919-80a5e4c173ed by vincentmele,
  submitted 2026-12-27 13:11 UTC, accepted 2026-12-27 13:14 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244f_combin.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 12:58 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_combin`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244f_combin

namespace GP2aLowerHalf

theorem p244f_combin (Y : ℝ) (hY : 16 ≤ Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y)
    (M : ℕ) (hM : 1 ≤ M) (hMd : ∀ p ∈ P, (p - 1) ∣ M)
    (κ : ℕ) (qs : Fin κ → ℕ) (hqp : ∀ j, (qs j).Prime)
    (hq : ∀ j, 0.55 * Y < (qs j : ℝ) ∧ (qs j : ℝ) < 0.95 * Y) (hqM : ∀ j, ¬ qs j ∣ M)
    (ω n' : ℕ) (hω : (P.filter fun p => p ∣ M).card ≤ ω) (hn' : n' + 2 * κ + ω ≤ P.card) :
    ∃ P' : Finset ℕ, P' ⊆ P ∧ P'.card = n' ∧ (∀ j, qs j ∉ P') ∧ 1 ≤ ctrlLprime M qs ∧
      (ctrlLprime M qs : ℝ) ≤ M * Y ^ κ ∧
      (∀ p ∈ P', Nat.Coprime p (ctrlLprime M qs) ∧ (p - 1) ∣ ctrlLprime M qs) ∧
      (∀ j, Nat.Coprime (qs j) (ctrlLprime M qs) ∧ (qs j - 1) ∣ ctrlLprime M qs) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_combin

end GP2aLowerHalf
