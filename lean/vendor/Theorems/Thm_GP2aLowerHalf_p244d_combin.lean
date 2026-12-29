/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244d_combin`, Prove2Me theorem 1f822485-0551-5021-b9b0-518b992f5664
  https://prove2.me/theorems/1f822485-0551-5021-b9b0-518b992f5664
Statement by vincentmele, published 2026-12-27 00:57 UTC.
Proof used: accepted submission c557a278-3df3-4825-9ae6-984021546749 by vincentmele,
  submitted 2026-12-27 01:14 UTC, accepted 2026-12-27 01:18 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244d_combin.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 00:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244d_combin`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244d_combin

namespace GP2aLowerHalf

theorem p244d_combin (Y : ℝ) (hY : 16 ≤ Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y)
    (Lm : ℕ) (hLm : 1 ≤ Lm) (hLmd : ∀ p ∈ P, (p - 1) ∣ Lm)
    (hLmc : ∀ r : ℕ, r.Prime → Real.sqrt Y < r → ¬ r ∣ Lm)
    (κ : ℕ) (qs : Fin κ → ℕ) (hqp : ∀ j, (qs j).Prime)
    (hq : ∀ j, 0.55 * Y < (qs j : ℝ) ∧ (qs j : ℝ) < 0.95 * Y) (n' : ℕ)
    (hn' : n' + 2 * κ ≤ P.card) :
    ∃ (P' : Finset ℕ) (L' : ℕ), P' ⊆ P ∧ P'.card = n' ∧ (∀ j, qs j ∉ P') ∧ 1 ≤ L' ∧
      (L' : ℝ) ≤ Lm * Y ^ κ ∧ (∀ p ∈ P, (p - 1) ∣ L') ∧ (∀ j, (qs j - 1) ∣ L') ∧
      (∀ p ∈ P', Nat.Coprime p L') ∧ (∀ j, Nat.Coprime (qs j) L') := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244d_combin

end GP2aLowerHalf
