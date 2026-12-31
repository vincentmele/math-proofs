/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_moment`, Prove2Me theorem f3548fea-2c30-567a-91ff-a2dec95c9b8a
  https://prove2.me/theorems/f3548fea-2c30-567a-91ff-a2dec95c9b8a
Statement by vincentmele, published 2026-12-30 00:43 UTC.
Proof used: accepted submission 5b3ad8b4-09d1-4836-9259-b6eeb37eff28 by vincentmele,
  submitted 2026-12-30 01:10 UTC, accepted 2026-12-30 01:13 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_moment.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_moment`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_moment

namespace LarsenShiftedCarmichael

theorem p246r_moment {α ι : Type*} [DecidableEq α] (Γ : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ Γ, 0 ≤ p a ∧ p a ≤ 1) (F : Finset ι) (A : ι → Finset α) (hA : ∀ q ∈ F, A q ⊆ Γ)
    (L k : ℕ) (hL : ∀ q ∈ F, (A q).card ≤ L) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ B ⊆ Γ, B.card ≤ (k - 1) * L → ∑ q ∈ F, ∏ a ∈ A q \ B, p a ≤ M) (K : ℝ) (hK : 0 < K) :
    ∑ S ∈ Γ.powerset.filter (fun S => K ≤ ((F.filter fun q => A q ⊆ S).card : ℝ)),
        (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) ≤ (M / K) ^ k := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_moment

end LarsenShiftedCarmichael
