/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_reduce`, Prove2Me theorem fdd00e25-565f-525b-935e-871404785448
  https://prove2.me/theorems/fdd00e25-565f-525b-935e-871404785448
Statement by vincentmele, published 2026-12-30 02:09 UTC.
Proof used: accepted submission 07a2dfff-222d-4255-89f2-98665ca6f477 by vincentmele,
  submitted 2026-12-30 02:12 UTC, accepted 2026-12-30 02:13 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_reduce.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:09 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_reduce`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_reduce

namespace LarsenShiftedCarmichael

theorem p246u_reduce (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (p : ℕ) (hp : p.Prime)
    (H : Subgroup (ZMod (∏ q ∈ Q, q))ˣ) (hH : p ∣ H.index) :
    ∃ G : Subgroup (ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q))ˣ, p ∣ G.index ∧
      ∀ n : ℤ, (∃ u ∈ H, (u : ZMod (∏ q ∈ Q, q)) = (n : ZMod (∏ q ∈ Q, q))) →
        ∃ v ∈ G, (v : ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) =
          (n : ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_reduce

end LarsenShiftedCarmichael
