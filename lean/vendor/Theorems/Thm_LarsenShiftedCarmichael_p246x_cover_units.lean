/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246x_cover_units`, Prove2Me theorem 9b29bb36-5c74-552a-8d42-e3e9a01612e3
  https://prove2.me/theorems/9b29bb36-5c74-552a-8d42-e3e9a01612e3
Statement by vincentmele, published 2026-12-30 00:43 UTC.
Proof used: accepted submission 411bceeb-8db3-4ef4-bd30-8c373e925e05 by vincentmele,
  submitted 2026-12-30 00:43 UTC, accepted 2026-12-30 00:45 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246x_cover_units.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_cover_units`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246x_cover_units

namespace LarsenShiftedCarmichael

open Classical in
theorem p246x_cover_units (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k n : ℕ) (hk : 0 < k)
    (u : ℕ → (ZMod k)ˣ) (hu : ∀ p ∈ P, ((u p : (ZMod k)ˣ) : ZMod k) = (p : ZMod k)) (R η : ℝ)
    (hgood : ∀ S ⊆ Finset.range k, R * (S.card : ℝ) ≤ k →
      ((((P.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k ∈ S).card : ℝ) <
        η * (((P.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ))
    (S : Finset (ZMod k)ˣ) (hS : R * (S.card : ℝ) ≤ k) :
    (((P.powersetCard n).filter fun T => (∏ p ∈ T, u p) ∈ S).card : ℝ) ≤ η * (P.card.choose n : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_cover_units

end LarsenShiftedCarmichael
