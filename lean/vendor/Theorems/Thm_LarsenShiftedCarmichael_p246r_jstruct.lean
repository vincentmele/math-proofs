/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_jstruct`, Prove2Me theorem 09500d56-b908-575b-8a4c-14780b9cb08f
  https://prove2.me/theorems/09500d56-b908-575b-8a4c-14780b9cb08f
Statement by vincentmele, published 2026-12-30 00:46 UTC.
Proof used: accepted submission 165608bb-478e-4a90-99f9-fee7d56f4f48 by vincentmele,
  submitted 2026-12-30 01:14 UTC, accepted 2026-12-30 01:17 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_jstruct.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:46 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_jstruct`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_jstruct

namespace LarsenShiftedCarmichael

theorem p246r_jstruct (Q₀ : Finset ℕ) (A : ℕ → Finset ℕ) (π : ℕ → ℝ) (π₃ : ℝ)
    (hπ : ∀ p ∈ Q₀.biUnion A, 0 ≤ π p ∧ π p ≤ 1) (hπ₃ : 0 ≤ π₃ ∧ π₃ ≤ 1) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ q ∈ Q₀, ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧ ¬ Disjoint (A q) (A q')),
      π₃ * ∏ a ∈ A q' \ A q, π a ≤ D)
    (F : Finset ℕ) (hF : F ⊆ Q₀) :
    ∑ S ∈ ((Q₀.biUnion A).disjSum Q₀).powerset.filter (fun S =>
        ((F.filter fun q => (A q).disjSum {q} ⊆ S).card : ℝ) ≤ π₃ * (∑ q ∈ F, ∏ a ∈ A q, π a) / 2),
      (∏ a ∈ (Q₀.biUnion A).disjSum Q₀,
        if a ∈ S then Sum.elim π (fun _ => π₃) a else 1 - Sum.elim π (fun _ => π₃) a) ≤
      Real.exp (-(π₃ * ∑ q ∈ F, ∏ a ∈ A q, π a) / (8 * (1 + D))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_jstruct

end LarsenShiftedCarmichael
