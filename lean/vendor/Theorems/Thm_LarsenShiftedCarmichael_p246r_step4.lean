/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_step4`, Prove2Me theorem 3148ae6c-5a27-56ed-8359-9f44732a326a
  https://prove2.me/theorems/3148ae6c-5a27-56ed-8359-9f44732a326a
Statement by vincentmele, published 2026-12-30 00:51 UTC.
Proof used: accepted submission c68f576c-f853-4468-8297-0d4db87a0c8c by vincentmele,
  submitted 2026-12-30 01:05 UTC, accepted 2026-12-30 01:06 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_step4.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:51 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_step4`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_step4

namespace LarsenShiftedCarmichael

theorem p246r_step4 (Q₁ Q₂ : Finset ℕ) (hQ : ∀ q ∈ Q₁ ∪ Q₂, q.Prime) (hdisj : Disjoint Q₁ Q₂)
    (R V₀ : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (H : ∀ T ⊆ Q₁, T.Nonempty → (T.card : ℝ) ≤ R → ∀ (d : ℕ), d = ∏ q ∈ T, q →
      ∀ χ₁ : DirichletCharacter ℂ d, χ₁.IsPrimitive → ∀ k : ℕ, k < N → ∃ η : ℝ, 2 / N ≤ η ∧
        V₀ ≤ η ^ 2 * ((Q₂.filter fun q : ℕ =>
          η ≤ distNearestInt (Complex.arg (χ₁ (q : ZMod d)) / (2 * Real.pi) - k / N)).card : ℝ)) :
    ∀ S ⊆ Q₁, (S.card : ℝ) ≤ R → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
      V₀ / 4 ≤ ∑ q ∈ Q₂, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) / (2 * Real.pi) - β) ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_step4

end LarsenShiftedCarmichael
