/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_qfinish`, Prove2Me theorem c89aa310-eda7-51a2-b254-a51d08638531
  https://prove2.me/theorems/c89aa310-eda7-51a2-b254-a51d08638531
Statement by vincentmele, published 2026-12-30 00:53 UTC.
Proof used: accepted submission 781acee2-f275-460b-948b-e8ebb2928b0b by vincentmele,
  submitted 2026-12-30 01:19 UTC, accepted 2026-12-30 01:20 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_qfinish.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:53 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_qfinish`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_qfinish

namespace LarsenShiftedCarmichael

open Classical in
theorem p246r_qfinish (y : ℝ) (hy : 1 ≤ y) (Q₀ : Finset ℕ) (hQ₀ : ∀ q ∈ Q₀, q.Prime ∧ (q : ℝ) ≤ y)
    (A : ℕ → Finset ℕ) (π : ℕ → ℝ) (π₃ : ℝ) (ℓ k m Nn : ℕ) (hNn : 1 ≤ Nn)
    (hπ : ∀ p ∈ Q₀.biUnion A, 0 ≤ π p ∧ π p ≤ 1) (hπ₃ : 0 ≤ π₃ ∧ π₃ ≤ 1)
    (hA : ∀ q ∈ Q₀, (A q).card ≤ ℓ) (D M X₀ : ℝ) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M)
    (hD : ∀ q ∈ Q₀, ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧ ¬ Disjoint (A q) (A q')),
      π₃ * ∏ a ∈ A q' \ A q, π a ≤ D)
    (hM : ∀ p ∈ Q₀.biUnion A, ∀ C ⊆ Q₀.biUnion A, C.card ≤ (k - 1) * (ℓ + 1) →
      ∑ q ∈ Q₀.filter (fun q => p ∈ A q), ∏ a ∈ A q \ C, π a ≤ M)
    (h1 : ((Q₀.biUnion A).card : ℝ) * ((((k - 1) * (ℓ + 1) : ℕ) + π₃ * M) / ((m : ℝ) + 1)) ^ k ≤ 1 / 6)
    (h2 : ∑ T ∈ Q₀.powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ m ∧
        ∃ χ : DirichletCharacter ℂ (∏ q ∈ T, q), χ.IsPrimitive ∧
          (Q₀.card.choose (2 * T.card) : ℝ) / 4 <
            ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖),
      π₃ ^ T.card ≤ 1 / 6)
    (h3 : ((Q₀.card : ℝ) + 1) ^ m * y ^ m * Nn * Real.exp (-X₀ / (8 * (1 + D))) ≤ 1 / 6)
    (hQ₀X : X₀ ≤ π₃ * ∑ q ∈ Q₀, ∏ a ∈ A q, π a)
    (Hfar : ∀ T ⊆ Q₀, T.card ≤ m → T.Nonempty → ∀ χ : DirichletCharacter ℂ (∏ q ∈ T, q), χ.IsPrimitive →
      ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
        (Q₀.card.choose (2 * T.card) : ℝ) / 4 → ∀ j : ℕ, j < Nn →
      ∃ (F : Finset ℕ) (η : ℝ), F ⊆ Q₀ ∧ X₀ ≤ π₃ * ∑ q ∈ F, ∏ a ∈ A q, π a ∧ 2 / (Nn : ℝ) ≤ η ∧
        X₀ ≤ η ^ 2 * (π₃ * ∑ q ∈ F, ∏ a ∈ A q, π a) ∧
        ∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - j / (Nn : ℝ))) :
    ∃ Q ⊆ Q₀,
      ((Q.biUnion A).card : ℝ) < 10 * ∑ p ∈ Q₀.biUnion A, π p + 1 ∧
      (Q.card : ℝ) < 10 * (π₃ * ∑ q ∈ Q₀, ∏ a ∈ A q, π a) + 1 ∧
      π₃ * (∑ q ∈ Q₀, ∏ a ∈ A q, π a) / 2 < Q.card ∧
      (∀ p, (Q.filter fun q => p ∈ A q).card ≤ m) ∧
      ∀ T ⊆ Q, T.Nonempty → T.card ≤ m → ∀ χ : DirichletCharacter ℂ (∏ q ∈ T, q), χ.IsPrimitive →
        ∀ j : ℕ, j < Nn → ∃ (η : ℝ) (F : Finset ℕ), 2 / (Nn : ℝ) ≤ η ∧ F ⊆ Q ∧
          (∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) -
            j / (Nn : ℝ))) ∧
          X₀ / 2 < (F.card : ℝ) ∧ X₀ / 2 < η ^ 2 * (F.card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_qfinish

end LarsenShiftedCarmichael
