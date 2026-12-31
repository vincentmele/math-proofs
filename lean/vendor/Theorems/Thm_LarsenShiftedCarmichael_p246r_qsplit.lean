/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_qsplit`, Prove2Me theorem a152de43-3d48-5578-92e5-d920012b0061
  https://prove2.me/theorems/a152de43-3d48-5578-92e5-d920012b0061
Statement by vincentmele, published 2026-12-30 00:56 UTC.
Proof used: accepted submission ef31f058-e000-429b-a710-e737e8be3c41 by vincentmele,
  submitted 2026-12-30 01:12 UTC, accepted 2026-12-30 01:14 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_qsplit.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:56 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_qsplit`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_qsplit

namespace LarsenShiftedCarmichael

theorem p246r_qsplit (y R X₁ : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ y)
    (ℓ m Nn : ℕ) (hℓ : 1 ≤ ℓ) (hA : ∀ q ∈ Q, ((q - 1) / 2).primeFactors.card = ℓ)
    (hm : ∀ g, (Q.filter fun q => g ∈ ((q - 1) / 2).primeFactors).card ≤ m) (hNn : 1 ≤ Nn)
    (Hfar : ∀ T ⊆ Q, T.Nonempty → (T.card : ℝ) ≤ R →
      ∀ χ₁ : DirichletCharacter ℂ (∏ q ∈ T, q), χ₁.IsPrimitive → ∀ j : ℕ, j < Nn →
        ∃ (η : ℝ) (F : Finset ℕ), 2 / (Nn : ℝ) ≤ η ∧ F ⊆ Q ∧
          (∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ₁ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) -
            j / (Nn : ℝ))) ∧
          X₁ ≤ (F.card : ℝ) ∧ X₁ ≤ η ^ 2 * (F.card : ℝ))
    (hQX : X₁ ≤ (Q.card : ℝ))
    (hsum : 2 * (((Q.card : ℝ) + 1) ^ ⌊R⌋₊ * y ^ ⌊R⌋₊ * Nn + 1) *
      Real.exp (-(X₁ / 2 ^ ℓ) / (8 * ℓ * m)) < 1) :
    ∃ Q₁ Q₂ : Finset ℕ, Q₁ ⊆ Q ∧ Q₂ ⊆ Q ∧ Disjoint Q₁ Q₂ ∧
      (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Disjoint ((q₁ - 1) / 2).primeFactors ((q₂ - 1) / 2).primeFactors) ∧
      (Q.card : ℝ) / 2 ^ ℓ / 2 < Q₁.card ∧ (Q.card : ℝ) / 2 ^ ℓ / 2 < Q₂.card ∧
      (∀ S ⊆ Q₁, (S.card : ℝ) ≤ R → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        X₁ / 2 ^ (ℓ + 3) ≤ ∑ q ∈ Q₂, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) ∧
      (∀ S ⊆ Q₂, (S.card : ℝ) ≤ R → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        X₁ / 2 ^ (ℓ + 3) ≤ ∑ q ∈ Q₁, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_qsplit

end LarsenShiftedCarmichael
