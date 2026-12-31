/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246d_products`, Prove2Me theorem 95b69511-ef34-54b2-8562-a71fc423187a
  https://prove2.me/theorems/95b69511-ef34-54b2-8562-a71fc423187a
Statement by vincentmele, published 2026-12-30 01:43 UTC.
Proof used: accepted submission 26364cf7-c42e-46e0-8b1c-e5a732526810 by vincentmele,
  submitted 2026-12-30 01:47 UTC, accepted 2026-12-30 01:50 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246d_products.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 01:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246d_products`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246d_products

namespace LarsenShiftedCarmichael

theorem p246d_products (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (w : ℕ) (hw : ∃ u : ℕ, w ≡ 2 * u [MOD ℓ₀]) :
    ∃ l₀ : ℕ, ∀ (Q₁ Q₂ P : Finset ℕ),
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Odd ((q - 1) / 2) ∧ Nat.Coprime ((q - 1) / 2) ℓ₀) →
      Disjoint Q₁ Q₂ → (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) →
      l₀ ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) →
      Real.log ((∏ q ∈ Q₁ ∪ Q₂, q : ℕ) : ℝ) ≤ (carLam (∏ q ∈ Q₁ ∪ Q₂, q) : ℝ) / (4 * ℓ₀) →
      P.card = carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 → (∀ p ∈ P, p.Prime ∧ Nat.Coprime p (∏ q ∈ Q₁ ∪ Q₂, q)) →
      (∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
          (((P.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (P.card : ℝ) / 2) →
      ∀ sq : ℕ, IsSquare (sq : ZMod (∏ q ∈ Q₂, q)) → Nat.Coprime sq (∏ q ∈ Q₂, q) →
        (2 : ℝ) ^ P.card / (2 * (ℓ₀ : ℝ) ^ 2 * (Nat.totient (∏ q ∈ Q₂, q) : ℝ) *
            (P.card : ℝ) ^ (carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 2)) ≤
          (((P.powerset.filter fun S => S.card ≡ w [MOD ℓ₀] ∧ (∏ p ∈ S, p) ≡ 1 [MOD ∏ q ∈ Q₁, q] ∧
              (∏ p ∈ S, p) ≡ sq [MOD ∏ q ∈ Q₂, q]).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246d_products

end LarsenShiftedCarmichael
