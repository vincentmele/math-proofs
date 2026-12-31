/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_piece`, Prove2Me theorem 347c5c35-aed5-5ca8-9ffa-16842f3536ed
  https://prove2.me/theorems/347c5c35-aed5-5ca8-9ffa-16842f3536ed
Statement by vincentmele, published 2026-12-30 04:59 UTC.
Proof used: accepted submission 38cb5de6-7eb0-4701-8f0d-48dc593a2400 by vincentmele,
  submitted 2026-12-30 05:16 UTC, accepted 2026-12-30 05:17 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_piece.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:59 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_piece`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_piece

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_piece (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (w : ℕ) (hw : ∃ u : ℕ, w ≡ 2 * u [MOD ℓ₀]) :
    ∃ l₀ : ℕ, ∀ (Q₁ Q₂ C : Finset ℕ) (k τ Hmax : ℕ) (Bf : Finset ℕ → Finset ℕ),
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Odd ((q - 1) / 2) ∧ Nat.Coprime ((q - 1) / 2) ℓ₀) →
      Disjoint Q₁ Q₂ → (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) →
      l₀ ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) →
      Real.log ((∏ q ∈ Q₁ ∪ Q₂, q : ℕ) : ℝ) ≤ (carLam (∏ q ∈ Q₁ ∪ Q₂, q) : ℝ) / (4 * ℓ₀) →
      (∀ p ∈ C, p.Prime ∧ Nat.Coprime p (∏ q ∈ Q₁ ∪ Q₂, q)) →
      carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 ≤ C.card →
      (∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
          (((C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (C.card : ℝ) / 4) →
      (∀ T ∈ C.powersetCard (carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10), Bf T ⊆ T ∧
        (∏ p ∈ Bf T, p) ≡ 1 [MOD ∏ q ∈ Q₁ ∪ Q₂, q] ∧ (Bf T).card ≡ 0 [MOD ℓ₀]) →
      IsSquare ((τ : ℕ) : ZMod (∏ q ∈ Q₂, q)) → Nat.Coprime τ (∏ q ∈ Q₂, q) → Nat.Coprime τ k →
      (∀ A ⊆ C, A.card ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 → ∀ τ' : ℕ, Nat.Coprime τ' k →
        ∃ s < Hmax, ∃ T : Fin s → Finset ℕ,
          (∀ i, T i ∈ C.powersetCard (carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10)) ∧
          (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) ∧
          ∃ mo : ℕ, Odd mo ∧ ((∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p) ^ mo ≡ τ' ^ mo [MOD k]) →
      ∃ A' ⊆ C, A'.card ≤ Hmax * carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 ∧
        (∏ p ∈ A', p) ≡ 1 [MOD ∏ q ∈ Q₁, q] ∧ (∏ p ∈ A', p) ≡ τ [MOD ∏ q ∈ Q₂, q] ∧
        A'.card ≡ w [MOD ℓ₀] ∧ ∃ mo : ℕ, Odd mo ∧ (∏ p ∈ A', p) ^ mo ≡ τ ^ mo [MOD k] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_piece

end LarsenShiftedCarmichael
