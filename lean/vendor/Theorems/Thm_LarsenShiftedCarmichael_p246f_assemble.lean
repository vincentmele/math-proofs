/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_assemble`, Prove2Me theorem 8924baf0-98d1-54dd-a506-7830051c0072
  https://prove2.me/theorems/8924baf0-98d1-54dd-a506-7830051c0072
Statement by vincentmele, published 2026-12-30 04:45 UTC.
Proof used: accepted submission 79bf2870-5de0-4fbc-85a7-0968146ea311 by vincentmele,
  submitted 2026-12-30 04:47 UTC, accepted 2026-12-30 04:48 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_assemble.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:45 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_assemble`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_assemble

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_assemble (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0) (m q₀ : ℕ) (hm : 0 < m) (hq₀ : 0 < q₀)
    (a₀ : ℤ) (ℓ₀ : ℕ) (hpar : a = -1 → Even ℓ₀)
    (L₁ L₂ k₁ k₂ τ : ℕ) (hk₁ : Nat.Coprime k₁ L₁) (hk₂ : Nat.Coprime k₂ L₂)
    (hτ₁ : (m : ℤ) * τ ≡ b [ZMOD ((k₁ * L₁ : ℕ) : ℤ)]) (hτ₂ : (m : ℤ) * τ ≡ b [ZMOD ((k₂ * L₂ : ℕ) : ℤ)])
    (C₁ C₂ : Finset ℕ) (hC : Disjoint C₁ C₂)
    (hC₁ : ∀ p ∈ C₁, p.Prime ∧ b.natAbs < p ∧ m < p ∧ q₀ < p ∧ 2 < p ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
      ∃ d : ℕ, d ∣ L₁ ∧ (p : ℤ) = d * k₁ + a)
    (hC₂ : ∀ p ∈ C₂, p.Prime ∧ b.natAbs < p ∧ m < p ∧ q₀ < p ∧ 2 < p ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
      ∃ d : ℕ, d ∣ L₂ ∧ (p : ℤ) = d * k₂ + a)
    (A₁ A₂ : Finset ℕ) (hA₁ : A₁ ⊆ C₁) (hA₂ : A₂ ⊆ C₂)
    (hA₁L : (∏ p ∈ A₁, p) ≡ 1 [MOD L₁] ∧ (∏ p ∈ A₁, p) ≡ τ [MOD L₂] ∧ A₁.card ≡ 2 [MOD ℓ₀])
    (hA₂L : (∏ p ∈ A₂, p) ≡ τ [MOD L₁] ∧ (∏ p ∈ A₂, p) ≡ 1 [MOD L₂] ∧ A₂.card ≡ 0 [MOD ℓ₀])
    (Z₁ Z₂ : Finset (Finset ℕ))
    (hZ₁ : ∀ T ∈ Z₁, T ⊆ C₁ \ A₁ ∧ (∏ p ∈ T, p) ≡ 1 [MOD L₁ * L₂] ∧
      (∏ p ∈ A₁, p) * (∏ p ∈ T, p) ≡ τ [MOD k₂] ∧ T.card ≡ 0 [MOD ℓ₀])
    (hZ₂ : ∀ T ∈ Z₂, T ⊆ C₂ \ A₂ ∧ (∏ p ∈ T, p) ≡ 1 [MOD L₁ * L₂] ∧
      (∏ p ∈ A₂, p) * (∏ p ∈ T, p) ≡ τ [MOD k₁] ∧ T.card ≡ 0 [MOD ℓ₀])
    (X : ℝ) (hX : ∀ T₁ ∈ Z₁, ∀ T₂ ∈ Z₂, ((∏ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂, p : ℕ) : ℝ) ≤ X) :
    ((Z₁.card * Z₂.card : ℕ) : ℝ) ≤ (seedCount a b m q₀ a₀ ℓ₀ X : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_assemble

end LarsenShiftedCarmichael
