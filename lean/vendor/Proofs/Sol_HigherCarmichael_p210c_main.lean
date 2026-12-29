/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210c_main`, Prove2Me theorem 03fffdd0-2d21-53db-a045-449beda5ca2d
  https://prove2.me/theorems/03fffdd0-2d21-53db-a045-449beda5ca2d
Submission 6874928e-154d-4fe9-b2c4-5a2de26aafae by vincentmele,
  submitted 2026-12-24 17:10 UTC, accepted 2026-12-24 17:10 UTC.
Statement by vincentmele, published 2026-12-24 17:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:10 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210c_main`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_HigherCarmichael_p210c_colour
import Theorems.Thm_HigherCarmichael_p210c_crt
import Theorems.Thm_HigherCarmichael_p210c_few
open Real Filter
open scoped Topology

theorem _root_.P2MRelease.sol_HigherCarmichael_p210c_main (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ (P : Finset ℕ) (m : ℕ → ℕ),
      (∀ p ∈ P, m p ≠ 0 ∧ (m p : ℝ) ≤ x ^ 5) →
      (∀ ℓ : ℕ, ((P.filter (fun p => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ m p)).image (fun p => p % ℓ)).card ≤ 4) →
      (∀ p ∈ P, ∀ q ∈ P,
        (∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m p → ℓ ∣ m q → p % ℓ = q % ℓ) →
          p ≡ q [MOD Nat.gcd (m p) (m q)]) →
      ∃ P₁ ⊆ P, x ^ (-ε) * (P.card : ℝ) ≤ (P₁.card : ℝ) ∧ ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD m p] := by
  obtain ⟨X', hX'⟩ := HigherCarmichael.p210c_few ε hε
  refine ⟨max X' 1, fun x hx P m hm hcol hloc => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X' ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hmem : ∀ p ∈ P, ∀ ℓ : ℕ,
      ℓ ∈ (m p).primeFactors.filter (fun ℓ => 5 ≤ ℓ) ↔ ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ m p := by
    intro p hp ℓ
    simp only [Finset.mem_filter, Nat.mem_primeFactors, (hm p hp).1, ne_eq, not_false_eq_true,
      and_true]
    tauto
  obtain ⟨P₁, hP₁, hcomp, hsum⟩ := HigherCarmichael.p210c_colour 4 (by norm_num)
    (fun p => (m p).primeFactors.filter (fun ℓ => 5 ≤ ℓ)) (fun ℓ p => p % ℓ) P (by
      intro ℓ
      have : P.filter (fun p => ℓ ∈ (m p).primeFactors.filter (fun ℓ => 5 ≤ ℓ)) =
          P.filter (fun p => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ m p) :=
        Finset.filter_congr (fun p hp => hmem p hp ℓ)
      rw [this]
      exact hcol ℓ)
  obtain ⟨g, hg⟩ := HigherCarmichael.p210c_crt P₁ m (fun p hp => (hm p (hP₁ hp)).1) (by
    intro p hp q hq
    apply hloc p (hP₁ hp) q (hP₁ hq)
    intro ℓ hℓ h5 hpℓ hqℓ
    exact hcomp ℓ p hp q hq ((hmem p (hP₁ hp) ℓ).mpr ⟨hℓ, h5, hpℓ⟩)
      ((hmem q (hP₁ hq) ℓ).mpr ⟨hℓ, h5, hqℓ⟩))
  refine ⟨P₁, hP₁, ?_, g, hg⟩
  have hsum' : ∑ p ∈ P, ((4 : ℝ)⁻¹) ^ ((m p).primeFactors.filter (fun ℓ => 5 ≤ ℓ)).card
      ≤ (P₁.card : ℝ) := by simpa using hsum
  refine le_trans ?_ hsum'
  have hterm : ∀ p ∈ P, x ^ (-ε) ≤ ((4 : ℝ)⁻¹) ^ ((m p).primeFactors.filter (fun ℓ => 5 ≤ ℓ)).card := by
    intro p hp
    have h1 := hX' x hxX (m p) (hm p hp).1 (hm p hp).2
    have h2 : (4 : ℝ) ^ ((m p).primeFactors.filter (fun ℓ => 5 ≤ ℓ)).card ≤
        (4 : ℝ) ^ (m p).primeFactors.card :=
      pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)
    rw [Real.rpow_neg hxpos.le, inv_pow]
    exact inv_anti₀ (by positivity) (h2.trans h1)
  calc x ^ (-ε) * (P.card : ℝ) = ∑ p ∈ P, x ^ (-ε) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum hterm
