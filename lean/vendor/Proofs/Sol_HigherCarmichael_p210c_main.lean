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
