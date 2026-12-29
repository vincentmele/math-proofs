/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cp_engine`, Prove2Me theorem fa7fb127-cf48-5a14-870b-9788ae458358
  https://prove2.me/theorems/fa7fb127-cf48-5a14-870b-9788ae458358
Submission a22d09b4-6f1f-419f-a685-dea20438b4d8 by vincentmele,
  submitted 2026-12-23 04:52 UTC, accepted 2026-12-23 05:27 UTC.
Statement by vincentmele, published 2026-12-23 04:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cp_engine`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_correction_primes
import Theorems.Thm_ABCarmichael_equidistribution
open Real Filter
open scoped Topology

namespace ABCarmichael

private def p186_EngineProp (C₁ X₀ : ℝ) : Prop :=
    ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D : ℝ, X ≤ D →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    3 / 2 * (15 * X / ((1 / 3 : ℝ) ^ 2 * P.card * Real.log X)) * (0.71 : ℝ) ^ k ≤ 1 / 8 →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → (∀ j, qs j ∉ P') →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      Real.log (8 * D) ≤
        ρ * (1 - ρ) * ((P'.card : ℝ) - (1 / 3 : ℝ) * P.card - ((P \ P').card : ℝ)) →
      Nat.gcd L' k₀ = 1 →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        3 / (4 * (Nat.totient L' : ℝ)) ≤ subsetProductProb P' qs ρ L' g

private theorem p186_engine (hGRH : GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ 3 ≤ X₀ ∧ p186_EngineProp C₁ X₀ := by
  obtain ⟨C₁, X₀, hC₁, hcorr⟩ := correction_primes hGRH
  obtain ⟨C₂, X₂, hC₂, hequi⟩ := equidistribution hGRH
  refine ⟨max C₁ C₂, max (max X₀ X₂) 3, le_trans hC₁ (le_max_left _ _), le_max_right _ _, ?_⟩
  unfold p186_EngineProp
  intro X hX k₀ hk₀ A hA hAu P hP D hXD hhyp k hk hk2 hK rel hsymm hcard
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hX₀ : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX₂ : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hk₀R : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hR : 0 ≤ Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀) := by
    have h1 : 0 ≤ Real.log (3 * D * k₀) := Real.log_nonneg (by first | linarith | nlinarith)
    positivity
  have hhyp1 : 10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card := by
    refine le_trans ?_ hhyp
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) (Nat.cast_nonneg _)) hR
  have hhyp2 : 10 ^ 4 * C₂ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card := by
    refine le_trans ?_ hhyp
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (Nat.cast_nonneg _)) hR
  obtain ⟨qs, hqinj, hqprops, hqrel, hsum⟩ := hcorr X hX₀ k₀ hk₀ A hA hAu P hP D (1 / 3)
    hXD (by norm_num) le_rfl hhyp1 k hk hk2 rel hsymm hcard
  refine ⟨qs, hqinj, hqprops, hqrel, ?_⟩
  intro L' hL1 hLD P' hP'P hqP ρ hρ0 hρ1 hcop1 hcop2 hdec hgcd g hg
  have := (hequi X hX₂ k₀ hk₀ A hA hAu P hP D (1 / 3) hXD (by norm_num) le_rfl hhyp2 k hk hk2
    rel hsymm hcard hK qs hqinj hqprops hqrel hsum L' hL1 hLD P' hP'P hqP ρ hρ0 hρ1 hcop1 hcop2
    hdec g hg).2 hgcd
  exact this.1

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cp_engine (hGRH : GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ 3 ≤ X₀ ∧ (∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D : ℝ, X ≤ D →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ (1 / 3 : ℝ) ^ 2 * P.card →
    ∀ k : ℕ, 1 ≤ k → 18 * (k : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    3 / 2 * (15 * X / ((1 / 3 : ℝ) ^ 2 * P.card * Real.log X)) * (0.71 : ℝ) ^ k ≤ 1 / 8 →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → (∀ j, qs j ∉ P') →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      Real.log (8 * D) ≤
        ρ * (1 - ρ) * ((P'.card : ℝ) - (1 / 3 : ℝ) * P.card - ((P \ P').card : ℝ)) →
      Nat.gcd L' k₀ = 1 →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        3 / (4 * (Nat.totient L' : ℝ)) ≤ subsetProductProb P' qs ρ L' g) :=
  p186_engine hGRH
