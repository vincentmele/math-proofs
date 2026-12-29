/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217b_exists`, Prove2Me theorem 46207180-73b3-5f62-b27f-4f75a2c70e38
  https://prove2.me/theorems/46207180-73b3-5f62-b27f-4f75a2c70e38
Submission 28315b19-8947-45e7-be4a-dd77308e7756 by vincentmele,
  submitted 2026-12-25 04:40 UTC, accepted 2026-12-25 04:47 UTC.
Statement by vincentmele, published 2026-12-25 04:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217b_exists`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_scale_count_wide
import Theorems.Thm_ABCarmichaelOmega_p217b_scale
import Theorems.Thm_ABCarmichaelOmega_p217b_member
open ABCarmichael

namespace ABCarmichaelOmega

private theorem p217b_exists_main (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply 1 a b.natAbs α)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧ n.primeFactors.card = k ∧
        (n : ℝ) ≤ (k : ℝ) ^ ((k : ℝ) / (1 - η)) := by
  have hη'0 : 0 < min η ((1 - α) / 2) := lt_min hη₀ (by linarith)
  have hS' : Supply 1 a (b * 1).natAbs α := by rwa [mul_one]
  obtain ⟨x₀, hx₀⟩ := scale_count_wide hGRH 1 le_rfl a b 1 ha hb one_ne_zero 1 le_rfl
    (Nat.coprime_one_left _) α hα₀ hα₁ hS' (1 / 2) (by norm_num) (min η ((1 - α) / 2)) hη'0
  obtain ⟨k₁, hk₁⟩ := p217b_scale α (min η ((1 - α) / 2)) η
    (max x₀ ((((2 * a * b).natAbs : ℕ) : ℝ) ^ 2 + 1)) hα₀ (by linarith) hη'0 (min_le_left _ _) hη₁
    (min_le_right _ _)
  refine ⟨max k₁ 2, fun k hk => ?_⟩
  have hk₁' : k₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨hA, hB, hC, hD⟩ := hk₁ k hk₁'
  have hxx₀ : x₀ ≤ (k : ℝ) ^ (1 / (1 - min η ((1 - α) / 2))) := le_trans (le_max_left _ _) hA
  have hxM : (((2 * a * b).natAbs : ℕ) : ℝ) ^ 2 + 1 ≤ (k : ℝ) ^ (1 / (1 - min η ((1 - α) / 2))) :=
    le_trans (le_max_right _ _) hA
  have hsq : (((2 * a * b).natAbs : ℕ) : ℝ) < Real.sqrt ((k : ℝ) ^ (1 / (1 - min η ((1 - α) / 2)))) := by
    rw [Real.lt_sqrt (Nat.cast_nonneg _)]
    linarith
  have hcount := hx₀ _ hxx₀ k hB hC
  have hpos := Real.exp_pos ((1 - 1 / 2) * (k : ℝ) *
    Real.log ((k : ℝ) ^ (1 / (1 - min η ((1 - α) / 2))) / k))
  have hne : (exactOmegaSet 1 a b 1 1 ((k : ℝ) ^ (1 / (1 - min η ((1 - α) / 2)))) k).ncard ≠ 0 := by
    intro h
    rw [h] at hcount
    simp only [Nat.cast_zero] at hcount
    linarith
  obtain ⟨n, hn⟩ := Set.nonempty_of_ncard_ne_zero hne
  obtain ⟨h1, h2, h3, h4⟩ := p217b_member a b ha hb _ k hk2 hsq n hn
  exact ⟨n, h1, h2, h3, h4.trans hD⟩

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217b_exists (hGRH : ABCarmichael.GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : ABCarmichael.Supply 1 a b.natAbs α)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ n : ℕ, ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
        n.primeFactors.card = k ∧ (n : ℝ) ≤ (k : ℝ) ^ ((k : ℝ) / (1 - η)) :=
  ABCarmichaelOmega.p217b_exists_main hGRH a b ha hb α hα₀ hα₁ hS η hη₀ hη₁
