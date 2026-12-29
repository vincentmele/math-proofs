/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212c_weighted_selection`, Prove2Me theorem 7e327897-a224-5795-8df5-d2eb478d6936
  https://prove2.me/theorems/7e327897-a224-5795-8df5-d2eb478d6936
Submission dff01f1c-64ad-455f-b73a-a5db04ad7184 by vincentmele,
  submitted 2026-12-25 00:42 UTC, accepted 2026-12-25 00:43 UTC.
Statement by vincentmele, published 2026-12-25 00:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:43 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212c_weighted_selection`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_ABCarmichaelOmega_p212c_average_good_tuple
open Real Filter
open scoped Topology

namespace ABCarmichaelOmega

private theorem p212c_ws_main {ι : Type*} (k : ℕ) (hk : 1 ≤ k) (Qs : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hsymm : ∀ q ∈ Qs, ∀ q' ∈ Qs, rel q q' → rel q' q)
    (hdeg : ∀ q ∈ Qs, ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ q' ∈ Qs, q' ≠ q → rel q q' → q' ∈ s)
    (hn : 9 * (k : ℝ) ^ 2 ≤ 2 * Qs.card)
    (Xs : Finset ι) (w : ι → ℝ → ℝ) (g : ι → ℝ → ℕ → ℝ)
    (hw : ∀ x ∈ Xs, ContinuousOn (w x) (Set.Icc 0 1) ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x θ)
    (hgc : ∀ x ∈ Xs, ∀ q : ℕ, ContinuousOn (fun θ : ℝ => g x θ q) (Set.Icc 0 1))
    (hg0 : ∀ x θ q, 0 ≤ g x θ q)
    (hmean : ∀ x ∈ Xs, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∑ q ∈ Qs, g x θ q ≤ 0.71 * Qs.card) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧ (∀ j, qs j ∈ Qs) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ * ∏ j, g x θ (qs j)) ≤
        3 / 2 * (0.71 : ℝ) ^ k * ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ) := by
  classical
  set T : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Qs) with hT
  set M : ℝ := ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ) with hMdef
  have hIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc 0 1) → IntervalIntegrable f MeasureTheory.volume 0 1 :=
    fun hf => hf.intervalIntegrable_of_Icc zero_le_one
  have hprodc : ∀ x ∈ Xs, ∀ t : Fin k → ℕ,
      ContinuousOn (fun θ : ℝ => w x θ * ∏ i, g x θ (t i)) (Set.Icc 0 1) := fun x hx t =>
    (hw x hx).1.mul (continuousOn_finsetProd _ (fun i _ => hgc x hx (t i)))
  have hF0 : ∀ t : Fin k → ℕ, (∀ i, t i ∈ Qs) →
      0 ≤ ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ * ∏ i, g x θ (t i)) := by
    intro t _
    refine Finset.sum_nonneg (fun x hx => ?_)
    exact intervalIntegral.integral_nonneg zero_le_one
      (fun θ hθ => mul_nonneg ((hw x hx).2 θ hθ) (Finset.prod_nonneg (fun i _ => hg0 _ _ _)))
  have hM : 0 ≤ M :=
    Finset.sum_nonneg (fun x hx => intervalIntegral.integral_nonneg zero_le_one (fun θ hθ => (hw x hx).2 θ hθ))
  have hsum : ∑ t ∈ T, (∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ * ∏ i, g x θ (t i))) ≤
      M * ((0.71 : ℝ) ^ k * (Qs.card : ℝ) ^ k) := by
    rw [Finset.sum_comm, hMdef, Finset.sum_mul]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have hfs := intervalIntegral.integral_finsetSum (s := T)
      (f := fun t θ => w x θ * ∏ i, g x θ (t i)) (a := 0) (b := 1) (μ := MeasureTheory.volume)
      (fun t _ => hint (hprodc x hx t))
    rw [← hfs]
    have hpt : ∀ θ : ℝ, ∑ t ∈ T, w x θ * ∏ i, g x θ (t i) = w x θ * (∑ q ∈ Qs, g x θ q) ^ k := by
      intro θ
      rw [← Finset.mul_sum, ← Fin.prod_const k (∑ q ∈ Qs, g x θ q)]
      congr 1
      exact (Finset.prod_univ_sum (fun _ : Fin k => Qs) (fun _ q => g x θ q)).symm
    simp only [hpt]
    have hc : ∫ θ in (0 : ℝ)..1, w x θ * ((0.71 : ℝ) ^ k * (Qs.card : ℝ) ^ k) =
        (∫ θ in (0 : ℝ)..1, w x θ) * ((0.71 : ℝ) ^ k * (Qs.card : ℝ) ^ k) :=
      intervalIntegral.integral_mul_const _ _
    rw [← hc]
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
    · exact hint ((hw x hx).1.mul
        ((continuousOn_finsetSum _ (fun q _ => hgc x hx q)).pow k))
    · exact hint ((hw x hx).1.mul continuousOn_const)
    · intro θ hθ
      have h1 : (∑ q ∈ Qs, g x θ q) ^ k ≤ (0.71 : ℝ) ^ k * (Qs.card : ℝ) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Finset.sum_nonneg (fun q _ => hg0 _ _ _)) (hmean x hx θ hθ) k
      exact mul_le_mul_of_nonneg_left h1 ((hw x hx).2 θ hθ)
  obtain ⟨qs, hinj, hmem, hrel, hbd⟩ := p212c_average_good_tuple k hk Qs rel hsymm hdeg hn
    (fun t => ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ * ∏ i, g x θ (t i))) hF0 M hM hsum
  refine ⟨qs, hinj, hmem, hrel, ?_⟩
  calc _ ≤ 3 / 2 * M * (0.71 : ℝ) ^ k := hbd
    _ = _ := by rw [hMdef]; ring

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212c_weighted_selection {ι : Type*} (k : ℕ) (hk : 1 ≤ k) (Qs : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hsymm : ∀ q ∈ Qs, ∀ q' ∈ Qs, rel q q' → rel q' q)
    (hdeg : ∀ q ∈ Qs, ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ q' ∈ Qs, q' ≠ q → rel q q' → q' ∈ s)
    (hn : 9 * (k : ℝ) ^ 2 ≤ 2 * Qs.card)
    (Xs : Finset ι) (w : ι → ℝ → ℝ) (g : ι → ℝ → ℕ → ℝ)
    (hw : ∀ x ∈ Xs, ContinuousOn (w x) (Set.Icc 0 1) ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x θ)
    (hgc : ∀ x ∈ Xs, ∀ q : ℕ, ContinuousOn (fun θ : ℝ => g x θ q) (Set.Icc 0 1))
    (hg0 : ∀ x θ q, 0 ≤ g x θ q)
    (hmean : ∀ x ∈ Xs, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∑ q ∈ Qs, g x θ q ≤ 0.71 * Qs.card) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧ (∀ j, qs j ∈ Qs) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ * ∏ j, g x θ (qs j)) ≤
        3 / 2 * (0.71 : ℝ) ^ k * ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ) :=
  ABCarmichaelOmega.p212c_ws_main k hk Qs rel hsymm hdeg hn Xs w g hw hgc hg0 hmean
