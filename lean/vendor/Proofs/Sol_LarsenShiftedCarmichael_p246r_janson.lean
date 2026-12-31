/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_janson`, Prove2Me theorem a5dd8851-c8a0-5950-bce2-c458d0e6a35c
  https://prove2.me/theorems/a5dd8851-c8a0-5950-bce2-c458d0e6a35c
Submission 851883da-1841-4d36-8d8b-37598b2188b1 by vincentmele,
  submitted 2026-12-30 01:11 UTC, accepted 2026-12-30 01:14 UTC.
Statement by vincentmele, published 2026-12-30 00:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:14 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_janson`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246r_pm_basic

/-!
# Janson's inequality (lower tail) for independent inclusions with arbitrary probabilities

Proof: the Laplace transform `Ψ(λ) = E e^{-λX}` satisfies `-Ψ'(λ) ≥ (μ - λΔ) Ψ(λ)` for `λ ≥ 0`, by the
Harris (FKG) inequality on the product measure restricted to `{A_q ⊆ S}` and independence; so
`log Ψ(λ) ≤ -λμ + λ²Δ/2`, and Markov's inequality at `λ = μ/(2Δ)` gives the bound.
-/

namespace LarsenShiftedCarmichael

open Finset

section
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

private theorem jw_nonneg (Γ : Finset α) (p : α → ℝ) (hp : ∀ a ∈ Γ, 0 ≤ p a ∧ p a ≤ 1) (S : Finset α) :
    0 ≤ ∏ a ∈ Γ, (if a ∈ S then p a else 1 - p a) := by
  refine Finset.prod_nonneg fun a ha => ?_
  split_ifs
  · exact (hp a ha).1
  · linarith [(hp a ha).2]

private theorem jw_mul (Γ : Finset α) (p : α → ℝ) (s t : Finset α) :
    (∏ a ∈ Γ, (if a ∈ s then p a else 1 - p a)) * (∏ a ∈ Γ, (if a ∈ t then p a else 1 - p a)) =
      (∏ a ∈ Γ, (if a ∈ s ∩ t then p a else 1 - p a)) *
        (∏ a ∈ Γ, (if a ∈ s ∪ t then p a else 1 - p a)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp [hs, ht, mul_comm]

private theorem jw_sub (Γ : Finset α) (p : α → ℝ) (B : Finset α) (hB : B ⊆ Γ) :
    ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * (if B ⊆ S then (1 : ℝ) else 0) =
      ∏ a ∈ B, p a := by
  have h := (p246r_pm_basic Γ p).2 B hB (fun _ => 1) (fun _ => rfl)
  rw [h]
  simp only [mul_one]
  rw [(p246r_pm_basic Γ p).1, mul_one]

private theorem jcard_cast (F : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ((F.filter P).card : ℝ) = ∑ q ∈ F, (if P q then (1 : ℝ) else 0) := by
  rw [Finset.card_filter]
  push_cast
  rfl

/-- The Harris step for one index `q`. -/
private theorem jharris (Γ : Finset α) (p : α → ℝ) (hp : ∀ a ∈ Γ, 0 ≤ p a ∧ p a ≤ 1)
    (F : Finset ι) (A : ι → Finset α) (hA : ∀ q ∈ F, A q ⊆ Γ) (lam : ℝ) (hlam : 0 ≤ lam)
    (q : ι) (hq : q ∈ F) :
    ((∏ a ∈ A q, p a) - lam * ∑ q' ∈ F,
        (if q = q' ∨ ¬ Disjoint (A q) (A q') then ∏ a ∈ A q ∪ A q', p a else 0)) *
      ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) *
        Real.exp (-(lam * ((F.filter fun q => A q ⊆ S).card : ℝ))) ≤
    ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) *
      (if A q ⊆ S then Real.exp (-(lam * ((F.filter fun q => A q ⊆ S).card : ℝ))) else 0) := by
  classical
  set W : Finset α → ℝ := fun S => ∏ a ∈ Γ, if a ∈ S then p a else 1 - p a with hWdef
  have hW0 : ∀ S, 0 ≤ W S := fun S => jw_nonneg Γ p hp S
  set P : ι → Prop := fun q' => q = q' ∨ ¬ Disjoint (A q) (A q') with hPdef
  set X : Finset α → ℝ := fun S => ((F.filter fun q => A q ⊆ S).card : ℝ) with hXdef
  set Y : Finset α → ℝ := fun S => ((F.filter fun q' => A q' ⊆ S ∧ P q').card : ℝ) with hYdef
  set Z : Finset α → ℝ := fun S => ((F.filter fun q' => A q' ⊆ S ∧ ¬ P q').card : ℝ) with hZdef
  have hXYZ : ∀ S, X S = Y S + Z S := by
    intro S
    simp only [hXdef, hYdef, hZdef]
    rw [← Finset.filter_filter, ← Finset.filter_filter]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := F.filter fun q => A q ⊆ S) P).symm
  have hY0 : ∀ S, 0 ≤ Y S := fun S => Nat.cast_nonneg _
  have hZ0 : ∀ S, 0 ≤ Z S := fun S => Nat.cast_nonneg _
  have hYmono : ∀ s t : Finset α, s ⊆ t → Y s ≤ Y t := by
    intro s t hst
    simp only [hYdef]
    exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right F
      (p := fun q' => A q' ⊆ s ∧ P q') (q := fun q' => A q' ⊆ t ∧ P q')
      (fun q' _ h => ⟨h.1.trans hst, h.2⟩))
  have hZmono : ∀ s t : Finset α, s ⊆ t → Z s ≤ Z t := by
    intro s t hst
    simp only [hZdef]
    exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right F
      (p := fun q' => A q' ⊆ s ∧ ¬ P q') (q := fun q' => A q' ⊆ t ∧ ¬ P q')
      (fun q' _ h => ⟨h.1.trans hst, h.2⟩))
  have hZind : ∀ S, Z S = Z (S \ A q) := by
    intro S
    simp only [hZdef]
    congr 2
    refine Finset.filter_congr fun q' _ => ?_
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Finset.subset_sdiff.2 ⟨h1, ?_⟩, h2⟩
      have : ¬ (q = q' ∨ ¬ Disjoint (A q) (A q')) := h2
      push_neg at this
      exact this.2.symm
    · rintro ⟨h1, h2⟩
      exact ⟨(Finset.subset_sdiff.1 h1).1, h2⟩
  -- the measure ν = W · 1[A q ⊆ S] and the functions f, g
  set ν : Finset α → ℝ := fun S => W S * (if A q ⊆ S then 1 else 0) with hνdef
  set f : Finset α → ℝ := fun S => Real.exp (-(lam * Y S)) with hfdef
  set g : Finset α → ℝ := fun S => Real.exp (-(lam * Z S)) with hgdef
  have hν0 : ∀ S, 0 ≤ ν S := fun S => mul_nonneg (hW0 S) (by split_ifs <;> norm_num)
  have hf0 : ∀ S, 0 ≤ f S := fun S => (Real.exp_pos _).le
  have hg0 : ∀ S, 0 ≤ g S := fun S => (Real.exp_pos _).le
  have hfanti : ∀ s t : Finset α, s ⊆ t → f t ≤ f s := by
    intro s t hst
    simp only [hfdef]
    exact Real.exp_le_exp.2 (by nlinarith [hYmono s t hst])
  have hganti : ∀ s t : Finset α, s ⊆ t → g t ≤ g s := by
    intro s t hst
    simp only [hgdef]
    exact Real.exp_le_exp.2 (by nlinarith [hZmono s t hst])
  have hνmul : ∀ s t : Finset α, ν s * ν t ≤ ν (s ∩ t) * ν (s ∪ t) := by
    intro s t
    simp only [hνdef]
    by_cases hs : A q ⊆ s
    · by_cases ht : A q ⊆ t
      · have h1 : A q ⊆ s ∩ t := Finset.subset_inter hs ht
        have h2 : A q ⊆ s ∪ t := hs.trans Finset.subset_union_left
        rw [if_pos hs, if_pos ht, if_pos h1, if_pos h2]
        simp only [mul_one, hWdef]
        rw [jw_mul Γ p s t]
      · rw [if_neg ht]
        simp only [mul_zero, zero_mul]
        exact mul_nonneg (hν0 _) (hν0 _)
    · rw [if_neg hs]
      simp only [mul_zero, zero_mul]
      exact mul_nonneg (hν0 _) (hν0 _)
  have hFKG := Finset.four_functions_theorem (f₁ := fun S => ν S * f S) (f₂ := fun S => ν S * g S)
    (f₃ := fun S => ν S * (f S * g S)) (f₄ := ν) Γ
    (fun S => mul_nonneg (hν0 S) (hf0 S)) (fun S => mul_nonneg (hν0 S) (hg0 S))
    (fun S => mul_nonneg (hν0 S) (mul_nonneg (hf0 S) (hg0 S))) hν0
    (fun s _ t _ => by
      have h1 := hνmul s t
      have h2 := hfanti (s ∩ t) s Finset.inter_subset_left
      have h3 := hganti (s ∩ t) t Finset.inter_subset_right
      calc ν s * f s * (ν t * g t) = (ν s * ν t) * (f s * g t) := by ring
        _ ≤ (ν (s ∩ t) * ν (s ∪ t)) * (f (s ∩ t) * g (s ∩ t)) := by
          apply mul_le_mul h1 (mul_le_mul h2 h3 (hg0 _) (hf0 _))
            (mul_nonneg (hf0 _) (hg0 _)) (mul_nonneg (hν0 _) (hν0 _))
        _ = ν (s ∩ t) * (f (s ∩ t) * g (s ∩ t)) * ν (s ∪ t) := by ring)
    (Finset.Subset.refl _) (Finset.Subset.refl _)
  rw [Finset.powerset_infs_powerset_self, Finset.powerset_sups_powerset_self] at hFKG
  -- evaluate the four sums
  set πq := ∏ a ∈ A q, p a with hπq
  set Ψ := ∑ S ∈ Γ.powerset, W S * Real.exp (-(lam * X S)) with hΨ
  set Δq := ∑ q' ∈ F, (if P q' then ∏ a ∈ A q ∪ A q', p a else 0) with hΔq
  have hAqΓ := hA q hq
  have hsumν : ∑ S ∈ Γ.powerset, ν S = πq := by
    simp only [hνdef, hWdef]
    exact jw_sub Γ p (A q) hAqΓ
  have hsumνg : ∑ S ∈ Γ.powerset, ν S * g S = πq * ∑ S ∈ Γ.powerset, W S * g S := by
    have := (p246r_pm_basic Γ p).2 (A q) hAqΓ g (fun S => by simp only [hgdef]; rw [hZind S])
    rw [← this]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [hνdef]
    split_ifs <;> ring
  have hWg : Ψ ≤ ∑ S ∈ Γ.powerset, W S * g S := by
    refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hW0 S)
    simp only [hgdef]
    exact Real.exp_le_exp.2 (by rw [hXYZ S]; nlinarith [hY0 S])
  have hΨ0 : 0 ≤ Ψ := Finset.sum_nonneg fun S _ => mul_nonneg (hW0 S) (Real.exp_pos _).le
  have hsumνY : ∑ S ∈ Γ.powerset, ν S * Y S = Δq := by
    have e1 : ∀ S, ν S * Y S = ∑ q' ∈ F, (if P q' then W S * (if A q ∪ A q' ⊆ S then 1 else 0) else 0) := by
      intro S
      simp only [hνdef, hYdef]
      rw [jcard_cast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      by_cases hP : P q'
      · rw [if_pos hP]
        by_cases h1 : A q ⊆ S
        · by_cases h2 : A q' ⊆ S
          · rw [if_pos h1, if_pos ⟨h2, hP⟩, if_pos (Finset.union_subset h1 h2)]
            ring
          · rw [if_neg (fun h : A q' ⊆ S ∧ P q' => h2 h.1),
              if_neg (fun h => h2 (Finset.subset_union_right.trans h))]
            ring
        · rw [if_neg h1, if_neg (fun h => h1 (Finset.subset_union_left.trans h))]
          ring
      · rw [if_neg hP, if_neg (fun h : A q' ⊆ S ∧ P q' => hP h.2)]
        ring
    simp_rw [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' hq' => ?_
    by_cases hP : P q'
    · simp only [if_pos hP]
      exact jw_sub Γ p (A q ∪ A q') (Finset.union_subset hAqΓ (hA q' hq'))
    · simp only [if_neg hP, Finset.sum_const_zero]
  have hsumνf : πq - lam * Δq ≤ ∑ S ∈ Γ.powerset, ν S * f S := by
    have : ∀ S, ν S * (1 - lam * Y S) ≤ ν S * f S := by
      intro S
      refine mul_le_mul_of_nonneg_left ?_ (hν0 S)
      simp only [hfdef]
      linarith [Real.add_one_le_exp (-(lam * Y S))]
    calc πq - lam * Δq = ∑ S ∈ Γ.powerset, ν S * (1 - lam * Y S) := by
          rw [← hsumν, ← hsumνY, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun S _ => ?_
          ring
      _ ≤ ∑ S ∈ Γ.powerset, ν S * f S := Finset.sum_le_sum fun S _ => this S
  have hνf0 : 0 ≤ ∑ S ∈ Γ.powerset, ν S * f S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (hν0 S) (hf0 S)
  have hνfg : ∑ S ∈ Γ.powerset, ν S * (f S * g S) =
      ∑ S ∈ Γ.powerset, W S * (if A q ⊆ S then Real.exp (-(lam * X S)) else 0) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [hνdef, hfdef, hgdef]
    rw [← Real.exp_add, hXYZ S]
    split_ifs <;> ring_nf
  have hνfg0 : 0 ≤ ∑ S ∈ Γ.powerset, ν S * (f S * g S) :=
    Finset.sum_nonneg fun S _ => mul_nonneg (hν0 S) (mul_nonneg (hf0 S) (hg0 S))
  have hπ0 : 0 ≤ πq := Finset.prod_nonneg fun a ha => (hp a (hAqΓ ha)).1
  have hΔq0 : 0 ≤ Δq := Finset.sum_nonneg fun q' hq' => by
    split_ifs
    · exact Finset.prod_nonneg fun a ha =>
        (hp a ((Finset.union_subset hAqΓ (hA q' hq')) ha)).1
    · exact le_refl 0
  show (πq - lam * Δq) * Ψ ≤ _
  rw [← hνfg]
  by_cases hcase : πq - lam * Δq ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hcase hΨ0) hνfg0
  · push_neg at hcase
    have hπpos : 0 < πq := by nlinarith [mul_nonneg hlam hΔq0]
    have key : (πq - lam * Δq) * (πq * Ψ) ≤ (∑ S ∈ Γ.powerset, ν S * (f S * g S)) * πq := by
      calc (πq - lam * Δq) * (πq * Ψ) ≤ (∑ S ∈ Γ.powerset, ν S * f S) *
            (∑ S ∈ Γ.powerset, ν S * g S) := by
            rw [hsumνg]
            exact mul_le_mul hsumνf (mul_le_mul_of_nonneg_left hWg hπ0)
              (mul_nonneg hπ0 hΨ0) hνf0
        _ ≤ (∑ S ∈ Γ.powerset, ν S * (f S * g S)) * ∑ S ∈ Γ.powerset, ν S := hFKG
        _ = (∑ S ∈ Γ.powerset, ν S * (f S * g S)) * πq := by rw [hsumν]
    have : (πq - lam * Δq) * Ψ * πq ≤ (∑ S ∈ Γ.powerset, ν S * (f S * g S)) * πq := by
      nlinarith [key]
    exact le_of_mul_le_mul_right this hπpos

end

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_janson {α ι : Type*} [DecidableEq α] [DecidableEq ι] (Γ : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ Γ, 0 ≤ p a ∧ p a ≤ 1) (F : Finset ι) (A : ι → Finset α) (hA : ∀ q ∈ F, A q ⊆ Γ)
    (μ Δ : ℝ) (hμ : μ = ∑ q ∈ F, ∏ a ∈ A q, p a)
    (hΔ : Δ = ∑ q ∈ F, ∑ q' ∈ F,
      if q = q' ∨ ¬ Disjoint (A q) (A q') then ∏ a ∈ A q ∪ A q', p a else 0) :
    ∑ S ∈ Γ.powerset.filter (fun S => ((F.filter fun q => A q ⊆ S).card : ℝ) ≤ μ / 2),
        (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) ≤ Real.exp (-(μ ^ 2 / (8 * Δ))) := by
  classical
  set W : Finset α → ℝ := fun S => ∏ a ∈ Γ, if a ∈ S then p a else 1 - p a with hWdef
  have hW0 : ∀ S, 0 ≤ W S := fun S => jw_nonneg Γ p hp S
  set X : Finset α → ℝ := fun S => ((F.filter fun q => A q ⊆ S).card : ℝ) with hXdef
  have hX0 : ∀ S, 0 ≤ X S := fun S => Nat.cast_nonneg _
  have hXle : ∀ S, X S ≤ F.card := fun S => by
    simp only [hXdef]; exact_mod_cast Finset.card_filter_le _ _
  have hWtot : ∑ S ∈ Γ.powerset, W S = 1 := (p246r_pm_basic Γ p).1
  set Ψ : ℝ → ℝ := fun t => ∑ S ∈ Γ.powerset, W S * Real.exp (-(t * X S)) with hΨdef
  have hμ0 : 0 ≤ μ := by
    rw [hμ]; exact Finset.sum_nonneg fun q hq => Finset.prod_nonneg fun a ha => (hp a (hA q hq ha)).1
  have hΔ0 : 0 ≤ Δ := by
    rw [hΔ]
    refine Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun q' hq' => ?_
    split_ifs
    · exact Finset.prod_nonneg fun a ha => (hp a ((Finset.union_subset (hA q hq) (hA q' hq')) ha)).1
    · exact le_refl 0
  -- the Harris inequality summed over q
  have hHS : ∀ t : ℝ, 0 ≤ t →
      (μ - t * Δ) * Ψ t ≤ ∑ S ∈ Γ.powerset, W S * (X S * Real.exp (-(t * X S))) := by
    intro t ht
    have hsum : ∑ S ∈ Γ.powerset, W S * (X S * Real.exp (-(t * X S))) =
        ∑ q ∈ F, ∑ S ∈ Γ.powerset, W S * (if A q ⊆ S then Real.exp (-(t * X S)) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      simp only [hXdef]
      rw [jcard_cast, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> ring
    rw [hsum]
    have hμΔ : μ - t * Δ = ∑ q ∈ F, ((∏ a ∈ A q, p a) - t * ∑ q' ∈ F,
        (if q = q' ∨ ¬ Disjoint (A q) (A q') then ∏ a ∈ A q ∪ A q', p a else 0)) := by
      rw [hμ, hΔ, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hμΔ, Finset.sum_mul]
    exact Finset.sum_le_sum fun q hq => jharris Γ p hp F A hA t ht q hq
  -- Ψ is positive and differentiable
  have hΨpos : ∀ t : ℝ, 0 ≤ t → 0 < Ψ t := by
    intro t ht
    have : Real.exp (-(t * F.card)) ≤ Ψ t := by
      calc Real.exp (-(t * F.card)) = ∑ S ∈ Γ.powerset, W S * Real.exp (-(t * F.card)) := by
            rw [← Finset.sum_mul, hWtot, one_mul]
        _ ≤ Ψ t := Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by nlinarith [hXle S])) (hW0 S)
    exact lt_of_lt_of_le (Real.exp_pos _) this
  have hΨ0 : Ψ 0 = 1 := by
    simp only [hΨdef, zero_mul, neg_zero, Real.exp_zero, mul_one]
    exact hWtot
  have hdΨ : ∀ t : ℝ, HasDerivAt Ψ (∑ S ∈ Γ.powerset, W S * (Real.exp (-(t * X S)) * (-(X S)))) t := by
    intro t
    have := HasDerivAt.fun_sum (u := Γ.powerset) (A := fun S y => W S * Real.exp (-(y * X S)))
      (A' := fun S => W S * (Real.exp (-(t * X S)) * (-(X S)))) (x := t) (fun S _ => by
        have h1 := (((hasDerivAt_id' t).mul_const (X S)).neg.exp).const_mul (W S)
        refine h1.congr_deriv ?_
        simp only [Pi.neg_apply]
        ring)
    exact this
  set G : ℝ → ℝ := fun t => Real.log (Ψ t) + t * μ - t ^ 2 * Δ / 2 with hGdef
  have hdG : ∀ t : ℝ, 0 ≤ t → HasDerivAt G
      ((∑ S ∈ Γ.powerset, W S * (Real.exp (-(t * X S)) * (-(X S)))) / Ψ t + μ - t * Δ) t := by
    intro t ht
    have h1 := (hdΨ t).log (hΨpos t ht).ne'
    have h2 := (hasDerivAt_id' t).mul_const μ
    have h3 := ((hasDerivAt_pow 2 t).mul_const Δ).div_const 2
    have := (h1.add h2).sub h3
    refine this.congr_deriv ?_
    push_cast
    ring
  have hGanti : AntitoneOn G (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro t ht
      exact (hdG t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hdG t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [(hdG t ht0).deriv]
      have hH := hHS t ht0
      have hpos := hΨpos t ht0
      have e : ∑ S ∈ Γ.powerset, W S * (Real.exp (-(t * X S)) * (-(X S))) =
          -∑ S ∈ Γ.powerset, W S * (X S * Real.exp (-(t * X S))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        ring
      rw [e, neg_div]
      have : (μ - t * Δ) ≤ (∑ S ∈ Γ.powerset, W S * (X S * Real.exp (-(t * X S)))) / Ψ t := by
        rw [le_div_iff₀ hpos]; exact hH
      linarith
  have hΨbound : ∀ t : ℝ, 0 ≤ t → Ψ t ≤ Real.exp (-(t * μ) + t ^ 2 * Δ / 2) := by
    intro t ht
    have h := hGanti (Set.mem_Ici.2 (le_refl 0)) (Set.mem_Ici.2 ht) ht
    simp only [hGdef, hΨ0, Real.log_one, zero_mul, zero_add] at h
    have h' : Real.log (Ψ t) ≤ -(t * μ) + t ^ 2 * Δ / 2 := by
      norm_num at h; linarith
    exact (Real.log_le_iff_le_exp (hΨpos t ht)).1 h'
  -- Markov
  have hMarkov : ∀ t : ℝ, 0 ≤ t →
      ∑ S ∈ Γ.powerset.filter (fun S => X S ≤ μ / 2), W S ≤ Real.exp (t * μ / 2) * Ψ t := by
    intro t ht
    calc ∑ S ∈ Γ.powerset.filter (fun S => X S ≤ μ / 2), W S
        ≤ ∑ S ∈ Γ.powerset.filter (fun S => X S ≤ μ / 2),
            W S * (Real.exp (t * μ / 2) * Real.exp (-(t * X S))) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hS' := (Finset.mem_filter.1 hS).2
          have : 1 ≤ Real.exp (t * μ / 2) * Real.exp (-(t * X S)) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by nlinarith)
          nlinarith [hW0 S]
      _ ≤ ∑ S ∈ Γ.powerset, W S * (Real.exp (t * μ / 2) * Real.exp (-(t * X S))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun S _ _ => mul_nonneg (hW0 S) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      _ = Real.exp (t * μ / 2) * Ψ t := by
          rw [hΨdef, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          ring
  show ∑ S ∈ Γ.powerset.filter (fun S => X S ≤ μ / 2), W S ≤ _
  rcases eq_or_lt_of_le hΔ0 with hΔz | hΔpos
  · rw [← hΔz]
    simp only [mul_zero, div_zero, neg_zero, Real.exp_zero]
    calc ∑ S ∈ Γ.powerset.filter (fun S => X S ≤ μ / 2), W S ≤ ∑ S ∈ Γ.powerset, W S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun S _ _ => hW0 S)
      _ = 1 := hWtot
  · set t := μ / (2 * Δ) with htdef
    have ht0 : 0 ≤ t := div_nonneg hμ0 (by linarith)
    calc ∑ S ∈ Γ.powerset.filter (fun S => X S ≤ μ / 2), W S ≤ Real.exp (t * μ / 2) * Ψ t :=
          hMarkov t ht0
      _ ≤ Real.exp (t * μ / 2) * Real.exp (-(t * μ) + t ^ 2 * Δ / 2) :=
          mul_le_mul_of_nonneg_left (hΨbound t ht0) (Real.exp_pos _).le
      _ = Real.exp (-(μ ^ 2 / (8 * Δ))) := by
          rw [← Real.exp_add]
          congr 1
          rw [htdef]
          field_simp
          ring
