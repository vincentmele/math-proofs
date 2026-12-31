/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_split`, Prove2Me theorem 349e0d35-c7ed-5902-9719-bcee213fa77b
  https://prove2.me/theorems/349e0d35-c7ed-5902-9719-bcee213fa77b
Submission a890cad8-0d95-4816-8cdb-81066db4f863 by vincentmele,
  submitted 2026-12-30 01:03 UTC, accepted 2026-12-30 01:05 UTC.
Statement by vincentmele, published 2026-12-30 00:46 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_split`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_lemma_7_5_janson

/-!
# The split `𝒬 = 𝒬₁ ⊔ 𝒬₂ ⊔ (rest)` by a random partition of the primes (Step 3 of Prop. 7.6)

`Γ = ⋃_{q ∈ Q} A_q`; for a uniformly random `Γ' ⊆ Γ`, `Q₁ = {q : A_q ⊆ Γ'}`, `Q₂ = {q : A_q ⊆ Γ \ Γ'}`. Lemma 7.5
bounds the proportion of `Γ'` for which a given family loses more than half of its expected `2^{-ℓ}` share, the
complement map `Γ' ↦ Γ \ Γ'` gives the same bound for `Q₂`, and a union bound leaves a good `Γ'`.
-/

namespace LarsenShiftedCarmichael

open Finset

private theorem card_compl_filter {α : Type*} [DecidableEq α] (Γ : Finset α) (P : Finset α → Prop)
    [DecidablePred P] :
    (Γ.powerset.filter fun Γ' => P (Γ \ Γ')).card = (Γ.powerset.filter P).card := by
  refine Finset.card_nbij' (fun Γ' => Γ \ Γ') (fun Γ' => Γ \ Γ') ?_ ?_ ?_ ?_
  · intro Γ' h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset] at h ⊢
    exact ⟨Finset.sdiff_subset, h.2⟩
  · intro Γ' h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset] at h ⊢
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.sdiff_sdiff_eq_self h.1]; exact h.2
  · intro Γ' h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset] at h
    exact Finset.sdiff_sdiff_eq_self h.1
  · intro Γ' h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset] at h
    exact Finset.sdiff_sdiff_eq_self h.1

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_split (Q : Finset ℕ) (A : ℕ → Finset ℕ) (ℓ D : ℕ) (hℓ : 1 ≤ ℓ)
    (hA : ∀ q ∈ Q, (A q).card = ℓ) (hD : ∀ g, (Q.filter fun q => g ∈ A q).card ≤ D)
    (τ : Type) [Fintype τ] (G : τ → Finset ℕ) (hG : ∀ i, G i ⊆ Q)
    (hsum : 2 * Real.exp (-((Q.card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) +
      ∑ i, 2 * Real.exp (-(((G i).card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) < 1) :
    ∃ Q₁ Q₂ : Finset ℕ, Q₁ ⊆ Q ∧ Q₂ ⊆ Q ∧ Disjoint Q₁ Q₂ ∧
      (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Disjoint (A q₁) (A q₂)) ∧
      (Q.card : ℝ) / 2 ^ ℓ / 2 < Q₁.card ∧ (Q.card : ℝ) / 2 ^ ℓ / 2 < Q₂.card ∧
      ∀ i, ((G i).card : ℝ) / 2 ^ ℓ / 2 < ((G i ∩ Q₁).card : ℝ) ∧
        ((G i).card : ℝ) / 2 ^ ℓ / 2 < ((G i ∩ Q₂).card : ℝ) := by
  classical
  set Γ := Q.biUnion A with hΓ
  have hAΓ : ∀ q ∈ Q, A q ⊆ Γ := fun q hq => Finset.subset_biUnion_of_mem A hq
  have hpow : (0 : ℝ) < 2 ^ Γ.card := by positivity
  -- bad sets for a family F ⊆ Q
  set bad : Finset ℕ → Finset (Finset ℕ) := fun F =>
    Γ.powerset.filter fun Γ' => ((F.filter fun q => A q ⊆ Γ').card : ℝ) ≤ (F.card : ℝ) / 2 ^ ℓ / 2 with hbad
  set bad' : Finset ℕ → Finset (Finset ℕ) := fun F =>
    Γ.powerset.filter fun Γ' => ((F.filter fun q => A q ⊆ Γ \ Γ').card : ℝ) ≤ (F.card : ℝ) / 2 ^ ℓ / 2
    with hbad'
  have hbound : ∀ F ⊆ Q, ((bad F).card : ℝ) ≤ 2 ^ Γ.card * Real.exp (-((F.card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) := by
    intro F hF
    have h := lemma_7_5_janson Γ F A ℓ D (fun q hq => ⟨hAΓ q (hF hq), hA q (hF hq)⟩)
      (fun g _ => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hF)) (hD g))
    rw [div_le_iff₀ hpow] at h
    simp only [hbad]
    linarith
  have hbound' : ∀ F ⊆ Q, ((bad' F).card : ℝ) ≤ 2 ^ Γ.card * Real.exp (-((F.card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) := by
    intro F hF
    have : (bad' F).card = (bad F).card := by
      simp only [hbad, hbad']
      exact card_compl_filter Γ (fun Γ' => ((F.filter fun q => A q ⊆ Γ').card : ℝ) ≤ (F.card : ℝ) / 2 ^ ℓ / 2)
    rw [this]; exact hbound F hF
  -- the union of the bad sets is not everything
  set Bad := (bad Q ∪ bad' Q) ∪ (Finset.univ : Finset τ).biUnion (fun i => bad (G i) ∪ bad' (G i)) with hBad
  have hBadcard : (Bad.card : ℝ) < 2 ^ Γ.card := by
    have h1 : (Bad.card : ℝ) ≤ ((bad Q).card + (bad' Q).card : ℝ) +
        ∑ i, (((bad (G i)).card : ℝ) + (bad' (G i)).card) := by
      have := Finset.card_union_le (bad Q ∪ bad' Q) ((Finset.univ : Finset τ).biUnion (fun i => bad (G i) ∪ bad' (G i)))
      have h2 := Finset.card_union_le (bad Q) (bad' Q)
      have h3 := Finset.card_biUnion_le (s := (Finset.univ : Finset τ)) (t := fun i => bad (G i) ∪ bad' (G i))
      have h4 : ∀ i, (bad (G i) ∪ bad' (G i)).card ≤ (bad (G i)).card + (bad' (G i)).card :=
        fun i => Finset.card_union_le _ _
      have h5 : ∑ i, (bad (G i) ∪ bad' (G i)).card ≤ ∑ i, ((bad (G i)).card + (bad' (G i)).card) :=
        Finset.sum_le_sum fun i _ => h4 i
      have : Bad.card ≤ (bad Q).card + (bad' Q).card + ∑ i, ((bad (G i)).card + (bad' (G i)).card) := by
        simp only [hBad]; omega
      exact_mod_cast this
    have h2 : ((bad Q).card + (bad' Q).card : ℝ) + ∑ i, (((bad (G i)).card : ℝ) + (bad' (G i)).card) ≤
        2 ^ Γ.card * (2 * Real.exp (-((Q.card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) +
          ∑ i, 2 * Real.exp (-(((G i).card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D))) := by
      rw [mul_add, Finset.mul_sum]
      have hQ1 := hbound Q (Finset.Subset.refl _)
      have hQ2 := hbound' Q (Finset.Subset.refl _)
      have hGi : ∑ i, (((bad (G i)).card : ℝ) + (bad' (G i)).card) ≤
          ∑ i, 2 ^ Γ.card * (2 * Real.exp (-(((G i).card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D))) :=
        Finset.sum_le_sum fun i _ => by
          have := hbound (G i) (hG i); have := hbound' (G i) (hG i); linarith
      linarith
    have h3 : 2 ^ Γ.card * (2 * Real.exp (-((Q.card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) +
          ∑ i, 2 * Real.exp (-(((G i).card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D))) < 2 ^ Γ.card :=
      by nlinarith
    linarith
  have hBadsub : Bad ⊆ Γ.powerset := by
    intro x hx
    simp only [hBad, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, hbad, hbad',
      Finset.mem_filter] at hx
    rcases hx with (h | h) | ⟨i, h | h⟩ <;> exact h.1
  obtain ⟨Γ', hΓ'pow, hΓ'bad⟩ : ∃ Γ' ∈ Γ.powerset, Γ' ∉ Bad := by
    by_contra hcon
    push Not at hcon
    have : Γ.powerset ⊆ Bad := fun x hx => hcon x hx
    have h1 := Finset.card_le_card this
    rw [Finset.card_powerset] at h1
    have : (2 : ℝ) ^ Γ.card ≤ Bad.card := by exact_mod_cast h1
    linarith
  have hΓ'sub : Γ' ⊆ Γ := Finset.mem_powerset.1 hΓ'pow
  have hnot : ∀ F : Finset ℕ, (Γ' ∉ bad F → (F.card : ℝ) / 2 ^ ℓ / 2 < ((F.filter fun q => A q ⊆ Γ').card : ℝ)) ∧
      (Γ' ∉ bad' F → (F.card : ℝ) / 2 ^ ℓ / 2 < ((F.filter fun q => A q ⊆ Γ \ Γ').card : ℝ)) := by
    intro F
    constructor
    · intro h; by_contra h'; push Not at h'
      exact h (Finset.mem_filter.2 ⟨hΓ'pow, h'⟩)
    · intro h; by_contra h'; push Not at h'
      exact h (Finset.mem_filter.2 ⟨hΓ'pow, h'⟩)
  simp only [hBad, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
    not_exists] at hΓ'bad
  obtain ⟨⟨hb1, hb2⟩, hbi⟩ := hΓ'bad
  refine ⟨Q.filter fun q => A q ⊆ Γ', Q.filter fun q => A q ⊆ Γ \ Γ', Finset.filter_subset _ _,
    Finset.filter_subset _ _, ?_, ?_, (hnot Q).1 hb1, (hnot Q).2 hb2, fun i => ?_⟩
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨hqQ, h1⟩ := Finset.mem_filter.1 hq1
    obtain ⟨_, h2⟩ := Finset.mem_filter.1 hq2
    have hne : (A q).Nonempty := Finset.card_pos.1 (by rw [hA q hqQ]; omega)
    obtain ⟨g, hg⟩ := hne
    exact (Finset.mem_sdiff.1 (h2 hg)).2 (h1 hg)
  · intro q₁ hq₁ q₂ hq₂
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    exact (Finset.mem_sdiff.1 ((Finset.mem_filter.1 hq₂).2 hg2)).2 ((Finset.mem_filter.1 hq₁).2 hg1)
  · have e1 : G i ∩ Q.filter (fun q => A q ⊆ Γ') = (G i).filter fun q => A q ⊆ Γ' := by
      ext q; simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hG i h1, h2⟩
    have e2 : G i ∩ Q.filter (fun q => A q ⊆ Γ \ Γ') = (G i).filter fun q => A q ⊆ Γ \ Γ' := by
      ext q; simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hG i h1, h2⟩
    rw [e1, e2]
    exact ⟨(hnot (G i)).1 (hbi i).1, (hnot (G i)).2 (hbi i).2⟩
