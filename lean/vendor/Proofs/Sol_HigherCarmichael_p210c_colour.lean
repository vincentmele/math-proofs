/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210c_colour`, Prove2Me theorem fe357aa9-eb95-554e-9ace-ff0f98a7a9b8
  https://prove2.me/theorems/fe357aa9-eb95-554e-9ace-ff0f98a7a9b8
Submission f0329b17-a591-4754-bcde-d64d82a04bf7 by vincentmele,
  submitted 2026-12-24 17:04 UTC, accepted 2026-12-24 17:05 UTC.
Statement by vincentmele, published 2026-12-24 17:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210c_colour`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology

private theorem colour_aux (K : ℕ) (hK : 0 < K) (S : Finset ℕ) :
    ∀ (W : ℕ → Finset ℕ) (res : ℕ → ℕ → ℕ) (P : Finset ℕ),
      (∀ p ∈ P, W p ⊆ S) →
      (∀ ℓ, ((P.filter (fun p => ℓ ∈ W p)).image (res ℓ)).card ≤ K) →
      ∃ P₁ ⊆ P, (∀ ℓ, ∀ p ∈ P₁, ∀ q ∈ P₁, ℓ ∈ W p → ℓ ∈ W q → res ℓ p = res ℓ q) ∧
        ∑ p ∈ P, ((K : ℝ)⁻¹) ^ (W p).card ≤ (P₁.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    intro W res P hW _
    refine ⟨P, subset_rfl, ?_, ?_⟩
    · intro ℓ p hp q hq hℓ _
      have := hW p hp
      simp only [Finset.subset_empty] at this
      simp [this] at hℓ
    · have : ∀ p ∈ P, ((K : ℝ)⁻¹) ^ (W p).card = 1 := by
        intro p hp
        have := hW p hp
        simp only [Finset.subset_empty] at this
        simp [this]
      rw [Finset.sum_congr rfl this]
      simp
  | insert ℓ S hℓS ih =>
    intro W res P hW hcol
    set w : ℕ → ℝ := fun p => ((K : ℝ)⁻¹) ^ (W p).card with hw
    set A := P.filter (fun p => ℓ ∈ W p) with hA
    set B := P.filter (fun p => ℓ ∉ W p) with hB
    set T := A.image (res ℓ) with hT
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hw0 : ∀ p, 0 ≤ w p := fun p => by positivity
    -- the heaviest fibre
    have key : ∃ t, ∑ p ∈ A, w p ≤ K * ∑ p ∈ A.filter (fun p => res ℓ p = t), w p := by
      by_cases hAe : A = ∅
      · exact ⟨0, by simp [hAe]⟩
      · have hTne : T.Nonempty := by
          rw [hT]; exact (Finset.nonempty_iff_ne_empty.mpr hAe).image _
        obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image T
          (fun t => ∑ p ∈ A.filter (fun p => res ℓ p = t), w p) hTne
        refine ⟨t0, ?_⟩
        rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := T) (g := res ℓ)
          (fun x hx => Finset.mem_image_of_mem _ hx)]
        calc ∑ t ∈ T, ∑ p ∈ A.filter (fun p => res ℓ p = t), w p
            ≤ ∑ t ∈ T, ∑ p ∈ A.filter (fun p => res ℓ p = t0), w p := Finset.sum_le_sum hmax
          _ = T.card * ∑ p ∈ A.filter (fun p => res ℓ p = t0), w p := by simp
          _ ≤ K * ∑ p ∈ A.filter (fun p => res ℓ p = t0), w p := by
              apply mul_le_mul_of_nonneg_right
              · exact_mod_cast hcol ℓ
              · exact Finset.sum_nonneg (fun p _ => hw0 p)
    obtain ⟨t0, ht0⟩ := key
    set F := A.filter (fun p => res ℓ p = t0) with hF
    set P' := B ∪ F with hP'
    have hBF : Disjoint B F := by
      rw [Finset.disjoint_left]
      intro p hpB hpF
      simp [hB, hF, hA] at hpB hpF
      exact hpB.2 hpF.1.2
    have hP'P : P' ⊆ P := by
      intro p hp
      rw [hP', Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact (Finset.mem_filter.mp hp).1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    let W' : ℕ → Finset ℕ := fun p => (W p).erase ℓ
    have hW' : ∀ p ∈ P', W' p ⊆ S := by
      intro p hp x hx
      have hx' := Finset.mem_erase.mp hx
      have := hW p (hP'P hp) hx'.2
      rcases Finset.mem_insert.mp this with h | h
      · exact absurd h hx'.1
      · exact h
    have hcol' : ∀ ℓ', ((P'.filter (fun p => ℓ' ∈ W' p)).image (res ℓ')).card ≤ K := by
      intro ℓ'
      by_cases h : ℓ' = ℓ
      · subst h
        have : P'.filter (fun p => ℓ' ∈ W' p) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro p _; simp [W']
        rw [this]; simp
      · refine le_trans (Finset.card_le_card ?_) (hcol ℓ')
        apply Finset.image_subset_image
        intro p hp
        rw [Finset.mem_filter] at hp ⊢
        refine ⟨hP'P hp.1, ?_⟩
        have := hp.2
        simp only [W', Finset.mem_erase] at this
        exact this.2
    obtain ⟨P₁, hP₁, hcomp, hsum⟩ := ih W' res P' hW' hcol'
    refine ⟨P₁, hP₁.trans hP'P, ?_, ?_⟩
    · intro ℓ' p hp q hq hpℓ hqℓ
      by_cases h : ℓ' = ℓ
      · subst h
        have hF' : ∀ r ∈ P₁, ℓ' ∈ W r → res ℓ' r = t0 := by
          intro r hr hrℓ
          have hr' := hP₁ hr
          rw [hP', Finset.mem_union] at hr'
          rcases hr' with h1 | h1
          · simp [hB] at h1; exact absurd hrℓ h1.2
          · simp [hF] at h1; exact h1.2
        rw [hF' p hp hpℓ, hF' q hq hqℓ]
      · apply hcomp ℓ' p hp q hq
        · simp [W', h, hpℓ]
        · simp [W', h, hqℓ]
    · refine le_trans ?_ hsum
      have h1 : ∑ p ∈ P, w p = ∑ p ∈ B, w p + ∑ p ∈ A, w p := by
        rw [hA, hB]; rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not P (fun p => ℓ ∈ W p) w).symm
      have hwB : ∀ p ∈ B, ((K : ℝ)⁻¹) ^ (W' p).card = w p := by
        intro p hp
        have : ℓ ∉ W p := (Finset.mem_filter.mp hp).2
        simp [W', Finset.erase_eq_of_notMem this, w]
      have hwF : ∀ p ∈ F, ((K : ℝ)⁻¹) ^ (W' p).card = K * w p := by
        intro p hp
        have hpA := (Finset.mem_filter.mp hp).1
        have hmem : ℓ ∈ W p := (Finset.mem_filter.mp hpA).2
        have hc := Finset.card_erase_add_one hmem
        simp only [W', w]
        rw [← hc, pow_succ]
        field_simp
      rw [hP', Finset.sum_union hBF, Finset.sum_congr rfl hwB, Finset.sum_congr rfl hwF,
        ← Finset.mul_sum, h1]
      have : ∑ p ∈ B, w p + ∑ p ∈ A, w p ≤ ∑ p ∈ B, w p + K * ∑ p ∈ F, w p := by
        linarith
      simpa [w] using this

theorem _root_.P2MRelease.sol_HigherCarmichael_p210c_colour (K : ℕ) (hK : 0 < K) (W : ℕ → Finset ℕ) (res : ℕ → ℕ → ℕ) (P : Finset ℕ)
    (hcol : ∀ ℓ, ((P.filter (fun p => ℓ ∈ W p)).image (res ℓ)).card ≤ K) :
    ∃ P₁ ⊆ P, (∀ ℓ, ∀ p ∈ P₁, ∀ q ∈ P₁, ℓ ∈ W p → ℓ ∈ W q → res ℓ p = res ℓ q) ∧
      ∑ p ∈ P, ((K : ℝ)⁻¹) ^ (W p).card ≤ (P₁.card : ℝ) :=
  colour_aux K hK (P.biUnion W) W res P (fun p hp => Finset.subset_biUnion_of_mem W hp) hcol
