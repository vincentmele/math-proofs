/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_jstruct`, Prove2Me theorem 09500d56-b908-575b-8a4c-14780b9cb08f
  https://prove2.me/theorems/09500d56-b908-575b-8a4c-14780b9cb08f
Submission 165608bb-478e-4a90-99f9-fee7d56f4f48 by vincentmele,
  submitted 2026-12-30 01:14 UTC, accepted 2026-12-30 01:17 UTC.
Statement by vincentmele, published 2026-12-30 00:46 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_jstruct`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246r_janson

/-!
# Janson's inequality for the two-stage random choice of the moduli

Ground set `U ⊔ Q₀` (`U = ⋃ A_q`, the primes, each kept with probability `π p`; the moduli, each kept with
probability `π₃`); `q` survives if `A_q ⊔ {q}` is kept. For `q ≠ q'` the sets `A_q ⊔ {q}`, `A_{q'} ⊔ {q'}` meet only
if `A_q ∩ A_{q'} ≠ ∅`, and then `∏_{A'_q ∪ A'_{q'}} = ∏_{A'_q} · π₃ ∏_{A_{q'} \ A_q} π`; so `Δ ≤ (1 + D) μ` and
Janson's inequality gives `exp(-μ²/(8Δ)) ≤ exp(-μ/(8(1+D)))`.
-/

namespace LarsenShiftedCarmichael

open Finset

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_jstruct (Q₀ : Finset ℕ) (A : ℕ → Finset ℕ) (π : ℕ → ℝ) (π₃ : ℝ)
    (hπ : ∀ p ∈ Q₀.biUnion A, 0 ≤ π p ∧ π p ≤ 1) (hπ₃ : 0 ≤ π₃ ∧ π₃ ≤ 1) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ q ∈ Q₀, ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧ ¬ Disjoint (A q) (A q')),
      π₃ * ∏ a ∈ A q' \ A q, π a ≤ D)
    (F : Finset ℕ) (hF : F ⊆ Q₀) :
    ∑ S ∈ ((Q₀.biUnion A).disjSum Q₀).powerset.filter (fun S =>
        ((F.filter fun q => (A q).disjSum {q} ⊆ S).card : ℝ) ≤ π₃ * (∑ q ∈ F, ∏ a ∈ A q, π a) / 2),
      (∏ a ∈ (Q₀.biUnion A).disjSum Q₀,
        if a ∈ S then Sum.elim π (fun _ => π₃) a else 1 - Sum.elim π (fun _ => π₃) a) ≤
      Real.exp (-(π₃ * ∑ q ∈ F, ∏ a ∈ A q, π a) / (8 * (1 + D))) := by
  classical
  set U := Q₀.biUnion A with hU
  set Γ := U.disjSum Q₀ with hΓ
  set π' : ℕ ⊕ ℕ → ℝ := Sum.elim π (fun _ => π₃) with hπ'
  set A' : ℕ → Finset (ℕ ⊕ ℕ) := fun q => (A q).disjSum {q} with hA'
  have hAU : ∀ q ∈ Q₀, A q ⊆ U := fun q hq => Finset.subset_biUnion_of_mem A hq
  have hπ'Γ : ∀ a ∈ Γ, 0 ≤ π' a ∧ π' a ≤ 1 := by
    intro a ha
    rcases a with p | q
    · exact hπ p (Finset.inl_mem_disjSum.1 ha)
    · exact hπ₃
  have hA'Γ : ∀ q ∈ F, A' q ⊆ Γ := by
    intro q hq
    simp only [hA', hΓ]
    exact Finset.disjSum_mono (hAU q (hF hq)) (Finset.singleton_subset_iff.2 (hF hq))
  have hprodA' : ∀ q, ∏ a ∈ A' q, π' a = π₃ * ∏ a ∈ A q, π a := by
    intro q
    simp only [hA', hπ', Finset.prod_disjSum, Finset.prod_singleton, Sum.elim_inl, Sum.elim_inr]
    ring
  set μ := ∑ q ∈ F, ∏ a ∈ A' q, π' a with hμ
  have hμ' : μ = π₃ * ∑ q ∈ F, ∏ a ∈ A q, π a := by
    rw [hμ, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => hprodA' q
  set Δ := ∑ q ∈ F, ∑ q' ∈ F,
      (if q = q' ∨ ¬ Disjoint (A' q) (A' q') then ∏ a ∈ A' q ∪ A' q', π' a else 0) with hΔ
  have hJ := p246r_janson Γ π' hπ'Γ F A' hA'Γ μ Δ rfl rfl
  -- the bound Δ ≤ (1 + D) μ
  have hdisj : ∀ q q', q ≠ q' → (¬ Disjoint (A' q) (A' q') ↔ ¬ Disjoint (A q) (A q')) := by
    intro q q' hqq'
    simp only [hA', Finset.disjoint_left, Finset.mem_disjSum, not_forall, not_not]
    constructor
    · rintro ⟨x, hx1, hx2⟩
      rcases hx1 with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · rcases hx2 with ⟨a', ha', h⟩ | ⟨b', _, h⟩
        · exact ⟨a, ha, by rw [Sum.inl_injective h] at ha'; exact ha'⟩
        · exact absurd h (by simp)
      · rcases hx2 with ⟨a', _, h⟩ | ⟨b', hb', h⟩
        · exact absurd h (by simp)
        · have : b = b' := (Sum.inr_injective h).symm
          rw [Finset.mem_singleton] at hb hb'
          exact absurd (hb.symm.trans (this.trans hb')) hqq'
    · rintro ⟨a, ha, ha'⟩
      exact ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, Or.inl ⟨a, ha', rfl⟩⟩
  have hunion : ∀ q q', q ≠ q' →
      ∏ a ∈ A' q ∪ A' q', π' a = (∏ a ∈ A' q, π' a) * (π₃ * ∏ a ∈ A q' \ A q, π a) := by
    intro q q' hqq'
    rw [← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff]
    congr 1
    have : A' q' \ A' q = (A q' \ A q).disjSum {q'} := by
      ext x
      rcases x with a | b
      · simp [hA']
      · simp only [hA', Finset.mem_sdiff, Finset.inr_mem_disjSum, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, _⟩; exact h1
        · rintro rfl; exact ⟨rfl, fun h => hqq' h.symm⟩
    rw [this, Finset.prod_disjSum, Finset.prod_singleton]
    simp only [hπ', Sum.elim_inl, Sum.elim_inr]
    ring
  have hπ0 : ∀ q ∈ Q₀, 0 ≤ ∏ a ∈ A q, π a := fun q hq =>
    Finset.prod_nonneg fun a ha => (hπ a (hAU q hq ha)).1
  have hrow : ∀ q ∈ F, ∑ q' ∈ F,
      (if q = q' ∨ ¬ Disjoint (A' q) (A' q') then ∏ a ∈ A' q ∪ A' q', π' a else 0) ≤
      (1 + D) * ∏ a ∈ A' q, π' a := by
    intro q hq
    have hp0 : 0 ≤ ∏ a ∈ A' q, π' a := by
      rw [hprodA']; exact mul_nonneg hπ₃.1 (hπ0 q (hF hq))
    rw [← Finset.add_sum_erase F _ hq]
    simp only [true_or, if_true, Finset.union_self]
    have hrest : ∑ q' ∈ F.erase q,
        (if q = q' ∨ ¬ Disjoint (A' q) (A' q') then ∏ a ∈ A' q ∪ A' q', π' a else 0) ≤
        (∏ a ∈ A' q, π' a) * D := by
      calc ∑ q' ∈ F.erase q,
            (if q = q' ∨ ¬ Disjoint (A' q) (A' q') then ∏ a ∈ A' q ∪ A' q', π' a else 0)
          = ∑ q' ∈ F.erase q, (∏ a ∈ A' q, π' a) *
              (if q' ≠ q ∧ ¬ Disjoint (A q) (A q') then π₃ * ∏ a ∈ A q' \ A q, π a else 0) := by
            refine Finset.sum_congr rfl fun q' hq' => ?_
            have hne : q' ≠ q := Finset.ne_of_mem_erase hq'
            by_cases hd : ¬ Disjoint (A q) (A q')
            · rw [if_pos (Or.inr ((hdisj q q' hne.symm).2 hd)), if_pos ⟨hne, hd⟩, hunion q q' hne.symm]
            · rw [if_neg (by rintro (h | h); exact hne h.symm; exact hd ((hdisj q q' hne.symm).1 h)),
                if_neg (fun h => hd h.2), mul_zero]
        _ = (∏ a ∈ A' q, π' a) * ∑ q' ∈ F.erase q,
              (if q' ≠ q ∧ ¬ Disjoint (A q) (A q') then π₃ * ∏ a ∈ A q' \ A q, π a else 0) := by
            rw [Finset.mul_sum]
        _ ≤ (∏ a ∈ A' q, π' a) * D := by
            refine mul_le_mul_of_nonneg_left ?_ hp0
            refine le_trans ?_ (hD q (hF hq))
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro q' hq'
              obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq'
              exact Finset.mem_filter.2 ⟨hF (Finset.mem_of_mem_erase h1), h2⟩
            · intro q' hq' _
              obtain ⟨hq'Q, _⟩ := Finset.mem_filter.1 hq'
              have : A q' \ A q ⊆ U := Finset.sdiff_subset.trans (hAU q' hq'Q)
              exact mul_nonneg hπ₃.1 (Finset.prod_nonneg fun a ha => (hπ a (this ha)).1)
    linarith
  have hΔle : Δ ≤ (1 + D) * μ := by
    rw [hΔ, hμ, Finset.mul_sum]
    exact Finset.sum_le_sum hrow
  have hμ0 : 0 ≤ μ := by
    rw [hμ']; exact mul_nonneg hπ₃.1 (Finset.sum_nonneg fun q hq => hπ0 q (hF hq))
  have hΔge : μ ≤ Δ := by
    rw [hΔ, hμ]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [← Finset.add_sum_erase F _ hq]
    simp only [true_or, if_true, Finset.union_self]
    have : 0 ≤ ∑ q' ∈ F.erase q,
        (if q = q' ∨ ¬ Disjoint (A' q) (A' q') then ∏ a ∈ A' q ∪ A' q', π' a else 0) := by
      refine Finset.sum_nonneg fun q' hq' => ?_
      split_ifs
      · exact Finset.prod_nonneg fun a ha => (hπ'Γ a ((Finset.union_subset (hA'Γ q hq)
          (hA'Γ q' (Finset.mem_of_mem_erase hq'))) ha)).1
      · exact le_refl 0
    linarith
  -- conclude
  have hfilter : ∀ S, (F.filter fun q => (A q).disjSum {q} ⊆ S) = F.filter fun q => A' q ⊆ S := by
    intro S; rfl
  simp only [hfilter]
  rw [← hμ']
  refine le_trans hJ ?_
  apply Real.exp_le_exp.2
  rcases eq_or_lt_of_le hμ0 with hz | hpos
  · rw [← hz]; simp
  · have hΔpos : 0 < Δ := lt_of_lt_of_le hpos hΔge
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    have : μ * (8 * Δ) ≤ μ * (8 * ((1 + D) * μ)) := by nlinarith
    nlinarith
