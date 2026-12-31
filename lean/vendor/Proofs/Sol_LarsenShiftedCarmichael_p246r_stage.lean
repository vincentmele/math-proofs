/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_stage`, Prove2Me theorem 1afae4ba-a5d6-5c42-8578-fe76efaa8a21
  https://prove2.me/theorems/1afae4ba-a5d6-5c42-8578-fe76efaa8a21
Submission e7d90139-85c3-4b35-9acc-e21ed5f4f727 by vincentmele,
  submitted 2026-12-30 01:18 UTC, accepted 2026-12-30 01:19 UTC.
Statement by vincentmele, published 2026-12-30 00:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:19 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_stage`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246r_pm_basic
import Theorems.Thm_LarsenShiftedCarmichael_p246r_moment
import Theorems.Thm_LarsenShiftedCarmichael_p246r_jstruct

/-!
# The random choice of the moduli (the stages `𝒬⁽¹⁾ → 𝒬⁽²⁾ → 𝒬⁽³⁾` of Larsen's construction)

Ground set `U ⊔ Q₀`; a random `S` keeps each prime `p` with probability `π p` and each modulus with probability `π₃`;
`Q = {q ∈ Q₀ : A_q ⊔ {q} ⊆ S}`. Failure probabilities: Markov for the number of kept primes and for `|Q|`
(`p246r_moment` with `k = 1`), Janson (`p246r_jstruct`) for `|Q| ≤ μ/2` and for each family `Fam i`, the moment bound
for the number of `q ∈ Q` through a prime, and the first moment for the bad sets `T ∈ 𝔅`. Their sum is below `1`.
-/

namespace LarsenShiftedCarmichael

open Finset

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_stage (Q₀ : Finset ℕ) (A : ℕ → Finset ℕ) (π : ℕ → ℝ) (π₃ : ℝ) (ℓ k : ℕ)
    (hπ : ∀ p ∈ Q₀.biUnion A, 0 ≤ π p ∧ π p ≤ 1) (hπ₃ : 0 ≤ π₃ ∧ π₃ ≤ 1)
    (hA : ∀ q ∈ Q₀, (A q).card ≤ ℓ)
    (D M K₆ : ℝ) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M) (hK₆ : 0 < K₆)
    (hD : ∀ q ∈ Q₀, ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧ ¬ Disjoint (A q) (A q')),
      π₃ * ∏ a ∈ A q' \ A q, π a ≤ D)
    (hM : ∀ p ∈ Q₀.biUnion A, ∀ C ⊆ Q₀.biUnion A, C.card ≤ (k - 1) * (ℓ + 1) →
      ∑ q ∈ Q₀.filter (fun q => p ∈ A q), ∏ a ∈ A q \ C, π a ≤ M)
    (τ : Type) [Fintype τ] (Fam : τ → Finset ℕ) (hFam : ∀ i, Fam i ⊆ Q₀)
    (𝔅 : Finset (Finset ℕ)) (h𝔅 : ∀ T ∈ 𝔅, T ⊆ Q₀)
    (hsum : ((Q₀.biUnion A).card : ℝ) * ((((k - 1) * (ℓ + 1) : ℕ) + π₃ * M) / K₆) ^ k +
        ∑ T ∈ 𝔅, π₃ ^ T.card +
        ∑ i, Real.exp (-(π₃ * ∑ q ∈ Fam i, ∏ a ∈ A q, π a) / (8 * (1 + D))) +
        Real.exp (-(π₃ * ∑ q ∈ Q₀, ∏ a ∈ A q, π a) / (8 * (1 + D))) < 4 / 5) :
    ∃ Q ⊆ Q₀,
      ((Q.biUnion A).card : ℝ) < 10 * ∑ p ∈ Q₀.biUnion A, π p + 1 ∧
      (Q.card : ℝ) < 10 * (π₃ * ∑ q ∈ Q₀, ∏ a ∈ A q, π a) + 1 ∧
      π₃ * (∑ q ∈ Q₀, ∏ a ∈ A q, π a) / 2 < Q.card ∧
      (∀ p, ((Q.filter fun q => p ∈ A q).card : ℝ) < K₆) ∧
      (∀ T ∈ 𝔅, ¬ T ⊆ Q) ∧
      ∀ i, π₃ * (∑ q ∈ Fam i, ∏ a ∈ A q, π a) / 2 < ((Q ∩ Fam i).card : ℝ) := by
  classical
  set U := Q₀.biUnion A with hU
  set Γ := U.disjSum Q₀ with hΓ
  set π' : ℕ ⊕ ℕ → ℝ := Sum.elim π (fun _ => π₃) with hπ'
  set A' : ℕ → Finset (ℕ ⊕ ℕ) := fun q => (A q).disjSum {q} with hA'
  set W : Finset (ℕ ⊕ ℕ) → ℝ := fun S => ∏ a ∈ Γ, if a ∈ S then π' a else 1 - π' a with hW
  have hAU : ∀ q ∈ Q₀, A q ⊆ U := fun q hq => Finset.subset_biUnion_of_mem A hq
  have hπ'Γ : ∀ a ∈ Γ, 0 ≤ π' a ∧ π' a ≤ 1 := by
    intro a ha
    rcases a with p | q
    · exact hπ p (Finset.inl_mem_disjSum.1 ha)
    · exact hπ₃
  have hW0 : ∀ S, 0 ≤ W S := fun S => Finset.prod_nonneg fun a ha => by
    split_ifs
    · exact (hπ'Γ a ha).1
    · linarith [(hπ'Γ a ha).2]
  have hWtot : ∑ S ∈ Γ.powerset, W S = 1 := (p246r_pm_basic Γ π').1
  have hA'Γ : ∀ q ∈ Q₀, A' q ⊆ Γ := fun q hq =>
    Finset.disjSum_mono (hAU q hq) (Finset.singleton_subset_iff.2 hq)
  have hprodA' : ∀ q, ∏ a ∈ A' q, π' a = π₃ * ∏ a ∈ A q, π a := by
    intro q
    simp only [hA', hπ', Finset.prod_disjSum, Finset.prod_singleton, Sum.elim_inl, Sum.elim_inr]
    ring
  set T₀ := π₃ * ∑ q ∈ Q₀, ∏ a ∈ A q, π a with hT₀
  have hπ0 : ∀ q ∈ Q₀, 0 ≤ ∏ a ∈ A q, π a := fun q hq =>
    Finset.prod_nonneg fun a ha => (hπ a (hAU q hq ha)).1
  have hT₀0 : 0 ≤ T₀ := mul_nonneg hπ₃.1 (Finset.sum_nonneg hπ0)
  have hSπ0 : 0 ≤ ∑ p ∈ U, π p := Finset.sum_nonneg fun p hp => (hπ p hp).1
  -- the events, as indicator functions on S
  set E1 : Finset (ℕ ⊕ ℕ) → Prop := fun S =>
    10 * ∑ p ∈ U, π p + 1 ≤ ((U.filter fun p => ({Sum.inl p} : Finset (ℕ ⊕ ℕ)) ⊆ S).card : ℝ) with hE1
  set E2 : Finset (ℕ ⊕ ℕ) → Prop := fun S =>
    10 * T₀ + 1 ≤ ((Q₀.filter fun q => A' q ⊆ S).card : ℝ) with hE2
  set E3 : Finset ℕ → Finset (ℕ ⊕ ℕ) → Prop := fun F S =>
    ((F.filter fun q => (A q).disjSum {q} ⊆ S).card : ℝ) ≤ π₃ * (∑ q ∈ F, ∏ a ∈ A q, π a) / 2 with hE3
  set E4 : ℕ → Finset (ℕ ⊕ ℕ) → Prop := fun p S =>
    K₆ ≤ (((Q₀.filter fun q => p ∈ A q).filter fun q => A' q ⊆ S).card : ℝ) with hE4
  set E5 : Finset ℕ → Finset (ℕ ⊕ ℕ) → Prop := fun T S => T.map Function.Embedding.inr ⊆ S with hE5
  set ind : Prop → ℝ := fun P => @ite ℝ P (Classical.dec P) 1 0 with hind
  have hind0 : ∀ P, 0 ≤ ind P := fun P => by simp only [hind]; split_ifs <;> norm_num
  set I : Finset (ℕ ⊕ ℕ) → ℝ := fun S => ind (E1 S) + ind (E2 S) + ind (E3 Q₀ S) +
      ∑ i, ind (E3 (Fam i) S) + ∑ p ∈ U, ind (E4 p S) + ∑ T ∈ 𝔅, ind (E5 T S) with hI
  have hwt : ∀ (P : Finset (ℕ ⊕ ℕ) → Prop), ∑ S ∈ Γ.powerset, W S * ind (P S) =
      ∑ S ∈ Γ.powerset.filter (fun S => P S), W S := by
    intro P
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [hind]
    split_ifs <;> ring
  -- probabilities of the events
  have hP1 : ∑ S ∈ Γ.powerset, W S * ind (E1 S) < 1 / 10 := by
    rw [hwt]
    have h := p246r_moment Γ π' hπ'Γ U (fun p => {Sum.inl p})
      (fun p hp => Finset.singleton_subset_iff.2 (Finset.inl_mem_disjSum.2 hp)) 1 1
      (fun p _ => by simp) (∑ p ∈ U, π p) hSπ0 (fun B _ hB => by
        have : B = ∅ := Finset.card_eq_zero.1 (by omega)
        subst this
        simp [hπ'])
      (10 * ∑ p ∈ U, π p + 1) (by linarith)
    simp only [pow_one] at h
    refine lt_of_le_of_lt h ?_
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hP2 : ∑ S ∈ Γ.powerset, W S * ind (E2 S) < 1 / 10 := by
    rw [hwt]
    have h := p246r_moment Γ π' hπ'Γ Q₀ A' hA'Γ (ℓ + 1) 1
      (fun q hq => by simp only [hA', Finset.card_disjSum, Finset.card_singleton]; have := hA q hq; omega)
      T₀ hT₀0 (fun B _ hB => by
        have : B = ∅ := Finset.card_eq_zero.1 (by omega)
        subst this
        simp only [Finset.sdiff_empty]
        rw [hT₀, Finset.mul_sum]
        exact le_of_eq (Finset.sum_congr rfl fun q _ => hprodA' q))
      (10 * T₀ + 1) (by linarith)
    simp only [pow_one] at h
    refine lt_of_le_of_lt h ?_
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hP3 : ∀ F ⊆ Q₀, ∑ S ∈ Γ.powerset, W S * ind (E3 F S) ≤
      Real.exp (-(π₃ * ∑ q ∈ F, ∏ a ∈ A q, π a) / (8 * (1 + D))) := by
    intro F hF
    rw [hwt]
    exact p246r_jstruct Q₀ A π π₃ hπ hπ₃ D hD0 hD F hF
  have hP4 : ∀ p ∈ U, ∑ S ∈ Γ.powerset, W S * ind (E4 p S) ≤
      ((((k - 1) * (ℓ + 1) : ℕ) + π₃ * M) / K₆) ^ k := by
    intro p hp
    rw [hwt]
    refine p246r_moment Γ π' hπ'Γ (Q₀.filter fun q => p ∈ A q) A'
      (fun q hq => hA'Γ q (Finset.mem_filter.1 hq).1) (ℓ + 1) k
      (fun q hq => by
        simp only [hA', Finset.card_disjSum, Finset.card_singleton]
        have := hA q (Finset.mem_filter.1 hq).1; omega)
      _ (add_nonneg (Nat.cast_nonneg _) (mul_nonneg hπ₃.1 hM0)) ?_ K₆ hK₆
    intro B hBΓ hB
    set C := U.filter fun a => Sum.inl a ∈ B with hC
    have hCU : C ⊆ U := Finset.filter_subset _ _
    have hCcard : C.card ≤ (k - 1) * (ℓ + 1) := by
      refine le_trans ?_ hB
      have : C.map Function.Embedding.inl ⊆ B := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
        exact (Finset.mem_filter.1 ha).2
      rw [← Finset.card_map Function.Embedding.inl]
      exact Finset.card_le_card this
    have hterm : ∀ q ∈ Q₀.filter (fun q => p ∈ A q), ∏ a ∈ A' q \ B, π' a ≤
        (if Sum.inr q ∈ B then 1 else 0) + π₃ * ∏ a ∈ A q \ C, π a := by
      intro q hq
      have hqQ := (Finset.mem_filter.1 hq).1
      have hsplit : A' q \ B = (A q \ C).disjSum ({q} \ (B.toRight)) := by
        ext x
        rcases x with a | b
        · simp only [hA', Finset.mem_sdiff, Finset.inl_mem_disjSum, hC, Finset.mem_filter, not_and]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2 (hAU q hqQ h1)⟩
        · simp [hA']
      rw [hsplit, Finset.prod_disjSum]
      simp only [hπ', Sum.elim_inl, Sum.elim_inr]
      have hp1 : ∏ a ∈ A q \ C, π a ≤ 1 := Finset.prod_le_one
        (fun a ha => (hπ a (hAU q hqQ (Finset.mem_sdiff.1 ha).1)).1)
        (fun a ha => (hπ a (hAU q hqQ (Finset.mem_sdiff.1 ha).1)).2)
      have hp0 : 0 ≤ ∏ a ∈ A q \ C, π a := Finset.prod_nonneg
        (fun a ha => (hπ a (hAU q hqQ (Finset.mem_sdiff.1 ha).1)).1)
      by_cases hqB : Sum.inr q ∈ B
      · have : ({q} : Finset ℕ) \ B.toRight = ∅ := by
          ext b; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_toRight,
            Finset.notMem_empty, iff_false, not_and, not_not]
          rintro rfl; exact hqB
        rw [this, Finset.prod_empty, mul_one, if_pos hqB]
        nlinarith [hπ₃.1]
      · have : ({q} : Finset ℕ) \ B.toRight = {q} := by
          ext b; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_toRight]
          constructor
          · rintro ⟨h, _⟩; exact h
          · rintro rfl; exact ⟨rfl, hqB⟩
        rw [this, Finset.prod_singleton, if_neg hqB]
        linarith
    calc ∑ q ∈ Q₀.filter (fun q => p ∈ A q), ∏ a ∈ A' q \ B, π' a
        ≤ ∑ q ∈ Q₀.filter (fun q => p ∈ A q), ((if Sum.inr q ∈ B then 1 else 0) + π₃ * ∏ a ∈ A q \ C, π a) :=
          Finset.sum_le_sum hterm
      _ = ∑ q ∈ Q₀.filter (fun q => p ∈ A q), (if Sum.inr q ∈ B then (1 : ℝ) else 0) +
            π₃ * ∑ q ∈ Q₀.filter (fun q => p ∈ A q), ∏ a ∈ A q \ C, π a := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (((k - 1) * (ℓ + 1) : ℕ) : ℝ) + π₃ * M := by
          apply add_le_add
          · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have : ((Q₀.filter fun q => p ∈ A q).filter fun q => Sum.inr q ∈ B).card ≤ B.card := by
              have hsub : (((Q₀.filter fun q => p ∈ A q).filter fun q => Sum.inr q ∈ B).map
                  Function.Embedding.inr) ⊆ B := by
                intro x hx
                obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hx
                exact (Finset.mem_filter.1 hb).2
              rw [← Finset.card_map Function.Embedding.inr]
              exact Finset.card_le_card hsub
            exact_mod_cast le_trans this hB
          · exact mul_le_mul_of_nonneg_left (hM p hp C hCU hCcard) hπ₃.1
  have hP5 : ∀ T ∈ 𝔅, ∑ S ∈ Γ.powerset, W S * ind (E5 T S) = π₃ ^ T.card := by
    intro T hT
    have hTΓ : T.map Function.Embedding.inr ⊆ Γ := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.inr_mem_disjSum.2 (h𝔅 T hT hb)
    have h := (p246r_pm_basic Γ π').2 _ hTΓ (fun _ => 1) (fun _ => rfl)
    simp only [mul_one] at h
    rw [(p246r_pm_basic Γ π').1, mul_one] at h
    rw [Finset.prod_map] at h
    simp only [hπ', Function.Embedding.inr_apply, Sum.elim_inr, Finset.prod_const] at h
    rw [← h]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [hind, hE5]
    split_ifs
    · simp only [mul_one, hW, hπ']
    · simp
  have hIsum : ∑ S ∈ Γ.powerset, W S * I S < 1 := by
    have e : ∑ S ∈ Γ.powerset, W S * I S =
        ∑ S ∈ Γ.powerset, W S * ind (E1 S) + ∑ S ∈ Γ.powerset, W S * ind (E2 S) +
        ∑ S ∈ Γ.powerset, W S * ind (E3 Q₀ S) +
        ∑ i, ∑ S ∈ Γ.powerset, W S * ind (E3 (Fam i) S) +
        ∑ p ∈ U, ∑ S ∈ Γ.powerset, W S * ind (E4 p S) +
        ∑ T ∈ 𝔅, ∑ S ∈ Γ.powerset, W S * ind (E5 T S) := by
      simp only [hI, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Γ.powerset) (t := Finset.univ),
        Finset.sum_comm (s := Γ.powerset) (t := U), Finset.sum_comm (s := Γ.powerset) (t := 𝔅)]
    rw [e]
    have h3 := hP3 Q₀ (Finset.Subset.refl _)
    have h3i : ∑ i, ∑ S ∈ Γ.powerset, W S * ind (E3 (Fam i) S) ≤
        ∑ i, Real.exp (-(π₃ * ∑ q ∈ Fam i, ∏ a ∈ A q, π a) / (8 * (1 + D))) :=
      Finset.sum_le_sum fun i _ => hP3 (Fam i) (hFam i)
    have h4 : ∑ p ∈ U, ∑ S ∈ Γ.powerset, W S * ind (E4 p S) ≤
        (U.card : ℝ) * ((((k - 1) * (ℓ + 1) : ℕ) + π₃ * M) / K₆) ^ k := by
      calc ∑ p ∈ U, ∑ S ∈ Γ.powerset, W S * ind (E4 p S)
          ≤ ∑ p ∈ U, ((((k - 1) * (ℓ + 1) : ℕ) + π₃ * M) / K₆) ^ k := Finset.sum_le_sum hP4
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h5 : ∑ T ∈ 𝔅, ∑ S ∈ Γ.powerset, W S * ind (E5 T S) = ∑ T ∈ 𝔅, π₃ ^ T.card :=
      Finset.sum_congr rfl hP5
    rw [hT₀] at hsum
    linarith [hP1, hP2]
  obtain ⟨S, hSpow, hSI⟩ : ∃ S ∈ Γ.powerset, I S < 1 := by
    by_contra hcon
    push Not at hcon
    have : ∑ S ∈ Γ.powerset, W S ≤ ∑ S ∈ Γ.powerset, W S * I S :=
      Finset.sum_le_sum fun S hS => by nlinarith [hW0 S, hcon S hS]
    linarith
  -- all events fail at S
  have hI0 : ∀ x ∈ ({ind (E1 S), ind (E2 S), ind (E3 Q₀ S)} : Finset ℝ), x < 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have h1 := hind0 (E1 S); have h2 := hind0 (E2 S); have h3 := hind0 (E3 Q₀ S)
    have hs1 : 0 ≤ ∑ i, ind (E3 (Fam i) S) := Finset.sum_nonneg fun i _ => hind0 _
    have hs2 : 0 ≤ ∑ p ∈ U, ind (E4 p S) := Finset.sum_nonneg fun p _ => hind0 _
    have hs3 : 0 ≤ ∑ T ∈ 𝔅, ind (E5 T S) := Finset.sum_nonneg fun T _ => hind0 _
    simp only [hI] at hSI
    rcases hx with rfl | rfl | rfl <;> linarith
  have hnot : ∀ P : Prop, ind P < 1 → ¬ P := by
    intro P hP h
    simp only [hind] at hP
    rw [if_pos h] at hP
    exact lt_irrefl _ hP
  have hrest : ∀ x ∈ (Finset.univ : Finset τ), ind (E3 (Fam x) S) < 1 := by
    intro i _
    have h1 := hind0 (E1 S); have h2 := hind0 (E2 S); have h3 := hind0 (E3 Q₀ S)
    have hs1 : ind (E3 (Fam i) S) ≤ ∑ i, ind (E3 (Fam i) S) :=
      Finset.single_le_sum (f := fun i => ind (E3 (Fam i) S)) (fun i _ => hind0 _) (Finset.mem_univ i)
    have hs2 : 0 ≤ ∑ p ∈ U, ind (E4 p S) := Finset.sum_nonneg fun p _ => hind0 _
    have hs3 : 0 ≤ ∑ T ∈ 𝔅, ind (E5 T S) := Finset.sum_nonneg fun T _ => hind0 _
    simp only [hI] at hSI
    linarith
  have hrest4 : ∀ p ∈ U, ind (E4 p S) < 1 := by
    intro p hp
    have h1 := hind0 (E1 S); have h2 := hind0 (E2 S); have h3 := hind0 (E3 Q₀ S)
    have hs1 : 0 ≤ ∑ i, ind (E3 (Fam i) S) := Finset.sum_nonneg fun i _ => hind0 _
    have hs2 : ind (E4 p S) ≤ ∑ p ∈ U, ind (E4 p S) :=
      Finset.single_le_sum (f := fun p => ind (E4 p S)) (fun p _ => hind0 _) hp
    have hs3 : 0 ≤ ∑ T ∈ 𝔅, ind (E5 T S) := Finset.sum_nonneg fun T _ => hind0 _
    simp only [hI] at hSI
    linarith
  have hrest5 : ∀ T ∈ 𝔅, ind (E5 T S) < 1 := by
    intro T hT
    have h1 := hind0 (E1 S); have h2 := hind0 (E2 S); have h3 := hind0 (E3 Q₀ S)
    have hs1 : 0 ≤ ∑ i, ind (E3 (Fam i) S) := Finset.sum_nonneg fun i _ => hind0 _
    have hs2 : 0 ≤ ∑ p ∈ U, ind (E4 p S) := Finset.sum_nonneg fun p _ => hind0 _
    have hs3 : ind (E5 T S) ≤ ∑ T ∈ 𝔅, ind (E5 T S) :=
      Finset.single_le_sum (f := fun T => ind (E5 T S)) (fun T _ => hind0 _) hT
    simp only [hI] at hSI
    linarith
  -- the set Q
  set Q := Q₀.filter fun q => A' q ⊆ S with hQ
  have hmemQ : ∀ q, q ∈ Q ↔ q ∈ Q₀ ∧ (∀ a ∈ A q, Sum.inl a ∈ S) ∧ Sum.inr q ∈ S := by
    intro q
    simp only [hQ, Finset.mem_filter, hA', Finset.disjSum_subset, Finset.singleton_subset_iff,
      Finset.mem_toRight]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun a ha => Finset.mem_toLeft.1 (h2 ha), h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun a ha => Finset.mem_toLeft.2 (h2 a ha), h3⟩
  refine ⟨Q, Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hnot (E1 S) (hI0 (ind (E1 S)) (by simp))
    simp only [hE1, not_le] at h1
    refine lt_of_le_of_lt ?_ h1
    have : Q.biUnion A ⊆ U.filter fun p => ({Sum.inl p} : Finset (ℕ ⊕ ℕ)) ⊆ S := by
      intro p hp
      obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.1 hp
      obtain ⟨hq0, hqa, _⟩ := (hmemQ q).1 hq
      exact Finset.mem_filter.2 ⟨hAU q hq0 hpq, Finset.singleton_subset_iff.2 (hqa p hpq)⟩
    exact_mod_cast Finset.card_le_card this
  · have h2 := hnot (E2 S) (hI0 (ind (E2 S)) (by simp))
    simp only [hE2, not_le] at h2
    exact h2
  · have h3 := hnot (E3 Q₀ S) (hI0 (ind (E3 Q₀ S)) (by simp))
    simp only [hE3, not_le] at h3
    exact h3
  · intro p
    by_cases hp : p ∈ U
    · have h4 := hnot _ (hrest4 p hp)
      simp only [hE4, not_le] at h4
      have : (Q.filter fun q => p ∈ A q) = (Q₀.filter fun q => p ∈ A q).filter fun q => A' q ⊆ S := by
        ext q; simp only [hQ, Finset.mem_filter]; tauto
      rw [this]; exact h4
    · have : (Q.filter fun q => p ∈ A q) = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hq hpq
        exact hp (hAU q ((hmemQ q).1 hq).1 hpq)
      rw [this, Finset.card_empty, Nat.cast_zero]; exact hK₆
  · intro T hT hTQ
    have h5 := hnot _ (hrest5 T hT)
    apply h5
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hx
    exact ((hmemQ b).1 (hTQ hb)).2.2
  · intro i
    have h := hnot _ (hrest i (Finset.mem_univ i))
    simp only [hE3, not_le] at h
    have : Q ∩ Fam i = (Fam i).filter fun q => (A q).disjSum {q} ⊆ S := by
      ext q
      simp only [Finset.mem_inter, hQ, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hFam i h1, h2⟩, h1⟩
    rw [this]; exact h
