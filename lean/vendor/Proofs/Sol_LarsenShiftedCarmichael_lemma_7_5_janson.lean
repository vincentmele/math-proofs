/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_7_5_janson`, Prove2Me theorem d8fe9107-ce67-5ca2-a97c-8c03f9efa786
  https://prove2.me/theorems/d8fe9107-ce67-5ca2-a97c-8c03f9efa786
Submission 0e5d38c5-7da0-4735-930a-83d31f3545ec by vincentmele,
  submitted 2026-12-28 01:21 UTC, accepted 2026-12-28 01:22 UTC.
Statement by vincentmele, published 2026-12-27 19:16 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:22 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_5_janson`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

/-- Averaging (AM-GM) over `m` exponents: if each `∑ exp (a j ω) ≤ |Ω|` then
`∑ exp ((∑_j a j ω) / m) ≤ |Ω|`. -/
private theorem p246d_amgm {β : Type*} (Ω : Finset β) (m : ℕ) (hm : 1 ≤ m) (a : ℕ → β → ℝ)
    (h : ∀ j ∈ Finset.range m, ∑ ω ∈ Ω, Real.exp (a j ω) ≤ Ω.card) :
    ∑ ω ∈ Ω, Real.exp ((∑ j ∈ Finset.range m, a j ω) / m) ≤ Ω.card := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have pt : ∀ ω, Real.exp ((∑ j ∈ Finset.range m, a j ω) / m)
      ≤ (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, Real.exp (a j ω) := by
    intro ω
    have h1 := Real.geom_mean_le_arith_mean_weighted (Finset.range m) (fun _ => 1 / (m : ℝ))
      (fun j => Real.exp (a j ω)) (fun _ _ => by positivity)
      (by simp; field_simp) (fun _ _ => (Real.exp_pos _).le)
    have e : ∏ j ∈ Finset.range m, Real.exp (a j ω) ^ (1 / (m : ℝ))
        = Real.exp ((∑ j ∈ Finset.range m, a j ω) / m) := by
      simp only [← Real.exp_mul]
      rw [← Real.exp_sum, ← Finset.sum_mul]; congr 1; ring
    rw [e] at h1
    simpa [← Finset.mul_sum] using h1
  calc ∑ ω ∈ Ω, Real.exp ((∑ j ∈ Finset.range m, a j ω) / m)
      ≤ ∑ ω ∈ Ω, (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, Real.exp (a j ω) := Finset.sum_le_sum fun ω _ => pt ω
    _ = (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, ∑ ω ∈ Ω, Real.exp (a j ω) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, (Ω.card : ℝ) := by
        gcongr with j hj; exact h j hj
    _ = Ω.card := by simp; field_simp

/-- For a pairwise-disjoint family, the product of `1 + c·I_q` averages to `(1 + c/2^ℓ)^|C|`. -/
private theorem p246d_class_sum {α ι : Type*} [DecidableEq α] (Γ : Finset α) (C : Finset ι) (A : ι → Finset α)
    (ℓ : ℕ) (hA : ∀ q ∈ C, A q ⊆ Γ ∧ (A q).card = ℓ)
    (hdisj : ∀ q ∈ C, ∀ q' ∈ C, q ≠ q' → Disjoint (A q) (A q')) (c : ℝ) :
    ∑ Γ' ∈ Γ.powerset, ∏ q ∈ C, (1 + c * (if A q ⊆ Γ' then (1 : ℝ) else 0))
      = 2 ^ Γ.card * (1 + c / 2 ^ ℓ) ^ C.card := by
  classical
  have step : ∀ Γ' : Finset α, ∏ q ∈ C, (1 + c * (if A q ⊆ Γ' then (1 : ℝ) else 0))
      = ∑ T ∈ C.powerset, c ^ T.card * (if T.biUnion A ⊆ Γ' then (1 : ℝ) else 0) := by
    intro Γ'
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_boole]
    congr 1
    simp only [Finset.biUnion_subset]
  rw [Finset.sum_congr rfl (fun Γ' _ => step Γ'), Finset.sum_comm]
  have inner : ∀ T ∈ C.powerset, ∑ Γ' ∈ Γ.powerset, c ^ T.card * (if T.biUnion A ⊆ Γ' then (1 : ℝ) else 0)
      = 2 ^ Γ.card * (c / 2 ^ ℓ) ^ T.card := by
    intro T hT
    have hTC := Finset.mem_powerset.1 hT
    have hUΓ : T.biUnion A ⊆ Γ := Finset.biUnion_subset.2 fun q hq => (hA q (hTC hq)).1
    have hUcard : (T.biUnion A).card = ℓ * T.card := by
      rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl (fun q hq => (hA q (hTC hq)).2)]; simp [mul_comm]
      · intro q hq q' hq' hne; exact hdisj q (hTC hq) q' (hTC hq') hne
    rw [← Finset.mul_sum, Finset.sum_boole]
    have h2 : (Γ.powerset.filter (fun Γ' => T.biUnion A ⊆ Γ')).card = 2 ^ (Γ.card - (T.biUnion A).card) := by
      rw [← Finset.Icc_eq_filter_powerset, Finset.card_Icc_finset hUΓ]
    rw [h2, hUcard]
    have hle : ℓ * T.card ≤ Γ.card := hUcard ▸ Finset.card_le_card hUΓ
    push_cast
    rw [div_pow, ← pow_mul, pow_sub₀ _ (by norm_num) hle]
    field_simp
  rw [Finset.sum_congr rfl inner, ← Finset.mul_sum]
  congr 1
  have := Finset.sum_pow_mul_eq_add_pow (c / 2 ^ ℓ) (1 : ℝ) C
  simp only [one_pow, mul_one] at this
  rw [this, add_comm]

/-- Exponential moment of the count over a pairwise-disjoint class. -/
private theorem p246d_class_exp {α ι : Type*} [DecidableEq α] (Γ : Finset α) (C : Finset ι) (A : ι → Finset α)
    (ℓ : ℕ) (hA : ∀ q ∈ C, A q ⊆ Γ ∧ (A q).card = ℓ)
    (hdisj : ∀ q ∈ C, ∀ q' ∈ C, q ≠ q' → Disjoint (A q) (A q')) :
    ∑ Γ' ∈ Γ.powerset, Real.exp (-(∑ q ∈ C, (if A q ⊆ Γ' then (1 : ℝ) else 0)))
      ≤ 2 ^ Γ.card * Real.exp (-((C.card : ℝ) / 2 ^ ℓ * (1 - Real.exp (-1)))) := by
  set c : ℝ := Real.exp (-1) - 1 with hc
  have hc1 : -1 ≤ c := by have := Real.exp_pos (-1); rw [hc]; linarith
  have hexp : ∀ Γ' : Finset α, Real.exp (-(∑ q ∈ C, (if A q ⊆ Γ' then (1 : ℝ) else 0)))
      = ∏ q ∈ C, (1 + c * (if A q ⊆ Γ' then (1 : ℝ) else 0)) := by
    intro Γ'
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases h : A q ⊆ Γ' <;> simp [h, hc]
  rw [Finset.sum_congr rfl fun Γ' _ => hexp Γ', p246d_class_sum Γ C A ℓ hA hdisj c]
  have h2ℓ : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have hb : 0 ≤ 1 + c / 2 ^ ℓ := by
    have : -1 ≤ c / 2 ^ ℓ := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [Real.exp_pos (-1)]
    linarith
  have hle : 1 + c / 2 ^ ℓ ≤ Real.exp (c / 2 ^ ℓ) := by linarith [Real.add_one_le_exp (c / 2 ^ ℓ)]
  have h3 : (1 + c / 2 ^ ℓ) ^ C.card ≤ Real.exp (-((C.card : ℝ) / 2 ^ ℓ * (1 - Real.exp (-1)))) := by
    calc (1 + c / 2 ^ ℓ) ^ C.card ≤ Real.exp (c / 2 ^ ℓ) ^ C.card := pow_le_pow_left₀ hb hle _
      _ = Real.exp (C.card * (c / 2 ^ ℓ)) := (Real.exp_nat_mul _ _).symm
      _ = _ := by congr 1; rw [hc]; ring
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Greedy colouring of the intersection graph. -/
private theorem p246d_coloring {α ι : Type*} [DecidableEq α] [DecidableEq ι] (F : Finset ι) (A : ι → Finset α)
    (ℓ D : ℕ) (hA : ∀ q ∈ F, (A q).card = ℓ)
    (hD : ∀ g : α, (F.filter (fun q => g ∈ A q)).card ≤ D) :
    ∃ κ : ι → ℕ, (∀ q ∈ F, κ q < ℓ * (D - 1) + 1) ∧
      ∀ q ∈ F, ∀ q' ∈ F, q ≠ q' → ¬ Disjoint (A q) (A q') → κ q ≠ κ q' := by
  suffices H : ∀ F' : Finset ι, F' ⊆ F → ∃ κ : ι → ℕ, (∀ q ∈ F', κ q < ℓ * (D - 1) + 1) ∧
      ∀ q ∈ F', ∀ q' ∈ F', q ≠ q' → ¬ Disjoint (A q) (A q') → κ q ≠ κ q' from H F (Finset.Subset.refl _)
  intro F'
  induction F' using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a F' ha ih =>
    intro hsub
    obtain ⟨κ, hκ1, hκ2⟩ := ih ((Finset.subset_insert _ _).trans hsub)
    have haF : a ∈ F := hsub (Finset.mem_insert_self _ _)
    have hF' : F' ⊆ F := (Finset.subset_insert _ _).trans hsub
    set N := F'.filter (fun q' => ¬ Disjoint (A a) (A q')) with hNdef
    have hN : N.card ≤ ℓ * (D - 1) := by
      have hsub2 : N ⊆ (A a).biUnion (fun g => F'.filter (fun q' => g ∈ A q')) := by
        intro q' hq'
        rw [hNdef, Finset.mem_filter, Finset.not_disjoint_iff] at hq'
        obtain ⟨hq'F, g, hg1, hg2⟩ := hq'
        exact Finset.mem_biUnion.2 ⟨g, hg1, Finset.mem_filter.2 ⟨hq'F, hg2⟩⟩
      calc N.card ≤ ((A a).biUnion (fun g => F'.filter (fun q' => g ∈ A q'))).card :=
            Finset.card_le_card hsub2
        _ ≤ ∑ g ∈ A a, (F'.filter (fun q' => g ∈ A q')).card := Finset.card_biUnion_le
        _ ≤ ∑ g ∈ A a, (D - 1) := by
            refine Finset.sum_le_sum fun g hg => ?_
            have h1 : F'.filter (fun q' => g ∈ A q') ⊆ (F.filter (fun q' => g ∈ A q')).erase a := by
              intro q' hq'
              rw [Finset.mem_filter] at hq'
              rw [Finset.mem_erase, Finset.mem_filter]
              exact ⟨fun h => ha (h ▸ hq'.1), hF' hq'.1, hq'.2⟩
            have h2 := Finset.card_le_card h1
            rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨haF, hg⟩)] at h2
            have := hD g
            omega
        _ = ℓ * (D - 1) := by rw [Finset.sum_const, hA a haF]; simp
    have hT : (N.image κ).card ≤ ℓ * (D - 1) := Finset.card_image_le.trans hN
    obtain ⟨c, hc, hcT⟩ : ∃ c ∈ Finset.range (ℓ * (D - 1) + 1), c ∉ N.image κ := by
      by_contra hcon
      push Not at hcon
      have h1 : Finset.range (ℓ * (D - 1) + 1) ⊆ N.image κ := hcon
      have := Finset.card_le_card h1
      simp at this
      omega
    refine ⟨Function.update κ a c, ?_, ?_⟩
    · intro q hq
      by_cases hqa : q = a
      · rw [hqa, Function.update_self]; exact Finset.mem_range.1 hc
      · rw [Function.update_of_ne hqa]
        exact hκ1 q ((Finset.mem_insert.1 hq).resolve_left hqa)
    · intro q hq q' hq' hne hnd
      by_cases hqa : q = a
      · have hq'a : q' ≠ a := fun h => hne (hqa.trans h.symm)
        have hq'F : q' ∈ F' := (Finset.mem_insert.1 hq').resolve_left hq'a
        rw [hqa, Function.update_self, Function.update_of_ne hq'a]
        intro heq
        apply hcT
        rw [heq]
        refine Finset.mem_image_of_mem κ ?_
        rw [hNdef, Finset.mem_filter]
        exact ⟨hq'F, by rw [hqa] at hnd; exact hnd⟩
      · by_cases hq'a : q' = a
        · have hqF : q ∈ F' := (Finset.mem_insert.1 hq).resolve_left hqa
          rw [hq'a, Function.update_self, Function.update_of_ne hqa]
          intro heq
          apply hcT
          rw [← heq]
          refine Finset.mem_image_of_mem κ ?_
          rw [hNdef, Finset.mem_filter]
          refine ⟨hqF, fun h => hnd ?_⟩
          rw [hq'a]; exact h.symm
        · rw [Function.update_of_ne hqa, Function.update_of_ne hq'a]
          exact hκ2 q ((Finset.mem_insert.1 hq).resolve_left hqa) q'
            ((Finset.mem_insert.1 hq').resolve_left hq'a) hne hnd

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_5_janson {α ι : Type*} [DecidableEq α] (Γ : Finset α) (F : Finset ι) (A : ι → Finset α)
    (ℓ D : ℕ) (hA : ∀ q ∈ F, A q ⊆ Γ ∧ (A q).card = ℓ)
    (hD : ∀ g ∈ Γ, (F.filter fun q => g ∈ A q).card ≤ D) :
    ((Γ.powerset.filter fun Γ' =>
          ((F.filter fun q => A q ⊆ Γ').card : ℝ) ≤ (F.card : ℝ) / 2 ^ ℓ / 2).card : ℝ) /
        2 ^ Γ.card ≤
      Real.exp (-((F.card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) := by
  classical
  have hpow : (0 : ℝ) < 2 ^ Γ.card := by positivity
  have hpc : ((Γ.powerset.card : ℕ) : ℝ) = 2 ^ Γ.card := by simp
  set bad := Γ.powerset.filter fun Γ' =>
      ((F.filter fun q => A q ⊆ Γ').card : ℝ) ≤ (F.card : ℝ) / 2 ^ ℓ / 2 with hbad
  have hbadle : ((bad.card : ℕ) : ℝ) ≤ 2 ^ Γ.card := by
    rw [← hpc]; exact_mod_cast Finset.card_filter_le _ _
  by_cases hdeg : ℓ = 0 ∨ D = 0
  · have : (8 : ℝ) * ℓ * D = 0 := by rcases hdeg with h | h <;> simp [h]
    rw [this, div_zero, Real.exp_zero, div_le_one hpow]
    exact hbadle
  push Not at hdeg
  obtain ⟨hℓ, hD0⟩ := hdeg
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.2 hℓ
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.2 hD0
  set m := ℓ * (D - 1) + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hmle : (m : ℝ) ≤ ℓ * D := by
    have : m ≤ ℓ * D := by
      have : ℓ * D = ℓ * (D - 1) + ℓ := by
        have : D = (D - 1) + 1 := by omega
        conv_lhs => rw [this]
        ring
      omega
    exact_mod_cast this
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hD' : ∀ g : α, (F.filter (fun q => g ∈ A q)).card ≤ D := by
    intro g
    by_cases hg : g ∈ Γ
    · exact hD g hg
    · have : F.filter (fun q => g ∈ A q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq hgq
        exact hg ((hA q hq).1 hgq)
      rw [this]; simp
  obtain ⟨κ, hκ1, hκ2⟩ := p246d_coloring F A ℓ D (fun q hq => (hA q hq).2) hD'
  set C : ℕ → Finset ι := fun j => F.filter (fun q => κ q = j) with hC
  have hCA : ∀ j, ∀ q ∈ C j, A q ⊆ Γ ∧ (A q).card = ℓ := by
    intro j q hq; exact hA q (Finset.mem_filter.1 hq).1
  have hCd : ∀ j, ∀ q ∈ C j, ∀ q' ∈ C j, q ≠ q' → Disjoint (A q) (A q') := by
    intro j q hq q' hq' hne
    by_contra hnd
    have h1 := Finset.mem_filter.1 hq
    have h2 := Finset.mem_filter.1 hq'
    exact hκ2 q h1.1 q' h2.1 hne hnd (h1.2.trans h2.2.symm)
  -- the counts
  set I : ι → Finset α → ℝ := fun q Γ' => if A q ⊆ Γ' then (1 : ℝ) else 0 with hI
  set s : ℝ := 1 - Real.exp (-1) with hs
  have hs58 : 5 / 8 ≤ s := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have h3 : Real.exp (-1) ≤ 3 / 8 := by
      rw [h2, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      norm_num; linarith
    rw [hs]; linarith
  set μ : ℝ := (F.card : ℝ) / 2 ^ ℓ with hμ
  have hμ0 : 0 ≤ μ := by positivity
  set μj : ℕ → ℝ := fun j => ((C j).card : ℝ) / 2 ^ ℓ with hμj
  have hμsum : ∑ j ∈ Finset.range m, μj j = μ := by
    rw [hμ, ← Finset.sum_div]
    congr 1
    have := Finset.card_eq_sum_card_fiberwise (f := κ) (s := F) (t := Finset.range m)
      (fun q hq => Finset.mem_range.2 (hκ1 q hq))
    exact_mod_cast this.symm
  set X : Finset α → ℝ := fun Γ' => ∑ q ∈ F, I q Γ' with hX
  set Xj : ℕ → Finset α → ℝ := fun j Γ' => ∑ q ∈ C j, I q Γ' with hXj
  have hXsum : ∀ Γ', ∑ j ∈ Finset.range m, Xj j Γ' = X Γ' := by
    intro Γ'
    exact Finset.sum_fiberwise_of_maps_to (g := κ) (fun q hq => Finset.mem_range.2 (hκ1 q hq)) _
  have hXcard : ∀ Γ', X Γ' = ((F.filter fun q => A q ⊆ Γ').card : ℝ) := by
    intro Γ'; simp [hX, hI, Finset.sum_boole]
  set a : ℕ → Finset α → ℝ := fun j Γ' => -(Xj j Γ') + μj j * s with ha
  have hcls : ∀ j ∈ Finset.range m, ∑ Γ' ∈ Γ.powerset, Real.exp (a j Γ') ≤ (Γ.powerset.card : ℝ) := by
    intro j _
    have h1 := p246d_class_exp Γ (C j) A ℓ (hCA j) (hCd j)
    have h2 : ∀ Γ', Real.exp (a j Γ') = Real.exp (μj j * s) * Real.exp (-(Xj j Γ')) := by
      intro Γ'; rw [← Real.exp_add]; congr 1; simp only [ha]; ring
    rw [Finset.sum_congr rfl fun Γ' _ => h2 Γ', ← Finset.mul_sum, hpc]
    calc Real.exp (μj j * s) * ∑ Γ' ∈ Γ.powerset, Real.exp (-(Xj j Γ'))
        ≤ Real.exp (μj j * s) * (2 ^ Γ.card * Real.exp (-(((C j).card : ℝ) / 2 ^ ℓ * (1 - Real.exp (-1))))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 2 ^ Γ.card := by
          have : Real.exp (μj j * s) * Real.exp (-(((C j).card : ℝ) / 2 ^ ℓ * (1 - Real.exp (-1)))) = 1 := by
            rw [← Real.exp_add]; simp only [hμj, hs]; simp
          calc _ = 2 ^ Γ.card * (Real.exp (μj j * s) * Real.exp (-(((C j).card : ℝ) / 2 ^ ℓ * (1 - Real.exp (-1))))) := by ring
            _ = _ := by rw [this, mul_one]
  have hmain := p246d_amgm Γ.powerset m hm1 a hcls
  have hasum : ∀ Γ', (∑ j ∈ Finset.range m, a j Γ') = -(X Γ') + μ * s := by
    intro Γ'
    simp only [ha, Finset.sum_add_distrib, Finset.sum_neg_distrib, hXsum, ← Finset.sum_mul, hμsum]
  simp only [hasum] at hmain
  -- Markov
  have hlow : ∀ Γ' ∈ bad, Real.exp (μ / (8 * m)) ≤ Real.exp ((-(X Γ') + μ * s) / m) := by
    intro Γ' hΓ'
    have hle := (Finset.mem_filter.1 hΓ').2
    rw [← hXcard Γ'] at hle
    apply Real.exp_le_exp.2
    rw [div_le_div_iff₀ (by positivity) hmR]
    have hle' : X Γ' ≤ μ / 2 := by rw [hμ]; exact hle
    have h5 : μ / 8 ≤ -(X Γ') + μ * s := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h5 hmR.le]
  have h1 : (bad.card : ℝ) * Real.exp (μ / (8 * m)) ≤ ∑ Γ' ∈ bad, Real.exp ((-(X Γ') + μ * s) / m) := by
    have := Finset.card_nsmul_le_sum bad (fun Γ' => Real.exp ((-(X Γ') + μ * s) / m)) _ hlow
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ Γ' ∈ bad, Real.exp ((-(X Γ') + μ * s) / m)
      ≤ ∑ Γ' ∈ Γ.powerset, Real.exp ((-(X Γ') + μ * s) / m) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  rw [hpc] at hmain
  have h3 : (bad.card : ℝ) * Real.exp (μ / (8 * m)) ≤ 2 ^ Γ.card := by linarith
  have h4 : (bad.card : ℝ) / 2 ^ Γ.card ≤ Real.exp (-(μ / (8 * m))) := by
    rw [div_le_iff₀ hpow, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
    exact h3
  refine h4.trans (Real.exp_le_exp.2 ?_)
  rw [neg_div, neg_le_neg_iff]
  have hℓD : (0 : ℝ) < (ℓ : ℝ) * D := by positivity
  apply div_le_div_of_nonneg_left hμ0 (by positivity)
  nlinarith
