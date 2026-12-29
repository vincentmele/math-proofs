/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_fl_comb`, Prove2Me theorem 91df7f57-0308-5663-9786-8a2a556ef862
  https://prove2.me/theorems/91df7f57-0308-5663-9786-8a2a556ef862
Submission ef6aa087-2136-4742-9696-8b9211c0330c by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:07 UTC.
Statement by vincentmele, published 2026-12-27 01:58 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:07 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_comb`;
  19 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245e_fl_bonf

/-!
# The block-product (Brun–Hooley type) sieve inequalities (child `p245e_fl_comb`)

The sifting primes `T` (the primes of `𝔓` below `z`) are split into blocks `T_j = {p ∈ T : blk p = j}`,
`j < J`. On block `j` we use Bonferroni's truncations `b_j = ∑_{S ⊆ T_j, |S| ≤ m_j} (-1)^{|S|} 1_{∏S ∣ a}`
(`m_j` even, so `b_j ≥ 1_{(a, T_j) = 1}`) and `a_j` (truncation `m_j - 1`, so `a_j ≤ 1_{(a, T_j) = 1}`).
Then pointwise `1_{(a,T)=1} = ∏_j 1_{(a,T_j)=1} ≤ ∏_j b_j` and
`1_{(a,T)=1} ≥ ∏_j b_j - ∑_j (b_j - a_j) ∏_{i ≠ j} b_i`. Both weights are sums `∑_S c(S) 1_{∏S ∣ a}` over sets `S`
of primes with `∏ S ≤ ∏_j Bd_j ^ m_j` and `|c(S)| ≤ 1`, resp. `≤ 2J + 1`; summing over `𝒜` and writing
`|𝒜_d| = ω(d) X / d + R_d` gives the two inequalities, with the remainder bounded by the sum of `|R_d|` over
squarefree `d ≤ ∏_j Bd_j ^ m_j` supported on `𝔓`.
-/

open Finset L2MinusVanishing

namespace P245eComb

private noncomputable def ev (c : Finset ℕ → ℝ) (T : Finset ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ S ∈ T.powerset, c S * ∏ p ∈ S, y p

/-- `F` is a combination `∑_{S ⊆ T} c(S) ∏_{p ∈ S} y p` with `|c| ≤ M` and `∏ S ≤ D` on the support. -/
private def Rep (T : Finset ℕ) (D M : ℝ) (F : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ c : Finset ℕ → ℝ, (∀ S, |c S| ≤ M) ∧ (∀ S ⊆ T, c S ≠ 0 → (∏ p ∈ S, (p : ℝ)) ≤ D) ∧
    ∀ y, F y = ev c T y

private lemma rep_mono {T : Finset ℕ} {D D' M M' : ℝ} {F : (ℕ → ℝ) → ℝ} (h : Rep T D M F) (hD : D ≤ D')
    (hM : M ≤ M') : Rep T D' M' F := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, fun S => (h1 S).trans hM, fun S hS hc => (h2 S hS hc).trans hD, h3⟩

private lemma rep_one : Rep ∅ 1 1 (fun _ => 1) := by
  refine ⟨fun S => if S = ∅ then 1 else 0, ?_, ?_, ?_⟩
  · intro S; dsimp only; split_ifs <;> simp
  · intro S hS _
    have : S = ∅ := Finset.subset_empty.mp hS
    subst this; simp
  · intro y; simp [ev]

private lemma rep_zero (T : Finset ℕ) (D : ℝ) : Rep T D 0 (fun _ => 0) :=
  ⟨fun _ => 0, fun S => by simp, fun S _ h => absurd rfl h, fun y => by simp [ev]⟩

private lemma rep_add {T : Finset ℕ} {D M₁ M₂ : ℝ} {F₁ F₂ : (ℕ → ℝ) → ℝ} (h₁ : Rep T D M₁ F₁)
    (h₂ : Rep T D M₂ F₂) : Rep T D (M₁ + M₂) (fun y => F₁ y + F₂ y) := by
  obtain ⟨c₁, a₁, b₁, e₁⟩ := h₁
  obtain ⟨c₂, a₂, b₂, e₂⟩ := h₂
  refine ⟨fun S => c₁ S + c₂ S, fun S => (abs_add_le _ _).trans (add_le_add (a₁ S) (a₂ S)), ?_, ?_⟩
  · intro S hS hc
    by_cases h : c₁ S = 0
    · exact b₂ S hS (by intro h'; apply hc; simp [h, h'])
    · exact b₁ S hS h
  · intro y; dsimp only; rw [e₁, e₂]; unfold ev; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro S _; ring

private lemma rep_neg {T : Finset ℕ} {D M : ℝ} {F : (ℕ → ℝ) → ℝ} (h : Rep T D M F) :
    Rep T D M (fun y => - F y) := by
  obtain ⟨c, a, b, e⟩ := h
  refine ⟨fun S => - c S, fun S => by rw [abs_neg]; exact a S,
    fun S hS hc => b S hS (by intro h; apply hc; simp [h]), ?_⟩
  intro y; dsimp only; rw [e]; unfold ev; rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro S _; ring

private lemma rep_sub {T : Finset ℕ} {D M₁ M₂ : ℝ} {F₁ F₂ : (ℕ → ℝ) → ℝ} (h₁ : Rep T D M₁ F₁)
    (h₂ : Rep T D M₂ F₂) : Rep T D (M₁ + M₂) (fun y => F₁ y - F₂ y) := by
  have := rep_add h₁ (rep_neg h₂)
  simpa only [sub_eq_add_neg] using this

private lemma rep_finset_sum {T : Finset ℕ} {D : ℝ} (F : ℕ → (ℕ → ℝ) → ℝ) (M : ℕ → ℝ) (s : Finset ℕ)
    (h : ∀ j ∈ s, Rep T D (M j) (F j)) :
    Rep T D (∑ j ∈ s, M j) (fun y => ∑ j ∈ s, F j y) := by
  induction s using Finset.induction_on with
  | empty => simpa using rep_zero T D
  | insert a s ha ih =>
    have ih' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have := rep_add (h a (Finset.mem_insert_self a s)) ih'
    rw [Finset.sum_insert ha]
    have e : (fun y => ∑ j ∈ insert a s, F j y) = (fun y => F a y + ∑ j ∈ s, F j y) := by
      funext y; rw [Finset.sum_insert ha]
    rw [e]; exact this

private lemma inter_left {S₁ S₂ T₁ T₂ : Finset ℕ} (hd : Disjoint T₁ T₂) (h1 : S₁ ⊆ T₁) (h2 : S₂ ⊆ T₂) :
    (S₁ ∪ S₂) ∩ T₁ = S₁ := by
  ext x; simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, hxT⟩
    · exact hx
    · exact absurd (h2 hx) (Finset.disjoint_left.mp hd hxT)
  · intro hx; exact ⟨Or.inl hx, h1 hx⟩

private lemma inter_right {S₁ S₂ T₁ T₂ : Finset ℕ} (hd : Disjoint T₁ T₂) (h1 : S₁ ⊆ T₁) (h2 : S₂ ⊆ T₂) :
    (S₁ ∪ S₂) ∩ T₂ = S₂ := by
  ext x; simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, hxT⟩
    · exact absurd hxT (Finset.disjoint_left.mp hd (h1 hx))
    · exact hx
  · intro hx; exact ⟨Or.inr hx, h2 hx⟩

private lemma rep_mul {T₁ T₂ : Finset ℕ} (hd : Disjoint T₁ T₂) {D₁ D₂ M₁ M₂ : ℝ}
    {F₁ F₂ : (ℕ → ℝ) → ℝ} (hD₁ : 0 ≤ D₁) (hM₁ : 0 ≤ M₁) (h₁ : Rep T₁ D₁ M₁ F₁)
    (h₂ : Rep T₂ D₂ M₂ F₂) : Rep (T₁ ∪ T₂) (D₁ * D₂) (M₁ * M₂) (fun y => F₁ y * F₂ y) := by
  obtain ⟨c₁, a₁, b₁, e₁⟩ := h₁
  obtain ⟨c₂, a₂, b₂, e₂⟩ := h₂
  refine ⟨fun S => c₁ (S ∩ T₁) * c₂ (S ∩ T₂), ?_, ?_, ?_⟩
  · intro S
    rw [abs_mul]
    exact mul_le_mul (a₁ _) (a₂ _) (abs_nonneg _) hM₁
  · intro S hS hc
    have hc1 : c₁ (S ∩ T₁) ≠ 0 := fun h => hc (by simp [h])
    have hc2 : c₂ (S ∩ T₂) ≠ 0 := fun h => hc (by simp [h])
    have k1 := b₁ _ Finset.inter_subset_right hc1
    have k2 := b₂ _ Finset.inter_subset_right hc2
    have hsplit : S = (S ∩ T₁) ∪ (S ∩ T₂) := by
      rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hS).symm
    have hdisj : Disjoint (S ∩ T₁) (S ∩ T₂) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hd)
    rw [hsplit, Finset.prod_union hdisj]
    have n1 : 0 ≤ ∏ p ∈ S ∩ T₂, (p : ℝ) := Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
    exact mul_le_mul k1 k2 n1 hD₁
  · intro y
    dsimp only
    rw [e₁, e₂]
    unfold ev
    have hprod : ∑ p ∈ T₁.powerset ×ˢ T₂.powerset,
        (c₁ p.1 * ∏ q ∈ p.1, y q) * (c₂ p.2 * ∏ q ∈ p.2, y q) =
        (∑ S ∈ T₁.powerset, c₁ S * ∏ q ∈ S, y q) * (∑ S ∈ T₂.powerset, c₂ S * ∏ q ∈ S, y q) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    rw [← hprod]
    apply Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun S => (S ∩ T₁, S ∩ T₂))
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.mem_powerset]
      exact Finset.union_subset_union hp.1 hp.2
    · intro S hS
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [inter_left hd hp.1 hp.2, inter_right hd hp.1 hp.2]
    · intro S hS
      rw [Finset.mem_powerset] at hS
      simp only
      rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.mpr hS
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      have hdj : Disjoint p.1 p.2 :=
        Finset.disjoint_of_subset_left hp.1 (Finset.disjoint_of_subset_right hp.2 hd)
      simp only
      rw [inter_left hd hp.1 hp.2, inter_right hd hp.1 hp.2, Finset.prod_union hdj]
      ring

private lemma rep_prod (T : Finset ℕ) (blk : ℕ → ℕ) (F : ℕ → (ℕ → ℝ) → ℝ) (Dj M : ℕ → ℝ)
    (hD : ∀ j, 0 ≤ Dj j) (hM : ∀ j, 0 ≤ M j) (s : Finset ℕ)
    (h : ∀ j ∈ s, Rep (T.filter (fun p => blk p = j)) (Dj j) (M j) (F j)) :
    Rep (T.filter (fun p => blk p ∈ s)) (∏ j ∈ s, Dj j) (∏ j ∈ s, M j)
      (fun y => ∏ j ∈ s, F j y) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : T.filter (fun p => blk p ∈ (∅ : Finset ℕ)) = ∅ := by
      ext p; simp
    rw [e]; simpa using rep_one
  | insert a s ha ih =>
    have ih' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have ha' := h a (Finset.mem_insert_self a s)
    have hsplit : T.filter (fun p => blk p ∈ insert a s) =
        T.filter (fun p => blk p = a) ∪ T.filter (fun p => blk p ∈ s) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]; tauto
    have hdisj : Disjoint (T.filter (fun p => blk p = a)) (T.filter (fun p => blk p ∈ s)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact ha (h1 ▸ h2)
    rw [hsplit, Finset.prod_insert ha, Finset.prod_insert ha]
    have e : (fun y => ∏ j ∈ insert a s, F j y) = (fun y => F a y * ∏ j ∈ s, F j y) := by
      funext y; rw [Finset.prod_insert ha]
    rw [e]
    exact rep_mul hdisj (hD a) (hM a) ha' ih'

private lemma rep_bonf (F : Finset ℕ) (m : ℕ) (Bd : ℝ) (hBd : 1 ≤ Bd) (hF : ∀ p ∈ F, (p : ℝ) ≤ Bd) :
    Rep F (Bd ^ m) 1
      (fun y => ∑ S ∈ F.powerset with S.card ≤ m, (-1 : ℝ) ^ S.card * ∏ p ∈ S, y p) := by
  refine ⟨fun S => if S.card ≤ m then (-1 : ℝ) ^ S.card else 0, ?_, ?_, ?_⟩
  · intro S; dsimp only; split_ifs <;> simp
  · intro S hS hc
    have hm : S.card ≤ m := by
      by_contra h; exact hc (if_neg h)
    calc (∏ p ∈ S, (p : ℝ)) ≤ ∏ p ∈ S, Bd :=
          Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) (fun p hp => hF p (hS hp))
      _ = Bd ^ S.card := Finset.prod_const Bd
      _ ≤ Bd ^ m := pow_le_pow_right₀ hBd hm
  · intro y; dsimp only; unfold ev; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro S _; by_cases h : S.card ≤ m <;> simp [h]

/-! ## Summing over `𝒜` -/

private lemma prod_ind (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (a : ℤ) :
    ∏ p ∈ S, (if (p : ℤ) ∣ a then (1 : ℝ) else 0) =
      if ((∏ p ∈ S, p : ℕ) : ℤ) ∣ a then 1 else 0 := by
  rw [Finset.prod_boole]
  have hiff : (∀ p ∈ S, (p : ℤ) ∣ a) ↔ ((∏ p ∈ S, p : ℕ) : ℤ) ∣ a := by
    constructor
    · intro h
      rw [Int.natCast_dvd]
      apply Finset.prod_primes_dvd
      · intro p hp; exact (hS p hp).prime
      · intro p hp; exact Int.natCast_dvd.mp (h p hp)
    · intro h p hp
      exact dvd_trans (by exact_mod_cast Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) h
  by_cases h : ∀ p ∈ S, (p : ℤ) ∣ a
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

private lemma msum_ite (A : Multiset ℤ) (Q : ℤ → Prop) [DecidablePred Q] :
    (A.map (fun a => if Q a then (1 : ℝ) else 0)).sum = ((A.filter Q).card : ℝ) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases h : Q a
    · rw [if_pos h, Multiset.filter_cons_of_pos _ h, Multiset.card_cons]; push_cast; ring
    · rw [if_neg h, Multiset.filter_cons_of_neg _ h]; ring

private lemma sum_over_A (A : Multiset ℤ) (ω : ℕ → ℝ) (X : ℝ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) (c : Finset ℕ → ℝ) :
    (A.map (fun a => ev c T (fun p => if (p : ℤ) ∣ a then 1 else 0))).sum =
      X * ev c T (fun p => ω p / p) + ∑ S ∈ T.powerset, c S * sieveRem A ω X (∏ p ∈ S, p) := by
  unfold ev
  rw [Multiset.sum_map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => hT p (Finset.mem_powerset.mp hS hp)
  have e1 : (fun a : ℤ => c S * ∏ p ∈ S, (if (p : ℤ) ∣ a then (1 : ℝ) else 0)) =
      (fun a : ℤ => c S * (if ((∏ p ∈ S, p : ℕ) : ℤ) ∣ a then 1 else 0)) := by
    funext a; rw [prod_ind S hSp a]
  rw [e1, Multiset.sum_map_mul_left, msum_ite]
  have hm : ((A.filter (fun a => ((∏ p ∈ S, p : ℕ) : ℤ) ∣ a)).card : ℝ) =
      (multCount A (∏ p ∈ S, p) : ℝ) := by
    unfold multCount; congr 2
  rw [hm]
  have hR : (multCount A (∏ p ∈ S, p) : ℝ) =
      omegaSq ω (∏ p ∈ S, p) / ((∏ p ∈ S, p : ℕ) : ℝ) * X + sieveRem A ω X (∏ p ∈ S, p) := by
    unfold sieveRem; ring
  rw [hR]
  unfold omegaSq
  rw [Nat.primeFactors_prod hSp, Nat.cast_prod, ← Finset.prod_div_distrib]
  ring

open Classical in
private lemma rem_bound (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X : ℝ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ∈ P) (D M : ℝ) (c : Finset ℕ → ℝ) (hM : ∀ S, |c S| ≤ M)
    (hD : ∀ S ⊆ T, c S ≠ 0 → (∏ p ∈ S, (p : ℝ)) ≤ D) :
    |∑ S ∈ T.powerset, c S * sieveRem A ω X (∏ p ∈ S, p)| ≤
      M * ∑ d ∈ (Finset.range (⌊D⌋₊ + 1)).filter (fun d => Squarefree d ∧ SupportedOn P d),
        |sieveRem A ω X d| := by
  classical
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ∅)
  calc |∑ S ∈ T.powerset, c S * sieveRem A ω X (∏ p ∈ S, p)|
      ≤ ∑ S ∈ T.powerset, |c S * sieveRem A ω X (∏ p ∈ S, p)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ T.powerset.filter (fun S => c S ≠ 0), |c S * sieveRem A ω X (∏ p ∈ S, p)| := by
        rw [Finset.sum_filter_of_ne]
        intro S _ h hc; apply h; rw [hc, zero_mul, abs_zero]
    _ ≤ ∑ S ∈ T.powerset.filter (fun S => c S ≠ 0), M * |sieveRem A ω X (∏ p ∈ S, p)| := by
        apply Finset.sum_le_sum; intro S _
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM S) (abs_nonneg _)
    _ = M * ∑ d ∈ (T.powerset.filter (fun S => c S ≠ 0)).image (fun S => ∏ p ∈ S, p),
          |sieveRem A ω X d| := by
        rw [← Finset.mul_sum, Finset.sum_image]
        intro S₁ h₁ S₂ h₂ he
        simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at h₁ h₂
        have p1 : ∀ p ∈ S₁, p.Prime := fun p hp => (hT p (h₁.1 hp)).1
        have p2 : ∀ p ∈ S₂, p.Prime := fun p hp => (hT p (h₂.1 hp)).1
        rw [← Nat.primeFactors_prod p1, ← Nat.primeFactors_prod p2]
        exact congrArg Nat.primeFactors he
    _ ≤ M * ∑ d ∈ (Finset.range (⌊D⌋₊ + 1)).filter (fun d => Squarefree d ∧ SupportedOn P d),
          |sieveRem A ω X d| := by
        apply mul_le_mul_of_nonneg_left _ hM0
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          rw [Finset.mem_image] at hd
          obtain ⟨S, hS, rfl⟩ := hd
          rw [Finset.mem_filter, Finset.mem_powerset] at hS
          have pS : ∀ p ∈ S, p.Prime := fun p hp => (hT p (hS.1 hp)).1
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, ?_, ?_⟩
          · have h1 := hD S hS.1 hS.2
            rw [← Nat.cast_prod] at h1
            have := Nat.le_floor h1
            omega
          · refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
            · intro p hp q hq hpq
              simp only [Function.onFun, id]
              rw [← Nat.coprime_iff_isRelPrime]
              exact (Nat.coprime_primes (pS p hp) (pS q hq)).mpr hpq
            · intro p hp; exact (pS p hp).squarefree
          · intro p hp
            rw [Nat.primeFactors_prod pS] at hp
            exact (hT p (hS.1 hp)).2
        · intro d _ _; exact abs_nonneg _

/-! ## The pointwise lower bound -/

private lemma prod_lower (s : Finset ℕ) (x a b : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (ha : ∀ i ∈ s, a i ≤ x i) (hb : ∀ i ∈ s, x i ≤ b i) :
    ∏ i ∈ s, b i - ∑ j ∈ s, (b j - a j) * ∏ i ∈ s.erase j, b i ≤ ∏ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h0' : ∀ i ∈ s, 0 ≤ x i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ha' : ∀ i ∈ s, a i ≤ x i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, x i ≤ b i := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have IH := ih h0' ha' hb'
    have hP0 : 0 ≤ ∏ i ∈ s, x i := Finset.prod_nonneg h0'
    have hPQ : ∏ i ∈ s, x i ≤ ∏ i ∈ s, b i := Finset.prod_le_prod h0' hb'
    have hE0 : 0 ≤ ∑ j ∈ s, (b j - a j) * ∏ i ∈ s.erase j, b i := by
      apply Finset.sum_nonneg; intro j hj
      apply mul_nonneg (by linarith [ha' j hj, hb' j hj])
      apply Finset.prod_nonneg; intro i hi
      have hi' := Finset.mem_of_mem_erase hi
      exact le_trans (h0' i hi') (hb' i hi')
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk, Finset.erase_insert hk]
    have hsum : ∑ j ∈ s, (b j - a j) * ∏ i ∈ (insert k s).erase j, b i =
        b k * ∑ j ∈ s, (b j - a j) * ∏ i ∈ s.erase j, b i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      rw [Finset.erase_insert_of_ne (Ne.symm hjk),
        Finset.prod_insert (fun h => hk (Finset.mem_of_mem_erase h))]
      ring
    rw [hsum]
    set Q := ∏ i ∈ s, b i
    set E := ∑ j ∈ s, (b j - a j) * ∏ i ∈ s.erase j, b i
    set Pp := ∏ i ∈ s, x i
    have hxk := h0 k (Finset.mem_insert_self k s)
    have hak := ha k (Finset.mem_insert_self k s)
    have hbk := hb k (Finset.mem_insert_self k s)
    have s1 : a k * Pp ≤ x k * Pp := mul_le_mul_of_nonneg_right hak hP0
    have s4 : 0 ≤ b k * E := mul_nonneg (le_trans hxk hbk) hE0
    by_cases hak0 : 0 ≤ a k
    · have s2 : a k * (Q - E) ≤ a k * Pp := mul_le_mul_of_nonneg_left IH hak0
      have s3 : a k * E ≤ b k * E := mul_le_mul_of_nonneg_right (le_trans hak hbk) hE0
      nlinarith [s1, s2, s3]
    · push_neg at hak0
      have s2 : a k * Q ≤ a k * Pp := mul_le_mul_of_nonpos_left hPQ hak0.le
      nlinarith [s1, s2, s4]

end P245eComb

open P245eComb in
open Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_comb (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X z : ℝ) (T : Finset ℕ)
    (blk : ℕ → ℕ) (J : ℕ) (mm : ℕ → ℕ) (Bd : ℕ → ℝ)
    (hT : ∀ p : ℕ, p ∈ T ↔ p.Prime ∧ p ∈ P ∧ (p : ℝ) < z)
    (hJ : ∀ p ∈ T, blk p < J) (hmm : ∀ j, Even (mm j) ∧ 0 < mm j) (hBd : ∀ j, 1 ≤ Bd j)
    (hpB : ∀ p ∈ T, (p : ℝ) ≤ Bd (blk p)) :
    let B : ℕ → ℝ := fun j => ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ mm j,
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, ω p / p
    let B' : ℕ → ℝ := fun j => ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ mm j - 1,
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, ω p / p
    let Rs : ℝ := ∑ d ∈ (Finset.range (⌊∏ j ∈ Finset.range J, Bd j ^ mm j⌋₊ + 1)).filter
      (fun d => Squarefree d ∧ SupportedOn P d), |sieveRem A ω X d|
    (siftedCount A P z : ℝ) ≤ X * ∏ j ∈ Finset.range J, B j + Rs ∧
      X * (∏ j ∈ Finset.range J, B j -
          ∑ j ∈ Finset.range J, (B j - B' j) * ∏ i ∈ (Finset.range J).erase j, B i) -
        (2 * (J : ℝ) + 1) * Rs ≤ (siftedCount A P z : ℝ) := by
  intro B B' Rs
  have hTp : ∀ p ∈ T, p.Prime ∧ p ∈ P := fun p hp => ⟨((hT p).mp hp).1, ((hT p).mp hp).2.1⟩
  have hTpr : ∀ p ∈ T, p.Prime := fun p hp => (hTp p hp).1
  -- the block functions
  let bf : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun j n y =>
    ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ n, (-1 : ℝ) ^ S.card * ∏ p ∈ S, y p
  set x : ℕ → ℝ := fun p => ω p / p with hx
  have hB : ∀ j, B j = bf j (mm j) x := fun j => rfl
  have hB' : ∀ j, B' j = bf j (mm j - 1) x := fun j => rfl
  set D : ℝ := ∏ j ∈ Finset.range J, Bd j ^ mm j with hDdef
  have hTfull : T.filter (fun p => blk p ∈ Finset.range J) = T := by
    apply Finset.filter_true_of_mem; intro p hp; exact Finset.mem_range.mpr (hJ p hp)
  have hBlk : ∀ j, ∀ p ∈ T.filter (fun p => blk p = j), (p : ℝ) ≤ Bd j := by
    intro j p hp
    rw [Finset.mem_filter] at hp
    have := hpB p hp.1; rwa [hp.2] at this
  have hDj : ∀ j, 0 ≤ Bd j ^ mm j := fun j => pow_nonneg (le_trans zero_le_one (hBd j)) _
  -- representation of the upper weight
  have RU : Rep T D 1 (fun y => ∏ j ∈ Finset.range J, bf j (mm j) y) := by
    have h := rep_prod T blk (fun j => bf j (mm j)) (fun j => Bd j ^ mm j) (fun _ => 1) hDj
      (fun _ => zero_le_one) (Finset.range J)
      (fun j _ => rep_bonf _ (mm j) (Bd j) (hBd j) (hBlk j))
    rw [hTfull, Finset.prod_const_one] at h
    exact h
  -- representation of the lower weight
  have Rdiff : ∀ j, Rep (T.filter (fun p => blk p = j)) (Bd j ^ mm j) 2
      (fun y => bf j (mm j) y - bf j (mm j - 1) y) := by
    intro j
    have r1 := rep_bonf _ (mm j) (Bd j) (hBd j) (hBlk j)
    have r2 := rep_mono (rep_bonf _ (mm j - 1) (Bd j) (hBd j) (hBlk j))
      (pow_le_pow_right₀ (hBd j) (Nat.sub_le _ _)) le_rfl
    have := rep_sub r1 r2
    norm_num at this
    exact this
  have Rterm : ∀ j ∈ Finset.range J, Rep T D 2
      (fun y => (bf j (mm j) y - bf j (mm j - 1) y) * ∏ i ∈ (Finset.range J).erase j, bf i (mm i) y) := by
    intro j hj
    let F : ℕ → (ℕ → ℝ) → ℝ := fun i => if i = j then (fun y => bf i (mm i) y - bf i (mm i - 1) y)
      else bf i (mm i)
    let M : ℕ → ℝ := fun i => if i = j then 2 else 1
    have h := rep_prod T blk F (fun i => Bd i ^ mm i) M hDj
      (fun i => by simp only [M]; split_ifs <;> norm_num) (Finset.range J)
      (fun i _ => by
        simp only [F, M]
        split_ifs with hij
        · subst hij; exact Rdiff i
        · exact rep_bonf _ (mm i) (Bd i) (hBd i) (hBlk i))
    rw [hTfull] at h
    have hM2 : ∏ i ∈ Finset.range J, M i = 2 := by
      rw [← Finset.mul_prod_erase _ _ hj]
      have : ∏ i ∈ (Finset.range J).erase j, M i = 1 := by
        apply Finset.prod_eq_one; intro i hi
        simp only [M]; rw [if_neg (Finset.ne_of_mem_erase hi)]
      rw [this]; simp [M]
    rw [hM2] at h
    have e : (fun y => ∏ i ∈ Finset.range J, F i y) =
        (fun y => (bf j (mm j) y - bf j (mm j - 1) y) *
          ∏ i ∈ (Finset.range J).erase j, bf i (mm i) y) := by
      funext y
      rw [← Finset.mul_prod_erase _ _ hj]
      congr 1
      · simp [F]
      · apply Finset.prod_congr rfl; intro i hi
        simp only [F]; rw [if_neg (Finset.ne_of_mem_erase hi)]
    rw [e] at h; exact h
  have RL : Rep T D (1 + 2 * J) (fun y => ∏ j ∈ Finset.range J, bf j (mm j) y -
      ∑ j ∈ Finset.range J, (bf j (mm j) y - bf j (mm j - 1) y) *
        ∏ i ∈ (Finset.range J).erase j, bf i (mm i) y) := by
    have hs := rep_finset_sum (T := T) (D := D) _ (fun _ => (2 : ℝ)) (Finset.range J) Rterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have := rep_sub RU hs
    convert this using 2; ring
  -- pointwise facts
  set ya : ℤ → ℕ → ℝ := fun a p => if (p : ℤ) ∣ a then 1 else 0 with hya
  have hy01 : ∀ a : ℤ, ∀ p, 0 ≤ ya a p ∧ ya a p ≤ 1 := by
    intro a p; simp only [hya]; split_ifs <;> norm_num
  have hxj0 : ∀ a : ℤ, ∀ j, 0 ≤ ∏ p ∈ T.filter (fun p => blk p = j), (1 - ya a p) := by
    intro a j; apply Finset.prod_nonneg; intro p _; linarith [(hy01 a p).2]
  have hup : ∀ a : ℤ, ∀ j, ∏ p ∈ T.filter (fun p => blk p = j), (1 - ya a p) ≤ bf j (mm j) (ya a) := by
    intro a j
    have h := (L2MinusVanishing.p245e_fl_bonf (T.filter (fun p => blk p = j)) (mm j) (ya a)
      (fun p _ => hy01 a p)).1
    rw [(hmm j).1.neg_one_pow, one_mul] at h
    linarith
  have hlo : ∀ a : ℤ, ∀ j, bf j (mm j - 1) (ya a) ≤ ∏ p ∈ T.filter (fun p => blk p = j), (1 - ya a p) := by
    intro a j
    have h := (L2MinusVanishing.p245e_fl_bonf (T.filter (fun p => blk p = j)) (mm j - 1) (ya a)
      (fun p _ => hy01 a p)).1
    have hodd : Odd (mm j - 1) := by
      obtain ⟨r, hr⟩ := (hmm j).1
      have := (hmm j).2
      exact ⟨r - 1, by omega⟩
    rw [hodd.neg_one_pow] at h
    linarith
  have hind : ∀ a : ℤ, ∏ p ∈ T, (1 - ya a p) =
      ∏ j ∈ Finset.range J, ∏ p ∈ T.filter (fun p => blk p = j), (1 - ya a p) := by
    intro a
    exact (Finset.prod_fiberwise_of_maps_to (fun p hp => Finset.mem_range.mpr (hJ p hp)) _).symm
  -- the sifted count as a sum over 𝒜
  have hsift : (siftedCount A P z : ℝ) = (A.map (fun a => ∏ p ∈ T, (1 - ya a p))).sum := by
    have e : (fun a => ∏ p ∈ T, (1 - ya a p)) = (fun a => if (∀ p : ℕ, p.Prime → p ∈ P →
        (p : ℝ) < z → ¬ (p : ℤ) ∣ a) then (1 : ℝ) else 0) := by
      funext a
      have e2 : ∏ p ∈ T, (1 - ya a p) = ∏ p ∈ T, (if ¬ (p : ℤ) ∣ a then (1 : ℝ) else 0) := by
        apply Finset.prod_congr rfl; intro p _; simp only [hya]; split_ifs <;> norm_num
      rw [e2, Finset.prod_boole]
      have hiff : (∀ p ∈ T, ¬ (p : ℤ) ∣ a) ↔
          (∀ p : ℕ, p.Prime → p ∈ P → (p : ℝ) < z → ¬ (p : ℤ) ∣ a) := by
        constructor
        · intro h p hp hP hz; exact h p ((hT p).mpr ⟨hp, hP, hz⟩)
        · intro h p hp; have := (hT p).mp hp; exact h p this.1 this.2.1 this.2.2
      by_cases h : ∀ p ∈ T, ¬ (p : ℤ) ∣ a
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    rw [e, msum_ite]
    unfold siftedCount; rfl
  obtain ⟨cU, aU, bU, eU⟩ := RU
  obtain ⟨cL, aL, bL, eL⟩ := RL
  have hRU := rem_bound A P ω X T hTp D 1 cU aU bU
  have hRL := rem_bound A P ω X T hTp D (1 + 2 * J) cL aL bL
  have hRs : (∑ d ∈ (Finset.range (⌊D⌋₊ + 1)).filter (fun d => Squarefree d ∧ SupportedOn P d),
      |sieveRem A ω X d|) = Rs := rfl
  rw [hRs] at hRU hRL
  have sU := sum_over_A A ω X T hTpr cU
  have sL := sum_over_A A ω X T hTpr cL
  constructor
  · -- upper bound
    have h1 : (A.map (fun a => ∏ p ∈ T, (1 - ya a p))).sum ≤
        (A.map (fun a => ev cU T (fun p => if (p : ℤ) ∣ a then 1 else 0))).sum := by
      apply Multiset.sum_map_le_sum_map
      intro a _
      rw [← eU, hind]
      exact Finset.prod_le_prod (fun j _ => hxj0 a j) (fun j _ => hup a j)
    rw [hsift]
    refine h1.trans ?_
    rw [sU, ← eU]
    have : ∏ j ∈ Finset.range J, bf j (mm j) x = ∏ j ∈ Finset.range J, B j := rfl
    rw [this]
    have h2 := (le_abs_self _).trans hRU
    rw [one_mul] at h2
    linarith
  · -- lower bound
    have h1 : (A.map (fun a => ev cL T (fun p => if (p : ℤ) ∣ a then 1 else 0))).sum ≤
        (A.map (fun a => ∏ p ∈ T, (1 - ya a p))).sum := by
      apply Multiset.sum_map_le_sum_map
      intro a _
      rw [← eL, hind]
      exact prod_lower _ _ _ _ (fun j _ => hxj0 a j) (fun j _ => hlo a j) (fun j _ => hup a j)
    rw [hsift]
    refine le_trans ?_ h1
    rw [sL, ← eL]
    have : (∏ j ∈ Finset.range J, bf j (mm j) x - ∑ j ∈ Finset.range J,
        (bf j (mm j) x - bf j (mm j - 1) x) * ∏ i ∈ (Finset.range J).erase j, bf i (mm i) x) =
        ∏ j ∈ Finset.range J, B j -
          ∑ j ∈ Finset.range J, (B j - B' j) * ∏ i ∈ (Finset.range J).erase j, B i := rfl
    rw [this]
    have h2 := neg_abs_le (∑ S ∈ T.powerset, cL S * sieveRem A ω X (∏ p ∈ S, p))
    have h3 : (1 + 2 * (J : ℝ)) * Rs = (2 * (J : ℝ) + 1) * Rs := by ring
    linarith [hRL]
