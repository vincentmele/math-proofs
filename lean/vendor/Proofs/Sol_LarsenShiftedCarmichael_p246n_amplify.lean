/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_amplify`, Prove2Me theorem c77ca09e-4e4e-59f0-9165-179acd4906e4
  https://prove2.me/theorems/c77ca09e-4e4e-59f0-9165-179acd4906e4
Submission 0e62b871-5d29-433f-a594-f0f31b519813 by vincentmele,
  submitted 2026-12-30 04:51 UTC, accepted 2026-12-30 04:54 UTC.
Statement by vincentmele, published 2026-12-30 04:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_amplify`;
  13 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! Amplification: products of `n` families of concentrated local characters with pairwise disjoint supports.
There are at least `(|𝒴|/2)^n` ordered `n`-tuples with disjoint supports (greedy choice), a product determines its
tuple up to the assignment of its `≤ nw` support primes to the `n` factors, and a product of concentrated families is
concentrated. -/

namespace LarsenShiftedCarmichael.P246nAM

open Finset

/-- Families of local characters. -/
private abbrev Fam := (ℓ : ℕ) → DirichletCharacter ℂ ℓ

open Classical in
/-- Ordered `m`-tuples from `𝒴` with pairwise disjoint supports. -/
private noncomputable def am_tup (S : Fam → Finset ℕ) (𝒴 : Finset Fam) (m : ℕ) : Finset (Fin m → Fam) :=
  (Fintype.piFinset fun _ : Fin m => 𝒴).filter
    (fun t => ∀ i j, i ≠ j → Disjoint (S (t i)) (S (t j)))

private lemma am_mem_tup {S : Fam → Finset ℕ} {𝒴 : Finset Fam} {m : ℕ} {t : Fin m → Fam} :
    t ∈ am_tup S 𝒴 m ↔ (∀ i, t i ∈ 𝒴) ∧ ∀ i j, i ≠ j → Disjoint (S (t i)) (S (t j)) := by
  classical
  unfold am_tup
  rw [Finset.mem_filter, Fintype.mem_piFinset]

private lemma am_block (n w : ℕ) (S : Fam → Finset ℕ) (𝒴 : Finset Fam)
    (hcross : ∀ ℓ : ℕ, 2 * n * w * (𝒴.filter fun ψ => ℓ ∈ S ψ).card ≤ 𝒴.card)
    (y : Fam) (hy : (S y).card ≤ w) :
    2 * n * ∑ ℓ ∈ S y, (𝒴.filter fun ψ => ℓ ∈ S ψ).card ≤ 𝒴.card := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    have : S y = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hy)
    simp [this]
  · have h1 : w * (2 * n * ∑ ℓ ∈ S y, (𝒴.filter fun ψ => ℓ ∈ S ψ).card) ≤ w * 𝒴.card := by
      calc w * (2 * n * ∑ ℓ ∈ S y, (𝒴.filter fun ψ => ℓ ∈ S ψ).card)
          = ∑ ℓ ∈ S y, 2 * n * w * (𝒴.filter fun ψ => ℓ ∈ S ψ).card := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ℓ _
            ring
        _ ≤ ∑ ℓ ∈ S y, 𝒴.card := Finset.sum_le_sum fun ℓ _ => hcross ℓ
        _ = (S y).card * 𝒴.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ w * 𝒴.card := Nat.mul_le_mul_right _ hy
    exact Nat.le_of_mul_le_mul_left h1 hw

open Classical in
private lemma am_good (n w m : ℕ) (hn : 0 < n) (hmn : m ≤ n) (S : Fam → Finset ℕ) (𝒴 : Finset Fam)
    (hcross : ∀ ℓ : ℕ, 2 * n * w * (𝒴.filter fun ψ => ℓ ∈ S ψ).card ≤ 𝒴.card)
    (hw : ∀ y ∈ 𝒴, (S y).card ≤ w) (t : Fin m → Fam) (ht : ∀ i, t i ∈ 𝒴) :
    𝒴.card ≤ 2 * (𝒴.filter (fun y => ∀ j, Disjoint (S (t j)) (S y))).card := by
  set U := Finset.univ.biUnion (fun j => (S (t j)).biUnion (fun ℓ => 𝒴.filter fun ψ => ℓ ∈ S ψ)) with hU
  have hsub : 𝒴 ⊆ (𝒴.filter (fun y => ∀ j, Disjoint (S (t j)) (S y))) ∪ U := by
    intro y hy
    rw [Finset.mem_union, Finset.mem_filter]
    by_cases hd : ∀ j, Disjoint (S (t j)) (S y)
    · exact Or.inl ⟨hy, hd⟩
    · right
      push_neg at hd
      obtain ⟨j, hj⟩ := hd
      rw [Finset.not_disjoint_iff] at hj
      obtain ⟨ℓ, hℓ1, hℓ2⟩ := hj
      rw [hU]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨j, ℓ, hℓ1, hy, hℓ2⟩
  have hUcard : 2 * n * U.card ≤ m * 𝒴.card := by
    have h2 : U.card ≤ ∑ j, ∑ ℓ ∈ S (t j), (𝒴.filter fun ψ => ℓ ∈ S ψ).card := by
      refine Finset.card_biUnion_le.trans ?_
      exact Finset.sum_le_sum fun j _ => Finset.card_biUnion_le
    have h3 : 2 * n * ∑ j : Fin m, ∑ ℓ ∈ S (t j), (𝒴.filter fun ψ => ℓ ∈ S ψ).card ≤ m * 𝒴.card := by
      rw [Finset.mul_sum]
      calc ∑ j : Fin m, 2 * n * ∑ ℓ ∈ S (t j), (𝒴.filter fun ψ => ℓ ∈ S ψ).card
          ≤ ∑ _j : Fin m, 𝒴.card :=
            Finset.sum_le_sum fun j _ => am_block n w S 𝒴 hcross (t j) (hw _ (ht j))
        _ = m * 𝒴.card := by simp
    exact (Nat.mul_le_mul_left _ h2).trans h3
  have h4 : 2 * U.card ≤ 𝒴.card := by
    have : n * (2 * U.card) ≤ n * 𝒴.card := by
      calc n * (2 * U.card) = 2 * n * U.card := by ring
        _ ≤ m * 𝒴.card := hUcard
        _ ≤ n * 𝒴.card := Nat.mul_le_mul_right _ hmn
    exact Nat.le_of_mul_le_mul_left this hn
  have h5 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private lemma am_snoc_mem {S : Fam → Finset ℕ} {𝒴 : Finset Fam} {m : ℕ} {t : Fin m → Fam}
    (ht : t ∈ am_tup S 𝒴 m) {y : Fam} (hy : y ∈ 𝒴) (hd : ∀ j, Disjoint (S (t j)) (S y)) :
    Fin.snoc (α := fun _ => Fam) t y ∈ am_tup S 𝒴 (m + 1) := by
  obtain ⟨ht1, ht2⟩ := am_mem_tup.mp ht
  rw [am_mem_tup]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      exact hy
    · rw [Fin.snoc_castSucc]
      exact ht1 i
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hd j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact hd i
      | cast j =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ht2 i j (fun h => hij (by rw [h]))

private lemma am_count (n w : ℕ) (hn : 0 < n) (S : Fam → Finset ℕ) (𝒴 : Finset Fam)
    (hcross : ∀ ℓ : ℕ, 2 * n * w * (𝒴.filter fun ψ => ℓ ∈ S ψ).card ≤ 𝒴.card)
    (hw : ∀ y ∈ 𝒴, (S y).card ≤ w) :
    ∀ m, m ≤ n → ((𝒴.card : ℝ) / 2) ^ m ≤ (am_tup S 𝒴 m).card := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    rw [pow_zero]
    have h0 : (fun i : Fin 0 => i.elim0) ∈ am_tup S 𝒴 0 :=
      am_mem_tup.mpr ⟨fun i => i.elim0, fun i => i.elim0⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_, h0⟩
  | succ m ih =>
    intro hm
    have ih' := ih (Nat.le_of_succ_le hm)
    have hmaps : ((am_tup S 𝒴 (m + 1) : Finset (Fin (m + 1) → Fam)) : Set (Fin (m + 1) → Fam)).MapsTo
        (fun u => Fin.init u) (am_tup S 𝒴 m) := by
      intro u hu
      rw [Finset.mem_coe, am_mem_tup] at hu ⊢
      exact ⟨fun i => hu.1 _, fun i j hij => hu.2 _ _ (fun h => hij (Fin.castSucc_injective _ h))⟩
    have hfib : ∀ t ∈ am_tup S 𝒴 m, (𝒴.filter (fun y => ∀ j, Disjoint (S (t j)) (S y))).card ≤
        ((am_tup S 𝒴 (m + 1)).filter (fun u => Fin.init u = t)).card := by
      intro t ht
      apply Finset.card_le_card_of_injOn (fun y => Fin.snoc (α := fun _ => Fam) t y)
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_filter] at hy
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨am_snoc_mem ht hy.1 hy.2, Fin.init_snoc _ _⟩
      · intro y _ y' _ h
        have := congrFun h (Fin.last m)
        simpa only [Fin.snoc_last] using this
    have hcard := Finset.card_eq_sum_card_fiberwise hmaps
    calc ((𝒴.card : ℝ) / 2) ^ (m + 1) = ((𝒴.card : ℝ) / 2) ^ m * ((𝒴.card : ℝ) / 2) := pow_succ _ _
      _ ≤ (am_tup S 𝒴 m).card * ((𝒴.card : ℝ) / 2) := by gcongr
      _ = ∑ _t ∈ am_tup S 𝒴 m, ((𝒴.card : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ am_tup S 𝒴 m, (((am_tup S 𝒴 (m + 1)).filter (fun u => Fin.init u = t)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          have h1 := am_good n w m hn (Nat.le_of_succ_le hm) S 𝒴 hcross hw t (am_mem_tup.mp ht).1
          have h2 := hfib t ht
          have : (𝒴.card : ℝ) ≤ 2 * ((am_tup S 𝒴 (m + 1)).filter (fun u => Fin.init u = t)).card := by
            exact_mod_cast h1.trans (by omega)
          linarith
      _ = (am_tup S 𝒴 (m + 1)).card := by rw [hcard]; push_cast; rfl

private lemma am_prod_single {S : Fam → Finset ℕ} {𝒴 : Finset Fam} {n : ℕ}
    (hoff : ∀ y ∈ 𝒴, ∀ ℓ ∉ S y, y ℓ = 1) {t : Fin n → Fam} (ht : t ∈ am_tup S 𝒴 n)
    (i : Fin n) (ℓ : ℕ) (hℓ : ℓ ∈ S (t i)) : (∏ j, t j) ℓ = t i ℓ := by
  rw [Finset.prod_apply]
  apply Finset.prod_eq_single i
  · intro j _ hji
    have hd := (am_mem_tup.mp ht).2 i j (Ne.symm hji)
    exact hoff _ ((am_mem_tup.mp ht).1 j) ℓ (Finset.disjoint_left.mp hd hℓ)
  · intro h
    exact absurd (Finset.mem_univ i) h

private lemma am_prod_none {S : Fam → Finset ℕ} {𝒴 : Finset Fam} {n : ℕ}
    (hoff : ∀ y ∈ 𝒴, ∀ ℓ ∉ S y, y ℓ = 1) {t : Fin n → Fam} (ht : t ∈ am_tup S 𝒴 n)
    (ℓ : ℕ) (hℓ : ∀ i, ℓ ∉ S (t i)) : (∏ j, t j) ℓ = 1 := by
  rw [Finset.prod_apply]
  exact Finset.prod_eq_one fun j _ => hoff _ ((am_mem_tup.mp ht).1 j) ℓ (hℓ j)

private lemma am_supp_iff {S : Fam → Finset ℕ} {𝒴 : Finset Fam} {n : ℕ}
    (hon : ∀ y ∈ 𝒴, ∀ ℓ ∈ S y, y ℓ ≠ 1) (hoff : ∀ y ∈ 𝒴, ∀ ℓ ∉ S y, y ℓ = 1)
    {t : Fin n → Fam} (ht : t ∈ am_tup S 𝒴 n) (ℓ : ℕ) :
    (∃ i, ℓ ∈ S (t i)) ↔ (∏ j, t j) ℓ ≠ 1 := by
  constructor
  · rintro ⟨i, hi⟩
    rw [am_prod_single hoff ht i ℓ hi]
    exact hon _ ((am_mem_tup.mp ht).1 i) ℓ hi
  · intro h
    by_contra hne
    push_neg at hne
    exact h (am_prod_none hoff ht ℓ hne)

open Classical in
private lemma am_fibre (n w : ℕ) (hn : 0 < n) (S : Fam → Finset ℕ) (𝒴 : Finset Fam)
    (hon : ∀ y ∈ 𝒴, ∀ ℓ ∈ S y, y ℓ ≠ 1) (hoff : ∀ y ∈ 𝒴, ∀ ℓ ∉ S y, y ℓ = 1)
    (hw : ∀ y ∈ 𝒴, (S y).card ≤ w) (Ψ : Fam) :
    ((am_tup S 𝒴 n).filter (fun t : Fin n → Fam => ∏ i, t i = Ψ)).card ≤ n ^ (n * w) := by
  classical
  set F := (am_tup S 𝒴 n).filter (fun t : Fin n → Fam => ∏ i, t i = Ψ) with hF
  rcases F.eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  have hFm : ∀ t ∈ F, t ∈ am_tup S 𝒴 n ∧ ∏ i, t i = Ψ := fun t ht => Finset.mem_filter.mp ht
  set T := Finset.univ.biUnion (fun i => S (t₀ i)) with hT
  have key : ∀ t ∈ F, ∀ ℓ, (∃ i, ℓ ∈ S (t i)) ↔ Ψ ℓ ≠ 1 := by
    intro t ht ℓ
    rw [← (hFm t ht).2]
    exact am_supp_iff hon hoff (hFm t ht).1 ℓ
  have hTiff : ∀ t ∈ F, ∀ ℓ, ℓ ∈ T ↔ ∃ i, ℓ ∈ S (t i) := by
    intro t ht ℓ
    rw [key t ht, ← key t₀ ht₀, hT]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  let σ : (Fin n → Fam) → (T → Fin n) := fun t ℓ =>
    if h : ∃ i, (ℓ : ℕ) ∈ S (t i) then h.choose else ⟨0, hn⟩
  have hσ : ∀ t ∈ F, ∀ i (ℓ : T), (ℓ : ℕ) ∈ S (t i) → σ t ℓ = i := by
    intro t ht i ℓ hℓ
    have hex : ∃ i, (ℓ : ℕ) ∈ S (t i) := ⟨i, hℓ⟩
    simp only [σ, dif_pos hex]
    by_contra hne
    have hdis := (am_mem_tup.mp (hFm t ht).1).2 _ _ hne
    exact Finset.disjoint_left.mp hdis hex.choose_spec hℓ
  have hσ' : ∀ t ∈ F, ∀ (ℓ : T), (ℓ : ℕ) ∈ S (t (σ t ℓ)) := by
    intro t ht ℓ
    have hex : ∃ i, (ℓ : ℕ) ∈ S (t i) := (hTiff t ht ℓ).mp ℓ.2
    simp only [σ, dif_pos hex]
    exact hex.choose_spec
  have hinj : Set.InjOn σ (F : Set (Fin n → Fam)) := by
    intro t ht t' ht' h
    rw [Finset.mem_coe] at ht ht'
    have hS : ∀ i ℓ, ℓ ∈ S (t i) → ℓ ∈ S (t' i) := by
      intro i ℓ hℓ
      have hℓT : ℓ ∈ T := (hTiff t ht ℓ).mpr ⟨i, hℓ⟩
      have h1 := hσ t ht i ⟨ℓ, hℓT⟩ hℓ
      have h2 := hσ' t' ht' ⟨ℓ, hℓT⟩
      rw [← congrFun h ⟨ℓ, hℓT⟩, h1] at h2
      exact h2
    have hS' : ∀ i ℓ, ℓ ∈ S (t' i) → ℓ ∈ S (t i) := by
      intro i ℓ hℓ
      have hℓT : ℓ ∈ T := (hTiff t' ht' ℓ).mpr ⟨i, hℓ⟩
      have h1 := hσ t' ht' i ⟨ℓ, hℓT⟩ hℓ
      have h2 := hσ' t ht ⟨ℓ, hℓT⟩
      rw [congrFun h ⟨ℓ, hℓT⟩, h1] at h2
      exact h2
    funext i ℓ
    by_cases hℓ : ℓ ∈ S (t i)
    · have e1 := am_prod_single hoff (hFm t ht).1 i ℓ hℓ
      have e2 := am_prod_single hoff (hFm t' ht').1 i ℓ (hS i ℓ hℓ)
      rw [(hFm t ht).2] at e1
      rw [(hFm t' ht').2] at e2
      rw [← e1, ← e2]
    · have hℓ' : ℓ ∉ S (t' i) := fun h' => hℓ (hS' i ℓ h')
      rw [hoff _ ((am_mem_tup.mp (hFm t ht).1).1 i) ℓ hℓ,
        hoff _ ((am_mem_tup.mp (hFm t' ht').1).1 i) ℓ hℓ']
  have hTcard : T.card ≤ n * w := by
    calc T.card ≤ ∑ i, (S (t₀ i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, w := Finset.sum_le_sum fun i _ =>
          hw _ ((am_mem_tup.mp (hFm t₀ ht₀).1).1 i)
      _ = n * w := by simp
  calc F.card ≤ (Finset.univ : Finset (T → Fin n)).card :=
        Finset.card_le_card_of_injOn σ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = n ^ T.card := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    _ ≤ n ^ (n * w) := Nat.pow_le_pow_right hn hTcard

private lemma am_norm_one (ℓ p : ℕ) (hℓ : ℓ.Prime) (hp : ¬ ℓ ∣ p) (χ : DirichletCharacter ℂ ℓ) :
    ‖χ (p : ZMod ℓ)‖ = 1 := by
  have hu : IsUnit (p : ZMod ℓ) :=
    (ZMod.isUnit_iff_coprime p ℓ).mpr ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hp).symm
  have := χ.unit_norm_eq_one hu.unit
  rwa [IsUnit.unit_spec] at this

open Classical in
private lemma am_conc (n : ℕ) (hn : 0 < n) (D : ℝ) (hnD : 4 * (n : ℝ) ≤ D) (P : Finset ℕ)
    (e : Fin n → ℕ → ℂ) (he : ∀ i, ∀ p ∈ P, ‖e i p‖ = 1)
    (hz : ∀ i, ∃ z : ℂ, D * ((P.filter fun p => e i p ≠ z).card : ℝ) < P.card) :
    (P.card : ℝ) ≤ 2 * ‖∑ p ∈ P, ∏ i, e i p‖ := by
  rcases P.eq_empty_or_nonempty with hP | hP
  · simp [hP]
  choose z hz using hz
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP1 : (1 : ℝ) ≤ P.card := by exact_mod_cast Finset.card_pos.mpr hP
  have hE : ∀ i, 4 * n * ((P.filter fun p => e i p ≠ z i).card : ℝ) < P.card := by
    intro i
    have h := hz i
    have : 4 * n * ((P.filter fun p => e i p ≠ z i).card : ℝ) ≤
        D * ((P.filter fun p => e i p ≠ z i).card : ℝ) := mul_le_mul_of_nonneg_right hnD (by positivity)
    linarith
  have hzn : ∀ i, ‖z i‖ = 1 := by
    intro i
    by_contra hne
    have hall : P.filter (fun p => e i p ≠ z i) = P := by
      apply Finset.filter_true_of_mem
      intro p hp heq
      exact hne (heq ▸ he i p hp)
    have h := hE i
    rw [hall] at h
    have h4 : 4 * (P.card : ℝ) ≤ 4 * n * P.card :=
      mul_le_mul_of_nonneg_right (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]) (by positivity)
    linarith
  set Z₀ := ∏ i, z i with hZ₀def
  have hZ₀ : ‖Z₀‖ = 1 := by
    rw [hZ₀def, norm_prod]
    exact Finset.prod_eq_one fun i _ => hzn i
  set E := Finset.univ.biUnion (fun i => P.filter fun p => e i p ≠ z i) with hEdef
  have hEP : E ⊆ P := by
    intro p hp
    rw [hEdef, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hi⟩ := hp
    exact (Finset.mem_filter.mp hi).1
  have hEcard : 4 * (E.card : ℝ) < P.card := by
    have h1 : (E.card : ℝ) ≤ ∑ i, ((P.filter fun p => e i p ≠ z i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ i, 4 * n * ((P.filter fun p => e i p ≠ z i).card : ℝ) < ∑ _i : Fin n, (P.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ => hE i
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    nlinarith
  have hout : ∀ p ∈ P, p ∉ E → ∏ i, e i p = Z₀ := by
    intro p hp hpE
    apply Finset.prod_congr rfl
    intro i _
    by_contra hne
    exact hpE (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hne⟩⟩)
  have hdiff : ‖∑ p ∈ P, (∏ i, e i p - Z₀)‖ ≤ 2 * E.card := by
    calc ‖∑ p ∈ P, (∏ i, e i p - Z₀)‖ ≤ ∑ p ∈ P, ‖∏ i, e i p - Z₀‖ := norm_sum_le _ _
      _ = ∑ p ∈ E, ‖∏ i, e i p - Z₀‖ := by
          symm
          apply Finset.sum_subset hEP
          intro p hp hpE
          rw [hout p hp hpE, sub_self, norm_zero]
      _ ≤ ∑ _p ∈ E, (2 : ℝ) := Finset.sum_le_sum fun p hp => by
          have hpP := hEP hp
          calc ‖∏ i, e i p - Z₀‖ ≤ ‖∏ i, e i p‖ + ‖Z₀‖ := norm_sub_le _ _
            _ = 2 := by
                rw [norm_prod, Finset.prod_eq_one (fun i _ => he i p hpP), hZ₀]
                norm_num
      _ = 2 * E.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hmain : ∑ p ∈ P, ∏ i, e i p = (P.card : ℂ) * Z₀ + ∑ p ∈ P, (∏ i, e i p - Z₀) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h1 : (P.card : ℝ) = ‖(P.card : ℂ) * Z₀‖ := by
    rw [norm_mul, hZ₀, mul_one, Complex.norm_natCast]
  have h2 : ‖(P.card : ℂ) * Z₀‖ ≤ ‖∑ p ∈ P, ∏ i, e i p‖ + ‖∑ p ∈ P, (∏ i, e i p - Z₀)‖ := by
    rw [hmain]
    have := norm_sub_le ((P.card : ℂ) * Z₀ + ∑ p ∈ P, (∏ i, e i p - Z₀)) (∑ p ∈ P, (∏ i, e i p - Z₀))
    rwa [add_sub_cancel_right] at this
  linarith

end LarsenShiftedCarmichael.P246nAM

open LarsenShiftedCarmichael.P246nAM in
open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_amplify (s n w : ℕ) (hn : 0 < n) (X D : ℝ) (hnD : 4 * (n : ℝ) ≤ D)
    (P : Finset ℕ) (S : ((ℓ : ℕ) → DirichletCharacter ℂ ℓ) → Finset ℕ)
    (𝒴 : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ))
    (h𝒴 : ∀ ψ ∈ 𝒴, (∀ ℓ ∈ S ψ, ℓ.Prime ∧ ψ ℓ ≠ 1 ∧ ψ ℓ ^ s = 1 ∧ ∀ p ∈ P, ¬ ℓ ∣ p) ∧
      (∀ ℓ ∉ S ψ, ψ ℓ = 1) ∧ (S ψ).card ≤ w ∧ ((∏ ℓ ∈ S ψ, ℓ : ℕ) : ℝ) < 2 * X ∧
      ∃ z : ℂ, D * ((P.filter fun p => ∏ ℓ ∈ S ψ, ψ ℓ (p : ZMod ℓ) ≠ z).card : ℝ) < P.card)
    (hcross : ∀ ℓ : ℕ, 2 * n * w * (𝒴.filter fun ψ => ℓ ∈ S ψ).card ≤ 𝒴.card) :
    ∃ Z : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ),
      ((𝒴.card : ℝ) / 2) ^ n ≤ (Z.card : ℝ) * (n : ℝ) ^ (n * w) ∧
      ∀ Ψ ∈ Z, ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime ∧ Ψ ℓ ≠ 1 ∧ Ψ ℓ ^ s = 1) ∧ (∀ ℓ ∉ T, Ψ ℓ = 1) ∧
        ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) ≤ (2 * X) ^ n ∧
        (P.card : ℝ) ≤ 2 * ‖∑ p ∈ P, ∏ ℓ ∈ T, Ψ ℓ (p : ZMod ℓ)‖ := by
  have hon : ∀ y ∈ 𝒴, ∀ ℓ ∈ S y, y ℓ ≠ 1 := fun y hy ℓ hℓ => ((h𝒴 y hy).1 ℓ hℓ).2.1
  have hoff : ∀ y ∈ 𝒴, ∀ ℓ ∉ S y, y ℓ = 1 := fun y hy => (h𝒴 y hy).2.1
  have hw : ∀ y ∈ 𝒴, (S y).card ≤ w := fun y hy => (h𝒴 y hy).2.2.1
  refine ⟨(am_tup S 𝒴 n).image (fun t => ∏ i, t i), ?_, ?_⟩
  · have h1 := am_count n w hn S 𝒴 hcross hw n le_rfl
    have h2 := Finset.card_le_mul_card_image (am_tup S 𝒴 n) (n ^ (n * w))
      (fun Ψ _ => am_fibre n w hn S 𝒴 hon hoff hw Ψ)
    have h3 : ((am_tup S 𝒴 n).card : ℝ) ≤
        ((n ^ (n * w) : ℕ) : ℝ) * ((am_tup S 𝒴 n).image (fun t => ∏ i, t i)).card := by
      exact_mod_cast h2
    push_cast at h3
    linarith
  · intro Ψ hΨ
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hΨ
    obtain ⟨ht1, ht2⟩ := am_mem_tup.mp ht
    have hpd : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n)) (fun i : Fin n => S (t i)) := by
      intro i _ j _ hij
      exact ht2 i j hij
    refine ⟨Finset.univ.biUnion (fun i => S (t i)), ?_, ?_, ?_, ?_⟩
    · intro ℓ hℓ
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hℓ
      obtain ⟨hp, hne, hpow, -⟩ := (h𝒴 (t i) (ht1 i)).1 ℓ hi
      rw [am_prod_single hoff ht i ℓ hi]
      exact ⟨hp, hne, hpow⟩
    · intro ℓ hℓ
      apply am_prod_none hoff ht ℓ
      intro i hi
      exact hℓ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
    · rw [Finset.prod_biUnion hpd, Nat.cast_prod]
      calc ∏ i, ((∏ ℓ ∈ S (t i), ℓ : ℕ) : ℝ) ≤ ∏ _i : Fin n, (2 * X) :=
            Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => ((h𝒴 (t i) (ht1 i)).2.2.2.1).le)
        _ = (2 * X) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have hev : ∀ p ∈ P, ∏ ℓ ∈ Finset.univ.biUnion (fun i => S (t i)), (∏ j, t j) ℓ (p : ZMod ℓ) =
          ∏ i, ∏ ℓ ∈ S (t i), t i ℓ (p : ZMod ℓ) := by
        intro p _
        rw [Finset.prod_biUnion hpd]
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro ℓ hℓ
        rw [am_prod_single hoff ht i ℓ hℓ]
      rw [Finset.sum_congr rfl hev]
      apply am_conc n hn D hnD P (fun i p => ∏ ℓ ∈ S (t i), t i ℓ (p : ZMod ℓ))
      · intro i p hp
        rw [norm_prod]
        apply Finset.prod_eq_one
        intro ℓ hℓ
        obtain ⟨hℓp, -, -, hdiv⟩ := (h𝒴 (t i) (ht1 i)).1 ℓ hℓ
        exact am_norm_one ℓ p hℓp (hdiv p hp) _
      · intro i
        exact (h𝒴 (t i) (ht1 i)).2.2.2.2
