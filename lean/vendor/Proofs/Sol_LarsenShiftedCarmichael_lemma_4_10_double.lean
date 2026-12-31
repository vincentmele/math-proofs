/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_4_10_double`, Prove2Me theorem a3b26330-0d1a-50a3-8c7f-cf5c0965c817
  https://prove2.me/theorems/a3b26330-0d1a-50a3-8c7f-cf5c0965c817
Submission 7ab7e928-fe11-48c4-8f56-337d3c6459e5 by vincentmele,
  submitted 2026-12-29 19:03 UTC, accepted 2026-12-29 19:04 UTC.
Statement by vincentmele, published 2026-12-29 18:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 19:04 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_10_double`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace P257E3

open Finset

/-- The number of `J`-subsets of `U` that contain a given `T ⊆ U` with `|T| ≤ J`. -/
private theorem card_supersets {α : Type} [DecidableEq α] (U T : Finset α) (J : ℕ) (hT : T ⊆ U)
    (hTJ : T.card ≤ J) :
    ((U.powersetCard J).filter fun Ps => T ⊆ Ps).card = (U.card - T.card).choose (J - T.card) := by
  have h : ((U.powersetCard J).filter fun Ps => T ⊆ Ps).card =
      ((U \ T).powersetCard (J - T.card)).card := by
    apply Finset.card_nbij' (fun Ps => Ps \ T) (fun R => R ∪ T)
    · intro Ps hPs
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard] at hPs
      obtain ⟨⟨hPU, hPJ⟩, hTP⟩ := hPs
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset_sdiff hPU (Finset.Subset.refl _),
        by rw [Finset.card_sdiff_of_subset hTP, hPJ]⟩
    · intro R hR
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hR
      obtain ⟨hRU, hRJ⟩ := hR
      have hdisj : Disjoint R T := by
        rw [Finset.disjoint_left]
        intro x hxR hxT
        exact (Finset.mem_sdiff.1 (hRU hxR)).2 hxT
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset (hRU.trans Finset.sdiff_subset) hT, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hRJ]
      omega
    · intro Ps hPs
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hPs
      exact Finset.sdiff_union_of_subset hPs.2
    · intro R hR
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hR
      obtain ⟨hRU, _⟩ := hR
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxT⟩
        · exact hx
        · exact absurd hx hxT
      · intro hx
        exact ⟨Or.inl hx, (Finset.mem_sdiff.1 (hRU hx)).2⟩
  rw [h, Finset.card_powersetCard, Finset.card_sdiff_of_subset hT]

/-- The binomial coefficient `C(n, ·)` is increasing up to the middle. -/
private theorem choose_mono_half (n : ℕ) {a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ n) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    calc n.choose a ≤ n.choose b := ih (by omega)
      _ ≤ n.choose (b + 1) := Nat.choose_le_succ_of_lt_half_left (by omega)

/-- The per-set inequality of the double count. -/
private theorem per_set (u J t t0 : ℕ) (ht0 : t0 ≤ t) (hu : 2 * t ≤ u) (htJ : t ≤ J) :
    (u - t).choose (J - t) * u.choose t0 ≤ u.choose J * 2 ^ J := by
  have h1 : u.choose J * J.choose t = u.choose t * (u - t).choose (J - t) := Nat.choose_mul htJ
  calc (u - t).choose (J - t) * u.choose t0 ≤ (u - t).choose (J - t) * u.choose t :=
        Nat.mul_le_mul_left _ (choose_mono_half u ht0 hu)
    _ = u.choose J * J.choose t := by rw [h1, mul_comm]
    _ ≤ u.choose J * 2 ^ J := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow J t)

private theorem double {α : Type} [DecidableEq α] (U : Finset α) (J' : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (hγ' : γ < 1 / 4) (hJ'U : (1 / 2 + γ) * (J' : ℝ) ≤ (U.card : ℝ) / 2)
    (Z : Finset (Finset α))
    (hZ : ∀ T ∈ Z, T ⊆ U ∧ (1 / 2 - γ) * (J' : ℝ) ≤ (T.card : ℝ) ∧ (T.card : ℝ) ≤ (1 / 2 + γ) * (J' : ℝ))
    (M δ : ℝ) (hM : 0 ≤ M)
    (hgood : (1 - δ) * ((U.powersetCard J').card : ℝ) ≤
      (((U.powersetCard J').filter fun Ps => M ≤ (((Z.filter fun T => T ⊆ Ps).card : ℕ) : ℝ)).card : ℝ)) :
    (1 - δ) * ((U.card.choose ⌈(1 / 2 - γ) * (J' : ℝ)⌉₊ : ℕ) : ℝ) * M / (2 : ℝ) ^ J' ≤ (Z.card : ℝ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ J' := by positivity
  have hJ'0 : (0 : ℝ) ≤ J' := Nat.cast_nonneg _
  have hZc : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
  by_cases hδ : 1 - δ ≤ 0
  · have h1 : (1 - δ) * ((U.card.choose ⌈(1 / 2 - γ) * (J' : ℝ)⌉₊ : ℕ) : ℝ) * M ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hδ (Nat.cast_nonneg _)) hM
    exact (div_nonpos_of_nonpos_of_nonneg h1 h2pos.le).trans hZc
  push Not at hδ
  set t0 := ⌈(1 / 2 - γ) * (J' : ℝ)⌉₊ with ht0def
  have hJU : J' ≤ U.card := by
    have : (J' : ℝ) ≤ (U.card : ℝ) := by nlinarith
    exact_mod_cast this
  have hNpos : 0 < U.card.choose J' := Nat.choose_pos hJU
  have hNposR : (0 : ℝ) < (U.card.choose J' : ℕ) := by exact_mod_cast hNpos
  -- properties of the members of Z
  have hmem : ∀ T ∈ Z, T ⊆ U ∧ t0 ≤ T.card ∧ 2 * T.card ≤ U.card ∧ T.card ≤ J' := by
    intro T hT
    obtain ⟨h1, h2, h3⟩ := hZ T hT
    refine ⟨h1, Nat.ceil_le.2 h2, ?_, ?_⟩
    · have : (2 * T.card : ℝ) ≤ (U.card : ℝ) := by nlinarith
      exact_mod_cast this
    · have : (T.card : ℝ) ≤ (J' : ℝ) := by nlinarith
      exact_mod_cast this
  set P := U.powersetCard J' with hP
  set good := P.filter fun Ps => M ≤ (((Z.filter fun T => T ⊆ Ps).card : ℕ) : ℝ) with hgooddef
  -- double count
  have hdc : ∑ Ps ∈ P, (Z.filter fun T => T ⊆ Ps).card = ∑ T ∈ Z, (P.filter fun Ps => T ⊆ Ps).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (Ps T : Finset α) => T ⊆ Ps)
  have hsum : ∑ T ∈ Z, (P.filter fun Ps => T ⊆ Ps).card =
      ∑ T ∈ Z, (U.card - T.card).choose (J' - T.card) := by
    apply Finset.sum_congr rfl
    intro T hT
    obtain ⟨h1, _, _, h4⟩ := hmem T hT
    exact card_supersets U T J' h1 h4
  have hlow : M * (good.card : ℝ) ≤ ((∑ Ps ∈ P, (Z.filter fun T => T ⊆ Ps).card : ℕ) : ℝ) := by
    calc M * (good.card : ℝ) = ∑ _Ps ∈ good, M := by simp [mul_comm]
      _ ≤ ∑ Ps ∈ good, (((Z.filter fun T => T ⊆ Ps).card : ℕ) : ℝ) :=
          Finset.sum_le_sum fun Ps hPs => (Finset.mem_filter.1 hPs).2
      _ ≤ ∑ Ps ∈ P, (((Z.filter fun T => T ⊆ Ps).card : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
      _ = _ := by push_cast; rfl
  rw [hdc, hsum] at hlow
  -- multiply by C(U, t0)
  have hper : ((∑ T ∈ Z, (U.card - T.card).choose (J' - T.card) : ℕ) : ℝ) * (U.card.choose t0 : ℕ)
      ≤ (Z.card : ℝ) * ((U.card.choose J' : ℕ) : ℝ) * (2 : ℝ) ^ J' := by
    have : (∑ T ∈ Z, (U.card - T.card).choose (J' - T.card)) * U.card.choose t0 ≤
        Z.card * (U.card.choose J' * 2 ^ J') := by
      rw [Finset.sum_mul]
      calc ∑ T ∈ Z, (U.card - T.card).choose (J' - T.card) * U.card.choose t0
          ≤ ∑ _T ∈ Z, U.card.choose J' * 2 ^ J' := by
            apply Finset.sum_le_sum
            intro T hT
            obtain ⟨_, h2, h3, h4⟩ := hmem T hT
            exact per_set U.card J' T.card t0 h2 h3 h4
        _ = Z.card * (U.card.choose J' * 2 ^ J') := by simp
    have h' : (((∑ T ∈ Z, (U.card - T.card).choose (J' - T.card)) * U.card.choose t0 : ℕ) : ℝ) ≤
        ((Z.card * (U.card.choose J' * 2 ^ J') : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h' ⊢
    linarith
  have hgoodc : (0 : ℝ) ≤ ((U.card.choose t0 : ℕ) : ℝ) := Nat.cast_nonneg _
  -- combine
  rw [div_le_iff₀ h2pos]
  have hfin : ((U.card.choose J' : ℕ) : ℝ) *
      ((1 - δ) * ((U.card.choose t0 : ℕ) : ℝ) * M) ≤ ((U.card.choose J' : ℕ) : ℝ) * ((Z.card : ℝ) * (2 : ℝ) ^ J') := by
    have hg : (1 - δ) * ((U.card.choose J' : ℕ) : ℝ) ≤ (good.card : ℝ) := by
      have : (P.card : ℝ) = ((U.card.choose J' : ℕ) : ℝ) := by simp [hP]
      rw [this] at hgood
      exact hgood
    calc ((U.card.choose J' : ℕ) : ℝ) * ((1 - δ) * ((U.card.choose t0 : ℕ) : ℝ) * M)
        = ((1 - δ) * ((U.card.choose J' : ℕ) : ℝ)) * (M * ((U.card.choose t0 : ℕ) : ℝ)) := by ring
      _ ≤ (good.card : ℝ) * (M * ((U.card.choose t0 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hg (mul_nonneg hM hgoodc)
      _ = (M * (good.card : ℝ)) * ((U.card.choose t0 : ℕ) : ℝ) := by ring
      _ ≤ ((∑ T ∈ Z, (U.card - T.card).choose (J' - T.card) : ℕ) : ℝ) * ((U.card.choose t0 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hlow hgoodc
      _ ≤ (Z.card : ℝ) * ((U.card.choose J' : ℕ) : ℝ) * (2 : ℝ) ^ J' := hper
      _ = ((U.card.choose J' : ℕ) : ℝ) * ((Z.card : ℝ) * (2 : ℝ) ^ J') := by ring
  exact le_of_mul_le_mul_left hfin hNposR

end P257E3

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_10_double {α : Type} [DecidableEq α] (U : Finset α) (J' : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (hγ' : γ < 1 / 4) (hJ'U : (1 / 2 + γ) * (J' : ℝ) ≤ (U.card : ℝ) / 2)
    (Z : Finset (Finset α))
    (hZ : ∀ T ∈ Z, T ⊆ U ∧ (1 / 2 - γ) * (J' : ℝ) ≤ (T.card : ℝ) ∧ (T.card : ℝ) ≤ (1 / 2 + γ) * (J' : ℝ))
    (M δ : ℝ) (hM : 0 ≤ M)
    (hgood : (1 - δ) * ((U.powersetCard J').card : ℝ) ≤
      (((U.powersetCard J').filter fun Ps => M ≤ (((Z.filter fun T => T ⊆ Ps).card : ℕ) : ℝ)).card : ℝ)) :
    (1 - δ) * ((U.card.choose ⌈(1 / 2 - γ) * (J' : ℝ)⌉₊ : ℕ) : ℝ) * M / (2 : ℝ) ^ J' ≤ (Z.card : ℝ) :=
  P257E3.double U J' γ hγ hγ' hJ'U Z hZ M δ hM hgood
