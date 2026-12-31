/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246x_f12a`, Prove2Me theorem 6ee713cc-3b23-5f87-9f6c-5834c084801e
  https://prove2.me/theorems/6ee713cc-3b23-5f87-9f6c-5834c084801e
Submission f897a514-6801-492a-9efe-7a6223cdea7e by vincentmele,
  submitted 2026-12-30 00:42 UTC, accepted 2026-12-30 00:44 UTC.
Statement by vincentmele, published 2026-12-30 00:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 00:44 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_f12a`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246x_noncon
import Theorems.Thm_LarsenShiftedCarmichael_p246x_tail

/-!
Fact F12(a), genericity (Larsen, proof of Lemma 15). For each character `χ` non-trivial on `G₂` let
`S_χ = {p ∈ P : |1 + χ(a p)|/2 ≤ c}`, `c = cos(1/(2λ²))`; by `p246x_noncon`, `|S_χ| ≥ |P|/D`. By `p246x_tail`, at most
`C(J, m) (1 - 1/D)^{J-m} C(|P|, J)` of the `J`-subsets meet `S_χ` in fewer than `m` points. There are at most `|G|`
characters (they inject into the additive characters of `G`), so all but `δ C(|P|, J)` of the `J`-subsets meet every
`S_χ` in at least `m` points, and for those `∏_{p ∈ P₀} |1 + χ(a p)|/2 ≤ c^m ≤ e^{-λ⁵}`, every factor lying in `[0, 1]`.
-/

open LarsenShiftedCarmichael Finset

namespace P246xF12a

/-- A character of `G` as an additive character of `Additive G`. -/
private def toAC {G : Type} [CommGroup G] (χ : G →* ℂ) : AddChar (Additive G) ℂ where
  toFun a := χ a.toMul
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [toMul_add]

private lemma toAC_injective {G : Type} [CommGroup G] : Function.Injective (toAC (G := G)) := by
  intro χ χ' h
  ext g
  have := congrArg (fun ψ : AddChar (Additive G) ℂ => ψ (Additive.ofMul g)) h
  simpa [toAC] using this

private lemma finite_chars {G : Type} [CommGroup G] [Fintype G] : Finite (G →* ℂ) :=
  Finite.of_injective _ toAC_injective

private lemma card_chars_le {G : Type} [CommGroup G] [Fintype G] [Fintype (G →* ℂ)] :
    Fintype.card (G →* ℂ) ≤ Fintype.card G := by
  have h := Fintype.card_le_of_injective _ (toAC_injective (G := G))
  rw [AddChar.card_eq] at h
  exact h.trans (le_of_eq (Fintype.card_congr Additive.toMul))

end P246xF12a

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_f12a {G₁ G₂ G₃ H : Type} [CommGroup G₁] [CommGroup G₂] [CommGroup G₃] [CommGroup H]
    [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype H] {ι : Type} (P : Finset ι)
    (a : ι → G₁ × G₂ × G₃ × H) (lam : ℝ) (J m₁ n m : ℕ) (D R η δ : ℝ)
    (hm₁ : ∀ g : G₁ × G₂ × G₃ × H, g.2.1 = 1 → g ^ m₁ = 1)
    (hcop : Nat.Coprime (Fintype.card G₂) m₁)
    (hn : 1 ≤ n) (hnP : n ≤ P.card) (hD : 1 ≤ D) (hR : 1 ≤ R) (hnDη : (n : ℝ) / D + η ≤ 1)
    (hlamR : 4 * (n : ℝ) * m₁ * R ≤ lam ^ 2)
    (hNC : ∀ ξ : G₂ →* ℂ, ξ ≠ 1 → ∀ s : ℕ, s.Prime → (s : ℝ) < R → ξ ^ s = 1 →
      (P.card : ℝ) ≤ D * ((P.filter fun p => ξ (a p).2.1 ≠ 1).card : ℝ))
    (hCov : ∀ S : Finset G₂, R * (S.card : ℝ) ≤ Fintype.card G₂ →
      (((P.powersetCard n).filter fun T => (∏ p ∈ T, (a p).2.1) ∈ S).card : ℝ) ≤
        η * (P.card.choose n : ℝ))
    (hmJ : m ≤ J) (hcosm : Real.cos (1 / (2 * lam ^ 2)) ^ m ≤ Real.exp (-lam ^ 5))
    (hδ : (Fintype.card (G₁ × G₂ × G₃ × H) : ℝ) * (J.choose m : ℝ) * (1 - 1 / D) ^ (J - m) ≤ δ) :
    ∃ 𝔊 : Finset (Finset ι), (∀ P₀ ∈ 𝔊, P₀ ⊆ P ∧ P₀.card = J) ∧
      (1 - δ) * ((P.powersetCard J).card : ℝ) ≤ (𝔊.card : ℝ) ∧
      ∀ P₀ ∈ 𝔊, ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∃ x : G₂, χ (1, x, 1, 1) ≠ 1) →
        ∏ p ∈ P₀, ‖1 + χ (a p)‖ / 2 ≤ Real.exp (-lam ^ 5) := by
  set c := Real.cos (1 / (2 * lam ^ 2)) with hc
  have hnc := LarsenShiftedCarmichael.p246x_noncon P a lam m₁ n D R η hm₁ hcop hn hnP (by linarith) hR hnDη
    hlamR hNC hCov
  haveI : Finite ((G₁ × G₂ × G₃ × H) →* ℂ) := P246xF12a.finite_chars
  haveI : Fintype ((G₁ × G₂ × G₃ × H) →* ℂ) := Fintype.ofFinite _
  set X := (Finset.univ : Finset ((G₁ × G₂ × G₃ × H) →* ℂ)).filter fun χ => ∃ x : G₂, χ (1, x, 1, 1) ≠ 1 with hX
  set Sχ : ((G₁ × G₂ × G₃ × H) →* ℂ) → Finset ι := fun χ => P.filter fun p => ‖1 + χ (a p)‖ / 2 ≤ c with hSχ
  set Y : ℝ := (J.choose m : ℝ) * (1 - 1 / D) ^ (J - m) with hY
  have hD0 : (0 : ℝ) < D := by linarith
  have hY0 : 0 ≤ Y := by
    have : 0 ≤ 1 - 1 / D := by
      rw [sub_nonneg, div_le_one hD0]; exact hD
    positivity
  have hPpos : 0 < P.card := lt_of_lt_of_le hn hnP
  have hPposR : (0 : ℝ) < P.card := by exact_mod_cast hPpos
  -- the bad J-subsets for one character
  have hbad : ∀ χ ∈ X, (((P.powersetCard J).filter fun P₀ => (P₀ ∩ Sχ χ).card < m).card : ℝ) ≤
      Y * ((P.powersetCard J).card : ℝ) := by
    intro χ hχ
    rw [hX, mem_filter] at hχ
    have h1 := LarsenShiftedCarmichael.p246x_tail P (Sχ χ) J m hmJ
    have hS := hnc χ hχ.2
    have hsub : Sχ χ ⊆ P := filter_subset _ _
    have hratio : ((P \ Sχ χ).card : ℝ) / P.card ≤ 1 - 1 / D := by
      rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), sub_div, div_self hPposR.ne']
      have : 1 / D ≤ ((Sχ χ).card : ℝ) / P.card := by
        rw [div_le_div_iff₀ hD0 hPposR]; linarith
      linarith
    have hr0 : 0 ≤ ((P \ Sχ χ).card : ℝ) / P.card := by positivity
    have h2 : (((P \ Sχ χ).card : ℝ) / P.card) ^ (J - m) ≤ (1 - 1 / D) ^ (J - m) :=
      pow_le_pow_left₀ hr0 hratio _
    calc _ ≤ (J.choose m : ℝ) * (((P \ Sχ χ).card : ℝ) / P.card) ^ (J - m) * ((P.powersetCard J).card : ℝ) := h1
      _ ≤ (J.choose m : ℝ) * (1 - 1 / D) ^ (J - m) * ((P.powersetCard J).card : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  set 𝔊 := (P.powersetCard J).filter fun P₀ => ∀ χ ∈ X, m ≤ (P₀ ∩ Sχ χ).card with h𝔊
  refine ⟨𝔊, ?_, ?_, ?_⟩
  · intro P₀ hP₀
    rw [h𝔊, mem_filter, mem_powersetCard] at hP₀
    exact hP₀.1
  · -- counting
    have hsplit := card_filter_add_card_filter_not (s := P.powersetCard J)
      (fun P₀ => ∀ χ ∈ X, m ≤ (P₀ ∩ Sχ χ).card)
    have hcompl : (P.powersetCard J).filter (fun P₀ => ¬ ∀ χ ∈ X, m ≤ (P₀ ∩ Sχ χ).card) ⊆
        X.biUnion (fun χ => (P.powersetCard J).filter fun P₀ => (P₀ ∩ Sχ χ).card < m) := by
      intro P₀ hP₀
      rw [mem_filter] at hP₀
      obtain ⟨hP₀J, hP₀⟩ := hP₀
      push Not at hP₀
      obtain ⟨χ, hχX, hlt⟩ := hP₀
      rw [mem_biUnion]
      exact ⟨χ, hχX, mem_filter.mpr ⟨hP₀J, hlt⟩⟩
    have hcard_c : (((P.powersetCard J).filter (fun P₀ => ¬ ∀ χ ∈ X, m ≤ (P₀ ∩ Sχ χ).card)).card : ℝ) ≤
        δ * ((P.powersetCard J).card : ℝ) := by
      have h1 : ((P.powersetCard J).filter (fun P₀ => ¬ ∀ χ ∈ X, m ≤ (P₀ ∩ Sχ χ).card)).card ≤
          ∑ χ ∈ X, ((P.powersetCard J).filter fun P₀ => (P₀ ∩ Sχ χ).card < m).card :=
        (card_le_card hcompl).trans card_biUnion_le
      have hXc : (X.card : ℝ) ≤ Fintype.card (G₁ × G₂ × G₃ × H) := by
        have : X.card ≤ Fintype.card (G₁ × G₂ × G₃ × H) :=
          (card_le_card (filter_subset _ _)).trans (by rw [card_univ]; exact P246xF12a.card_chars_le)
        exact_mod_cast this
      have hC0 : (0 : ℝ) ≤ ((P.powersetCard J).card : ℝ) := Nat.cast_nonneg _
      calc _ ≤ (∑ χ ∈ X, (((P.powersetCard J).filter fun P₀ => (P₀ ∩ Sχ χ).card < m).card : ℝ)) := by
            exact_mod_cast h1
        _ ≤ ∑ χ ∈ X, Y * ((P.powersetCard J).card : ℝ) := sum_le_sum hbad
        _ = (X.card : ℝ) * (Y * ((P.powersetCard J).card : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (G₁ × G₂ × G₃ × H) : ℝ) * (Y * ((P.powersetCard J).card : ℝ)) :=
            mul_le_mul_of_nonneg_right hXc (by positivity)
        _ = ((Fintype.card (G₁ × G₂ × G₃ × H) : ℝ) * Y) * ((P.powersetCard J).card : ℝ) := by ring
        _ ≤ δ * ((P.powersetCard J).card : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hC0
            rw [hY, ← mul_assoc]; exact hδ
    have e : ((P.powersetCard J).card : ℝ) = (𝔊.card : ℝ) +
        (((P.powersetCard J).filter (fun P₀ => ¬ ∀ χ ∈ X, m ≤ (P₀ ∩ Sχ χ).card)).card : ℝ) := by
      rw [h𝔊]; exact_mod_cast hsplit.symm
    linarith
  · -- the product bound
    intro P₀ hP₀ χ hχ
    rw [h𝔊, mem_filter] at hP₀
    have hχX : χ ∈ X := by rw [hX, mem_filter]; exact ⟨mem_univ _, hχ⟩
    have hm := hP₀.2 χ hχX
    have hnorm1 : ∀ p, ‖1 + χ (a p)‖ / 2 ≤ 1 := by
      intro p
      have hn1 : ‖χ (a p)‖ = 1 := by
        apply Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (G₁ × G₂ × G₃ × H))
        · rw [← map_pow, pow_card_eq_one, map_one]
        · exact Fintype.card_ne_zero
      have := norm_add_le (1 : ℂ) (χ (a p))
      rw [norm_one, hn1] at this
      linarith
    have hnn : ∀ p, 0 ≤ ‖1 + χ (a p)‖ / 2 := fun p => by positivity
    -- c ≥ 0: the set Sχ χ is non-empty
    have hc0 : 0 ≤ c := by
      have hS := hnc χ hχ
      have hne : (Sχ χ).Nonempty := by
        rw [← card_pos]
        by_contra h0
        push Not at h0
        have : (Sχ χ).card = 0 := by omega
        rw [hSχ] at this
        simp only at this
        rw [this, Nat.cast_zero, mul_zero] at hS
        linarith
      obtain ⟨p, hp⟩ := hne
      rw [hSχ, mem_filter] at hp
      exact le_trans (hnn p) hp.2
    have hc1 : c ≤ 1 := Real.cos_le_one _
    have hsplitP := prod_inter_mul_prod_sdiff P₀ (Sχ χ) (fun p => ‖1 + χ (a p)‖ / 2)
    have hA : ∏ p ∈ P₀ \ Sχ χ, ‖1 + χ (a p)‖ / 2 ≤ 1 :=
      prod_le_one (fun p _ => hnn p) (fun p _ => hnorm1 p)
    have hB : ∏ p ∈ P₀ ∩ Sχ χ, ‖1 + χ (a p)‖ / 2 ≤ c ^ (P₀ ∩ Sχ χ).card := by
      rw [← prod_const]
      apply prod_le_prod (fun p _ => hnn p)
      intro p hp
      rw [mem_inter, hSχ, mem_filter] at hp
      exact hp.2.2
    have hB0 : 0 ≤ ∏ p ∈ P₀ ∩ Sχ χ, ‖1 + χ (a p)‖ / 2 := prod_nonneg (fun p _ => hnn p)
    have hcm : c ^ (P₀ ∩ Sχ χ).card ≤ c ^ m := pow_le_pow_of_le_one hc0 hc1 hm
    calc ∏ p ∈ P₀, ‖1 + χ (a p)‖ / 2
        = (∏ p ∈ P₀ ∩ Sχ χ, ‖1 + χ (a p)‖ / 2) * ∏ p ∈ P₀ \ Sχ χ, ‖1 + χ (a p)‖ / 2 := hsplitP.symm
      _ ≤ (∏ p ∈ P₀ ∩ Sχ χ, ‖1 + χ (a p)‖ / 2) * 1 := mul_le_mul_of_nonneg_left hA hB0
      _ ≤ c ^ m := by rw [mul_one]; exact hB.trans hcm
      _ ≤ Real.exp (-lam ^ 5) := hcosm
