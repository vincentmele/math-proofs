/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_qfinish`, Prove2Me theorem c89aa310-eda7-51a2-b254-a51d08638531
  https://prove2.me/theorems/c89aa310-eda7-51a2-b254-a51d08638531
Submission 781acee2-f275-460b-948b-e8ebb2928b0b by vincentmele,
  submitted 2026-12-30 01:19 UTC, accepted 2026-12-30 01:20 UTC.
Statement by vincentmele, published 2026-12-30 00:53 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_qfinish`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246r_stage
import Theorems.Thm_LarsenShiftedCarmichael_p246r_count

/-!
# The random stage with the far families as index set

Index the far families by `τ = {(T, χ, j) : T ⊆ Q₀, |T| ≤ m, χ mod ∏_T q, j < N_net}`; for the typical primitive
`(T, χ)` take the family given by `Hfar`, for the others `Q₀`. `|τ| ≤ (|Q₀|+1)^m y^m N_net`, so the hypotheses give
`p246r_stage`'s condition, and its outcome `Q` meets every far family of a typical `(T, χ)`, `T ⊆ Q`, in more than
half its expected size.
-/

namespace LarsenShiftedCarmichael

open Finset

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_qfinish (y : ℝ) (hy : 1 ≤ y) (Q₀ : Finset ℕ) (hQ₀ : ∀ q ∈ Q₀, q.Prime ∧ (q : ℝ) ≤ y)
    (A : ℕ → Finset ℕ) (π : ℕ → ℝ) (π₃ : ℝ) (ℓ k m Nn : ℕ) (hNn : 1 ≤ Nn)
    (hπ : ∀ p ∈ Q₀.biUnion A, 0 ≤ π p ∧ π p ≤ 1) (hπ₃ : 0 ≤ π₃ ∧ π₃ ≤ 1)
    (hA : ∀ q ∈ Q₀, (A q).card ≤ ℓ) (D M X₀ : ℝ) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M)
    (hD : ∀ q ∈ Q₀, ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧ ¬ Disjoint (A q) (A q')),
      π₃ * ∏ a ∈ A q' \ A q, π a ≤ D)
    (hM : ∀ p ∈ Q₀.biUnion A, ∀ C ⊆ Q₀.biUnion A, C.card ≤ (k - 1) * (ℓ + 1) →
      ∑ q ∈ Q₀.filter (fun q => p ∈ A q), ∏ a ∈ A q \ C, π a ≤ M)
    (h1 : ((Q₀.biUnion A).card : ℝ) * ((((k - 1) * (ℓ + 1) : ℕ) + π₃ * M) / ((m : ℝ) + 1)) ^ k ≤ 1 / 6)
    (h2 : ∑ T ∈ Q₀.powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ m ∧
        ∃ χ : DirichletCharacter ℂ (∏ q ∈ T, q), χ.IsPrimitive ∧
          (Q₀.card.choose (2 * T.card) : ℝ) / 4 <
            ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖),
      π₃ ^ T.card ≤ 1 / 6)
    (h3 : ((Q₀.card : ℝ) + 1) ^ m * y ^ m * Nn * Real.exp (-X₀ / (8 * (1 + D))) ≤ 1 / 6)
    (hQ₀X : X₀ ≤ π₃ * ∑ q ∈ Q₀, ∏ a ∈ A q, π a)
    (Hfar : ∀ T ⊆ Q₀, T.card ≤ m → T.Nonempty → ∀ χ : DirichletCharacter ℂ (∏ q ∈ T, q), χ.IsPrimitive →
      ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
        (Q₀.card.choose (2 * T.card) : ℝ) / 4 → ∀ j : ℕ, j < Nn →
      ∃ (F : Finset ℕ) (η : ℝ), F ⊆ Q₀ ∧ X₀ ≤ π₃ * ∑ q ∈ F, ∏ a ∈ A q, π a ∧ 2 / (Nn : ℝ) ≤ η ∧
        X₀ ≤ η ^ 2 * (π₃ * ∑ q ∈ F, ∏ a ∈ A q, π a) ∧
        ∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - j / (Nn : ℝ))) :
    ∃ Q ⊆ Q₀,
      ((Q.biUnion A).card : ℝ) < 10 * ∑ p ∈ Q₀.biUnion A, π p + 1 ∧
      (Q.card : ℝ) < 10 * (π₃ * ∑ q ∈ Q₀, ∏ a ∈ A q, π a) + 1 ∧
      π₃ * (∑ q ∈ Q₀, ∏ a ∈ A q, π a) / 2 < Q.card ∧
      (∀ p, (Q.filter fun q => p ∈ A q).card ≤ m) ∧
      ∀ T ⊆ Q, T.Nonempty → T.card ≤ m → ∀ χ : DirichletCharacter ℂ (∏ q ∈ T, q), χ.IsPrimitive →
        ∀ j : ℕ, j < Nn → ∃ (η : ℝ) (F : Finset ℕ), 2 / (Nn : ℝ) ≤ η ∧ F ⊆ Q ∧
          (∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) -
            j / (Nn : ℝ))) ∧
          X₀ / 2 < (F.card : ℝ) ∧ X₀ / 2 < η ^ 2 * (F.card : ℝ) := by
  set μ : Finset ℕ → ℝ := fun F => π₃ * ∑ q ∈ F, ∏ a ∈ A q, π a with hμ
  set 𝒯 := Q₀.powerset.filter (fun T => T.card ≤ m) with h𝒯
  let τ := Σ T : {T // T ∈ 𝒯}, DirichletCharacter ℂ (∏ q ∈ T.1, q) × Fin Nn
  set good : τ → Prop := fun i => (i.1.1).Nonempty ∧ i.2.1.IsPrimitive ∧
      ‖∑ U ∈ Q₀.powersetCard (2 * i.1.1.card), i.2.1 ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ i.1.1, q))‖ ≤
        (Q₀.card.choose (2 * i.1.1.card) : ℝ) / 4 with hgood
  have hchoice : ∀ i : τ, ∃ (F : Finset ℕ) (η : ℝ), F ⊆ Q₀ ∧ X₀ ≤ μ F ∧
      (good i → 2 / (Nn : ℝ) ≤ η ∧ X₀ ≤ η ^ 2 * μ F ∧
        ∀ q ∈ F, η ≤ distNearestInt (Complex.arg (i.2.1 (q : ZMod (∏ q ∈ i.1.1, q))) / (2 * Real.pi) -
          ((i.2.2 : ℕ) : ℝ) / (Nn : ℝ))) := by
    intro i
    by_cases hg : good i
    · obtain ⟨hne, hprim, htyp⟩ := hg
      have hT𝒯 := i.1.2
      have hTQ : i.1.1 ⊆ Q₀ := Finset.mem_powerset.1 (Finset.mem_filter.1 hT𝒯).1
      have hTm : i.1.1.card ≤ m := (Finset.mem_filter.1 hT𝒯).2
      obtain ⟨F, η, h1, h2, h3, h4, h5⟩ := Hfar i.1.1 hTQ hTm hne i.2.1 hprim htyp (i.2.2 : ℕ) i.2.2.2
      exact ⟨F, η, h1, h2, fun _ => ⟨h3, h4, h5⟩⟩
    · exact ⟨Q₀, 1, Finset.Subset.refl _, hQ₀X, fun h => absurd h hg⟩
  choose Fam η hFam using hchoice
  -- the union bound for the families
  have hDpos : 0 < 8 * (1 + D) := by linarith
  have hexp : ∀ F : Finset ℕ, X₀ ≤ μ F → Real.exp (-(μ F) / (8 * (1 + D))) ≤ Real.exp (-X₀ / (8 * (1 + D))) := by
    intro F hF
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hF hDpos.le
  have hcardτ : (Fintype.card τ : ℝ) ≤ ((Q₀.card : ℝ) + 1) ^ m * y ^ m * Nn := by
    have e : Fintype.card τ = ∑ T : {T // T ∈ 𝒯}, Fintype.card (DirichletCharacter ℂ (∏ q ∈ T.1, q)) * Nn := by
      simp only [τ, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    have hT : ∀ T : {T // T ∈ 𝒯}, (Fintype.card (DirichletCharacter ℂ (∏ q ∈ T.1, q)) : ℝ) ≤ y ^ m := by
      intro T
      have hTQ : T.1 ⊆ Q₀ := Finset.mem_powerset.1 (Finset.mem_filter.1 T.2).1
      have hTm : T.1.card ≤ m := (Finset.mem_filter.1 T.2).2
      have hne : (∏ q ∈ T.1, q) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => (hQ₀ q (hTQ hq)).1.ne_zero
      haveI : NeZero (∏ q ∈ T.1, q) := ⟨hne⟩
      have hc : Fintype.card (DirichletCharacter ℂ (∏ q ∈ T.1, q)) = (∏ q ∈ T.1, q).totient := by
        rw [Fintype.card_eq_nat_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ]
      rw [hc]
      calc ((∏ q ∈ T.1, q).totient : ℝ) ≤ ((∏ q ∈ T.1, q : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le _
        _ = ∏ q ∈ T.1, (q : ℝ) := by push_cast; rfl
        _ ≤ ∏ q ∈ T.1, y := Finset.prod_le_prod (fun q _ => Nat.cast_nonneg q) (fun q hq => (hQ₀ q (hTQ hq)).2)
        _ = y ^ T.1.card := Finset.prod_const _
        _ ≤ y ^ m := pow_le_pow_right₀ hy hTm
    have h𝒯c : ((𝒯.card : ℕ) : ℝ) ≤ ((Q₀.card : ℝ) + 1) ^ m := p246r_count Q₀ m
    rw [e]
    push_cast
    calc ∑ T : {T // T ∈ 𝒯}, (Fintype.card (DirichletCharacter ℂ (∏ q ∈ T.1, q)) : ℝ) * (Nn : ℝ)
        ≤ ∑ T : {T // T ∈ 𝒯}, y ^ m * (Nn : ℝ) :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (hT T) (Nat.cast_nonneg _)
      _ = (𝒯.card : ℝ) * (y ^ m * Nn) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ((Q₀.card : ℝ) + 1) ^ m * (y ^ m * Nn) :=
          mul_le_mul_of_nonneg_right h𝒯c (by positivity)
      _ = ((Q₀.card : ℝ) + 1) ^ m * y ^ m * Nn := by ring
  have hE0 : 0 ≤ Real.exp (-X₀ / (8 * (1 + D))) := (Real.exp_pos _).le
  have hsum3 : ∑ i, Real.exp (-(π₃ * ∑ q ∈ Fam i, ∏ a ∈ A q, π a) / (8 * (1 + D))) ≤ 1 / 6 := by
    calc ∑ i, Real.exp (-(π₃ * ∑ q ∈ Fam i, ∏ a ∈ A q, π a) / (8 * (1 + D)))
        ≤ ∑ _i : τ, Real.exp (-X₀ / (8 * (1 + D))) :=
          Finset.sum_le_sum fun i _ => hexp (Fam i) (hFam i).2.1
      _ = (Fintype.card τ : ℝ) * Real.exp (-X₀ / (8 * (1 + D))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((Q₀.card : ℝ) + 1) ^ m * y ^ m * Nn * Real.exp (-X₀ / (8 * (1 + D))) :=
          mul_le_mul_of_nonneg_right hcardτ hE0
      _ ≤ 1 / 6 := h3
  have hsum4 : Real.exp (-(π₃ * ∑ q ∈ Q₀, ∏ a ∈ A q, π a) / (8 * (1 + D))) ≤ 1 / 6 := by
    have hpre : (1 : ℝ) ≤ ((Q₀.card : ℝ) + 1) ^ m * y ^ m * Nn := by
      have a1 : (1 : ℝ) ≤ ((Q₀.card : ℝ) + 1) ^ m := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) Q₀.card])
      have a2 : (1 : ℝ) ≤ y ^ m := one_le_pow₀ hy
      have a3 : (1 : ℝ) ≤ Nn := by exact_mod_cast hNn
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ ((Q₀.card : ℝ) + 1) ^ m * y ^ m * Nn := by
            apply mul_le_mul (mul_le_mul a1 a2 zero_le_one (by linarith)) a3 zero_le_one (by positivity)
    calc Real.exp (-(π₃ * ∑ q ∈ Q₀, ∏ a ∈ A q, π a) / (8 * (1 + D)))
        ≤ Real.exp (-X₀ / (8 * (1 + D))) := hexp Q₀ hQ₀X
      _ = 1 * Real.exp (-X₀ / (8 * (1 + D))) := (one_mul _).symm
      _ ≤ ((Q₀.card : ℝ) + 1) ^ m * y ^ m * Nn * Real.exp (-X₀ / (8 * (1 + D))) :=
          mul_le_mul_of_nonneg_right hpre hE0
      _ ≤ 1 / 6 := h3
  have hK₆ : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set 𝔅 := Q₀.powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ m ∧
        ∃ χ : DirichletCharacter ℂ (∏ q ∈ T, q), χ.IsPrimitive ∧
          (Q₀.card.choose (2 * T.card) : ℝ) / 4 <
            ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖) with h𝔅
  have hsum := add_le_add (add_le_add (add_le_add h1 h2) hsum3) hsum4
  obtain ⟨Q, hQsub, oP, oQ, oQlow, oP6, oB, oF⟩ := p246r_stage Q₀ A π π₃ ℓ k hπ hπ₃ hA D M ((m : ℝ) + 1)
    hD0 hM0 hK₆ hD hM τ Fam (fun i => (hFam i).1) 𝔅 (fun T hT => Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1)
    (by linarith)
  refine ⟨Q, hQsub, oP, oQ, oQlow, fun p => ?_, ?_⟩
  · have := oP6 p
    have : (Q.filter fun q => p ∈ A q).card < m + 1 := by exact_mod_cast this
    omega
  · intro T hTQ hne hTm χ hχ j hj
    have hTQ₀ : T ⊆ Q₀ := hTQ.trans hQsub
    have hT𝒯 : T ∈ 𝒯 := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTQ₀, hTm⟩
    set i : τ := ⟨⟨T, hT𝒯⟩, (χ, ⟨j, hj⟩)⟩ with hi
    have htyp : ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
        (Q₀.card.choose (2 * T.card) : ℝ) / 4 := by
      by_contra h
      push Not at h
      exact oB T (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTQ₀, Finset.card_pos.2 hne, hTm, χ, hχ, h⟩) hTQ
    have hgi : good i := ⟨hne, hχ, htyp⟩
    obtain ⟨hη, hημ, hηF⟩ := (hFam i).2.2 hgi
    have hFi := oF i
    refine ⟨η i, Q ∩ Fam i, hη, Finset.inter_subset_left, fun q hq => hηF q (Finset.mem_inter.1 hq).2, ?_, ?_⟩
    · have : X₀ ≤ μ (Fam i) := (hFam i).2.1
      calc X₀ / 2 ≤ μ (Fam i) / 2 := by linarith
        _ < ((Q ∩ Fam i).card : ℝ) := hFi
    · have hη2 : 0 < η i ^ 2 := by
        have h0 : (0 : ℝ) < Nn := by exact_mod_cast hNn
        have : 0 < 2 / (Nn : ℝ) := div_pos (by norm_num) h0
        exact pow_pos (lt_of_lt_of_le this hη) 2
      calc X₀ / 2 ≤ η i ^ 2 * μ (Fam i) / 2 := by linarith
        _ = η i ^ 2 * (μ (Fam i) / 2) := by ring
        _ < η i ^ 2 * ((Q ∩ Fam i).card : ℝ) := mul_lt_mul_of_pos_left hFi hη2
