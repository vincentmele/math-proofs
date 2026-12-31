/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_piece`, Prove2Me theorem 347c5c35-aed5-5ca8-9ffa-16842f3536ed
  https://prove2.me/theorems/347c5c35-aed5-5ca8-9ffa-16842f3536ed
Submission 38cb5de6-7eb0-4701-8f0d-48dc593a2400 by vincentmele,
  submitted 2026-12-30 05:16 UTC, accepted 2026-12-30 05:17 UTC.
Statement by vincentmele, published 2026-12-30 04:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_piece`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246d_pool
/-! One piece of the construction. Take `l₀` from `p246d_pool` (with `γ = 1/4`, and at least `1`, so that
`J := λ(∏(Q₁ ∪ Q₂))^10 ≥ 1`). The pool lemma bounds the bad `J`-subsets of `C` by `e^{−J/32} C(|C|, J)`, which is
less than `C(|C|, J) > 0`, so some `T` is good; for `sq := τ` it gives `A ⊆ T` with `|A| ≡ w (mod ℓ₀)`,
`∏A ≡ 1 (mod ∏Q₁)` and `∏A ≡ τ (mod ∏Q₂)`. The Lemma-4.6 hypothesis, applied to `A` and `τ`, gives `s < Hmax`
pairwise disjoint `T_i`, disjoint from `A`, and an odd `mo`. Put `A' := A ∪ ⋃ᵢ Bf(T_i)` (a disjoint union, as
`Bf(T_i) ⊆ T_i`). Each `∏ Bf(T_i)` is `≡ 1` modulo `∏(Q₁ ∪ Q₂) = ∏Q₁ · ∏Q₂`, and each `|Bf(T_i)| ≡ 0 (mod ℓ₀)`,
so `A'` keeps the three congruences of `A`; `|A'| ≤ J + sJ ≤ Hmax J`; and `∏A' = ∏A · ∏ᵢ ∏ Bf(T_i)` gives the
congruence modulo `k`. -/

namespace P246fPiece

/-- If the bad elements of `s` number at most `c |s|` with `c < 1` and `s ≠ ∅`, some element is good. -/
private lemma exists_good {α : Type*} (s : Finset α) (Q : α → Prop) {d : DecidablePred Q} (c : ℝ) (hc : c < 1)
    (hs : 0 < s.card) (h : ((@Finset.filter α Q d s).card : ℝ) ≤ c * s.card) : ∃ T ∈ s, ¬ Q T := by
  by_contra hcon
  push_neg at hcon
  have h2 : @Finset.filter α Q d s = s := Finset.filter_true_of_mem hcon
  rw [h2] at h
  have h3 : (0 : ℝ) < s.card := by exact_mod_cast hs
  nlinarith

end P246fPiece

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_piece (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (w : ℕ) (hw : ∃ u : ℕ, w ≡ 2 * u [MOD ℓ₀]) :
    ∃ l₀ : ℕ, ∀ (Q₁ Q₂ C : Finset ℕ) (k τ Hmax : ℕ) (Bf : Finset ℕ → Finset ℕ),
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Odd ((q - 1) / 2) ∧ Nat.Coprime ((q - 1) / 2) ℓ₀) →
      Disjoint Q₁ Q₂ → (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) →
      l₀ ≤ LarsenShiftedCarmichael.carLam (∏ q ∈ Q₁ ∪ Q₂, q) →
      Real.log ((∏ q ∈ Q₁ ∪ Q₂, q : ℕ) : ℝ) ≤
        (LarsenShiftedCarmichael.carLam (∏ q ∈ Q₁ ∪ Q₂, q) : ℝ) / (4 * ℓ₀) →
      (∀ p ∈ C, p.Prime ∧ Nat.Coprime p (∏ q ∈ Q₁ ∪ Q₂, q)) →
      LarsenShiftedCarmichael.carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 ≤ C.card →
      (∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
          (((C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (C.card : ℝ) / 4) →
      (∀ T ∈ C.powersetCard (LarsenShiftedCarmichael.carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10), Bf T ⊆ T ∧
        (∏ p ∈ Bf T, p) ≡ 1 [MOD ∏ q ∈ Q₁ ∪ Q₂, q] ∧ (Bf T).card ≡ 0 [MOD ℓ₀]) →
      IsSquare ((τ : ℕ) : ZMod (∏ q ∈ Q₂, q)) → Nat.Coprime τ (∏ q ∈ Q₂, q) → Nat.Coprime τ k →
      (∀ A ⊆ C, A.card ≤ LarsenShiftedCarmichael.carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 → ∀ τ' : ℕ,
        Nat.Coprime τ' k →
        ∃ s < Hmax, ∃ T : Fin s → Finset ℕ,
          (∀ i, T i ∈ C.powersetCard (LarsenShiftedCarmichael.carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10)) ∧
          (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) ∧
          ∃ mo : ℕ, Odd mo ∧ ((∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p) ^ mo ≡ τ' ^ mo [MOD k]) →
      ∃ A' ⊆ C, A'.card ≤ Hmax * LarsenShiftedCarmichael.carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 ∧
        (∏ p ∈ A', p) ≡ 1 [MOD ∏ q ∈ Q₁, q] ∧ (∏ p ∈ A', p) ≡ τ [MOD ∏ q ∈ Q₂, q] ∧
        A'.card ≡ w [MOD ℓ₀] ∧ ∃ mo : ℕ, Odd mo ∧ (∏ p ∈ A', p) ^ mo ≡ τ ^ mo [MOD k] := by
  obtain ⟨l₁, hl₁⟩ := LarsenShiftedCarmichael.p246d_pool ℓ₀ hℓ₀ w hw (1 / 4) (by norm_num)
  refine ⟨max l₁ 1, ?_⟩
  intro Q₁ Q₂ C k τ Hmax Bf hQ hdisj hcop hl hlog hC hJC hchi hBf hsq hτ2 hτk h46
  have hpool := hl₁ Q₁ Q₂ C hQ hdisj hcop (le_trans (le_max_left _ _) hl) hlog hC hJC hchi
  have hJ1 : 1 ≤ LarsenShiftedCarmichael.carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 :=
    one_le_pow₀ (le_trans (le_max_right _ _) hl)
  set J := LarsenShiftedCarmichael.carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 with hJdef
  have hpos : 0 < (C.powersetCard J).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hJC
  have hexp : Real.exp (-((J : ℕ) : ℝ) / 32) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
    linarith
  obtain ⟨T, hT, hgood⟩ := P246fPiece.exists_good (C.powersetCard J) _ _ hexp hpos hpool
  rw [not_not] at hgood
  obtain ⟨A, hA, -, hAw, hA1, hAτ⟩ := hgood τ hsq hτ2
  rw [Finset.mem_powerset] at hA
  rw [Finset.mem_powersetCard] at hT
  have hAC : A ⊆ C := hA.trans hT.1
  have hAJ : A.card ≤ J := by
    rw [← hT.2]
    exact Finset.card_le_card hA
  obtain ⟨s, hs, Tf, hTf, hTd, hTA, mo, hmo, hmod⟩ := h46 A hAC hAJ τ hτk
  have hBfi : ∀ i, Bf (Tf i) ⊆ Tf i ∧ (∏ p ∈ Bf (Tf i), p) ≡ 1 [MOD ∏ q ∈ Q₁ ∪ Q₂, q] ∧
      (Bf (Tf i)).card ≡ 0 [MOD ℓ₀] := fun i => hBf (Tf i) (hTf i)
  have hTi : ∀ i, Tf i ⊆ C ∧ (Tf i).card = J := fun i => Finset.mem_powersetCard.1 (hTf i)
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = Finset.univ.biUnion fun i => Bf (Tf i) := ⟨_, rfl⟩
  have hpd : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint fun i => Bf (Tf i) := by
    intro i _ i' _ hii'
    exact Finset.disjoint_of_subset_left (hBfi i).1
      (Finset.disjoint_of_subset_right (hBfi i').1 (hTd i i' hii'))
  have hAU : Disjoint A U := by
    rw [hU, Finset.disjoint_biUnion_right]
    intro i _
    exact Finset.disjoint_of_subset_right (hBfi i).1 (hTA i).symm
  have hprod : ∏ p ∈ A ∪ U, p = (∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (Tf i), p := by
    rw [Finset.prod_union hAU, hU, Finset.prod_biUnion hpd]
  have hcard : (A ∪ U).card = A.card + ∑ i, (Bf (Tf i)).card := by
    rw [Finset.card_union_of_disjoint hAU, hU, Finset.card_biUnion hpd]
  have hL : ∏ q ∈ Q₁ ∪ Q₂, q = (∏ q ∈ Q₁, q) * ∏ q ∈ Q₂, q := Finset.prod_union hdisj
  have hB1 : ∀ i, (∏ p ∈ Bf (Tf i), p) ≡ 1 [MOD ∏ q ∈ Q₁, q] := fun i =>
    Nat.ModEq.of_dvd (by rw [hL]; exact dvd_mul_right _ _) (hBfi i).2.1
  have hB2 : ∀ i, (∏ p ∈ Bf (Tf i), p) ≡ 1 [MOD ∏ q ∈ Q₂, q] := fun i =>
    Nat.ModEq.of_dvd (by rw [hL]; exact dvd_mul_left _ _) (hBfi i).2.1
  refine ⟨A ∪ U, ?_, ?_, ?_, ?_, ?_, mo, hmo, ?_⟩
  · intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact hAC h
    · rw [hU] at h
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
      exact (hTi i).1 ((hBfi i).1 hi)
  · rw [hcard]
    have h1 : ∑ i, (Bf (Tf i)).card ≤ ∑ _i : Fin s, J := Finset.sum_le_sum fun i _ => by
      rw [← (hTi i).2]
      exact Finset.card_le_card (hBfi i).1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : s + 1 ≤ Hmax := hs
    calc A.card + ∑ i, (Bf (Tf i)).card ≤ J + s * J := by omega
      _ = (s + 1) * J := by ring
      _ ≤ Hmax * J := Nat.mul_le_mul_right _ h2
  · rw [hprod]
    have := hA1.mul (Nat.ModEq.prod_one fun i (_ : i ∈ (Finset.univ : Finset (Fin s))) => hB1 i)
    rwa [mul_one] at this
  · rw [hprod]
    have := hAτ.mul (Nat.ModEq.prod_one fun i (_ : i ∈ (Finset.univ : Finset (Fin s))) => hB2 i)
    rwa [mul_one] at this
  · rw [hcard]
    have := hAw.add (Nat.ModEq.sum_zero fun i (_ : i ∈ (Finset.univ : Finset (Fin s))) => (hBfi i).2.2)
    rwa [add_zero] at this
  · rw [hprod]
    exact hmod
