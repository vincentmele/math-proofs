/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.tuples_prescribed_product`, Prove2Me theorem 1128b439-e92b-5add-8b17-ccb16299b1de
  https://prove2.me/theorems/1128b439-e92b-5add-8b17-ccb16299b1de
Submission 10c66c55-68ab-4200-91a6-8dc604212991 by vincentmele,
  submitted 2026-12-23 04:01 UTC, accepted 2026-12-23 04:03 UTC.
Statement by vincentmele, published 2026-12-22 21:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 04:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_tuples_prescribed_product`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_CarmichaelShort_exact_moment
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



private def ExactMomentStatement : Prop :=
  ∀ (Q : ℕ), 2 ≤ Q → ∀ (X : ℝ) (P' : Finset ℕ), (∀ p ∈ P', p.Prime ∧ ¬ p ∣ Q ∧ (p : ℝ) ≤ X) →
    ∀ (r : ℕ), 1 ≤ r → X ^ r < Q →
    ∑ ϑ : DirichletCharacter ℂ Q, ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (2 * r) ≤
      (Nat.totient Q : ℝ) * (r.factorial : ℝ) * (P'.card : ℝ) ^ r


private theorem p5_orth_count {Q : ℕ} [NeZero Q] {s k : ℕ} (qs : Fin k → ℕ) (g : ZMod Q) (hg : IsUnit g)
    (𝒯 : Finset (Fin s → ℕ)) :
    (Nat.totient Q : ℂ) * (((𝒯 ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun x => (((∏ i, x.1 i) * ∏ j ∈ x.2, qs j : ℕ) : ZMod Q) = g)).card : ℂ) =
      ∑ ϑ : DirichletCharacter ℂ Q, ϑ g⁻¹ * (∑ t ∈ 𝒯, ∏ i, ϑ (t i : ZMod Q)) *
        ∏ j, (1 + ϑ (qs j : ZMod Q)) := by
  classical
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  have h1 : ∀ x ∈ 𝒯 ×ˢ (Finset.univ : Finset (Fin k)).powerset,
      (Nat.totient Q : ℂ) * ((if (((∏ i, x.1 i) * ∏ j ∈ x.2, qs j : ℕ) : ZMod Q) = g then 1 else 0 : ℕ) : ℂ)
        = ∑ ϑ : DirichletCharacter ℂ Q, ϑ g⁻¹ * ϑ ((((∏ i, x.1 i) * ∏ j ∈ x.2, qs j : ℕ) : ZMod Q)) := by
    intro x _
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hg]
    by_cases h : (((∏ i, x.1 i) * ∏ j ∈ x.2, qs j : ℕ) : ZMod Q) = g
    · simp [h]
    · rw [if_neg h, if_neg (fun e => h e.symm)]
      simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ϑ _
  have hA : ∀ (t : Fin s → ℕ) (I : Finset (Fin k)),
      ϑ ((((∏ i, t i) * ∏ j ∈ I, qs j : ℕ) : ZMod Q)) =
        (∏ i, ϑ (t i : ZMod Q)) * ∏ j ∈ I, ϑ (qs j : ZMod Q) := by
    intro t I; push_cast; rw [map_mul, map_prod, map_prod]
  rw [← Finset.mul_sum, Finset.sum_product, mul_assoc]
  congr 1
  simp only [hA]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.prod_one_add]

private theorem p5_tuple_main {Q : ℕ} (s : ℕ) (P' : Finset ℕ) (ϑ : DirichletCharacter ℂ Q) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin s => P'), ∏ i, ϑ (t i : ZMod Q) =
      (∑ p ∈ P', ϑ (p : ZMod Q)) ^ s := by
  have := Finset.prod_univ_sum (fun _ : Fin s => P') (fun _ p => ϑ (p : ZMod Q))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

private theorem p5_tuple_diag {Q : ℕ} {s : ℕ} (P' : Finset ℕ) (ϑ : DirichletCharacter ℂ Q)
    (i i' : Fin s) (hii : i ≠ i') :
    ∑ t ∈ (Fintype.piFinset (fun _ : Fin s => P')).filter (fun t => t i = t i'),
        ∏ j, ϑ (t j : ZMod Q)
      = (∑ p ∈ P', ϑ (p : ZMod Q) ^ 2) * (∑ p ∈ P', ϑ (p : ZMod Q)) ^ (s - 2) := by
  classical
  set T := Fintype.piFinset (fun _ : Fin s => P') with hT
  rw [Finset.sum_filter]
  let G : ℕ → Fin s → ℕ → ℂ := fun p j x =>
    if j = i ∨ j = i' then (if x = p then ϑ (x : ZMod Q) else 0) else ϑ (x : ZMod Q)
  have h1 : ∀ t ∈ T, (if t i = t i' then ∏ j, ϑ (t j : ZMod Q) else 0) =
      ∑ p ∈ P', ∏ j, G p j (t j) := by
    intro t ht
    have hti : t i ∈ P' := Fintype.mem_piFinset.1 ht i
    have key : ∀ p, ∏ j, G p j (t j) =
        if t i = p ∧ t i' = p then ∏ j, ϑ (t j : ZMod Q) else 0 := by
      intro p
      by_cases h : t i = p ∧ t i' = p
      · rw [if_pos h]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j = i ∨ j = i'
        · simp only [G, if_pos hj]
          rcases hj with rfl | rfl
          · rw [if_pos h.1]
          · rw [if_pos h.2]
        · simp only [G, if_neg hj]
      · rw [if_neg h]
        rw [not_and_or] at h
        rcases h with h | h
        · apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [G, h]
        · apply Finset.prod_eq_zero (Finset.mem_univ i')
          simp [G, h, hii.symm]
    rw [Finset.sum_congr rfl (fun p _ => key p)]
    by_cases h : t i = t i'
    · rw [if_pos h, Finset.sum_eq_single (t i)]
      · rw [if_pos ⟨rfl, h.symm⟩]
      · intro p _ hp
        rw [if_neg]
        rintro ⟨h1, _⟩
        exact hp h1.symm
      · intro hn; exact absurd hti hn
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro p _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact h (h1.trans h2.symm)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hc : (Finset.univ.filter (fun j : Fin s => j = i ∨ j = i')).card = 2 := by
    have : (Finset.univ.filter (fun j : Fin s => j = i ∨ j = i')) = {i, i'} := by
      ext j; simp
    rw [this, Finset.card_pair hii]
  have hc2 : (Finset.univ.filter (fun j : Fin s => ¬ (j = i ∨ j = i'))).card = s - 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
      (fun j : Fin s => j = i ∨ j = i')
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  have h2 : ∀ p ∈ P', ∑ t ∈ T, ∏ j, G p j (t j) =
      ϑ (p : ZMod Q) ^ 2 * (∑ p ∈ P', ϑ (p : ZMod Q)) ^ (s - 2) := by
    intro p hp
    have := Finset.prod_univ_sum (fun _ : Fin s => P') (fun j x => G p j x)
    rw [← this]
    have h3 : ∀ j, ∑ x ∈ P', G p j x =
        if j = i ∨ j = i' then ϑ (p : ZMod Q) else ∑ x ∈ P', ϑ (x : ZMod Q) := by
      intro j
      by_cases hj : j = i ∨ j = i'
      · simp [G, hj, hp]
      · simp [G, hj]
    rw [Finset.prod_congr rfl (fun j _ => h3 j), Finset.prod_ite, Finset.prod_const,
      Finset.prod_const, hc, hc2]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]


private theorem p5_norm_S_le {Q : ℕ} (P' : Finset ℕ) (ϑ : DirichletCharacter ℂ Q) :
    ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ≤ (P'.card : ℝ) := by
  calc ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ≤ ∑ p ∈ P', ‖ϑ (p : ZMod Q)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ P', (1 : ℝ) := Finset.sum_le_sum (fun p _ => DirichletCharacter.norm_le_one ϑ _)
    _ = (P'.card : ℝ) := by simp

private theorem p5_moment_tail {Q : ℕ} [NeZero Q] (hM : ExactMomentStatement) (hQ : 2 ≤ Q) (X : ℝ)
    (P' : Finset ℕ) (hP' : ∀ p ∈ P', p.Prime ∧ ¬ p ∣ Q ∧ (p : ℝ) ≤ X) (t₁ : ℝ) (ht₁ : 0 < t₁)
    (ht₁' : t₁ ≤ 1) (𝒳 : Finset (DirichletCharacter ℂ Q))
    (h𝒳 : ∀ ϑ : DirichletCharacter ℂ Q, ϑ ≠ 1 → ϑ ∉ 𝒳 →
      ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ≤ t₁ * P'.card)
    (r s σ : ℕ) (hr : 1 ≤ r) (hs : 2 * r + 2 ≤ s) (hσ : s - 2 ≤ σ) (hXr : X ^ r < Q)
    (ht : t₁ ^ (s - 2 - 2 * r) * ((Nat.totient Q : ℝ) * r.factorial / (P'.card : ℝ) ^ r) ≤ 1 / 8)
    (hN : 0 < (P'.card : ℝ)) :
    ∑ ϑ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)) \ 𝒳,
        ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ σ ≤ (P'.card : ℝ) ^ σ / 8 := by
  classical
  set N : ℝ := (P'.card : ℝ) with hNdef
  have hmom := hM Q hQ X P' hP' r hr hXr
  have hσr : 2 * r ≤ σ := by omega
  have step : ∀ ϑ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)) \ 𝒳,
      ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ σ ≤
        (t₁ * N) ^ (σ - 2 * r) * ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (2 * r) := by
    intro ϑ hϑ
    rw [Finset.mem_sdiff, Finset.mem_erase] at hϑ
    have hb := h𝒳 ϑ hϑ.1.1 hϑ.2
    have : ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ σ =
        ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (σ - 2 * r) * ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (2 * r) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (norm_nonneg _) hb _
  calc ∑ ϑ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)) \ 𝒳,
        ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ σ
      ≤ ∑ ϑ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)) \ 𝒳,
        (t₁ * N) ^ (σ - 2 * r) * ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (2 * r) :=
        Finset.sum_le_sum step
    _ = (t₁ * N) ^ (σ - 2 * r) * ∑ ϑ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)) \ 𝒳,
        ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (2 * r) := by rw [Finset.mul_sum]
    _ ≤ (t₁ * N) ^ (σ - 2 * r) * ((Nat.totient Q : ℝ) * (r.factorial : ℝ) * N ^ r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)) hmom
    _ = t₁ ^ (σ - 2 * r) * (N ^ σ * ((Nat.totient Q : ℝ) * r.factorial / N ^ r)) := by
        have : N ^ σ = N ^ (σ - 2 * r) * N ^ r * N ^ r := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [mul_pow, this]
        field_simp
    _ ≤ t₁ ^ (s - 2 - 2 * r) * (N ^ σ * ((Nat.totient Q : ℝ) * r.factorial / N ^ r)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_of_le_one ht₁.le ht₁' (by omega)
    _ = N ^ σ * (t₁ ^ (s - 2 - 2 * r) * ((Nat.totient Q : ℝ) * r.factorial / N ^ r)) := by ring
    _ ≤ N ^ σ * (1 / 8) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = N ^ σ / 8 := by ring

private theorem p5_core {Q : ℕ} [NeZero Q] (hM : ExactMomentStatement) (hQ : 2 ≤ Q) (X : ℝ)
    (P' : Finset ℕ) (hP' : ∀ p ∈ P', p.Prime ∧ ¬ p ∣ Q ∧ (p : ℝ) ≤ X)
    {k : ℕ} (qs : Fin k → ℕ) (hq : ∀ j, IsUnit (qs j : ZMod Q))
    (t₁ : ℝ) (ht₁ : 0 < t₁) (ht₁' : t₁ ≤ 1) (𝒳 : Finset (DirichletCharacter ℂ Q))
    (h𝒳1 : ∀ ϑ ∈ 𝒳, ϑ ≠ 1)
    (h𝒳 : ∀ ϑ : DirichletCharacter ℂ Q, ϑ ≠ 1 → ϑ ∉ 𝒳 →
      ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ≤ t₁ * P'.card)
    (h𝒳' : ∑ ϑ ∈ 𝒳, ∏ j, ‖(1 + ϑ (qs j : ZMod Q)) / 2‖ ≤ 1 / 8)
    (r s : ℕ) (hr : 1 ≤ r) (hs : 2 * r + 2 ≤ s) (hXr : X ^ r < Q)
    (ht : t₁ ^ (s - 2 - 2 * r) * ((Nat.totient Q : ℝ) * r.factorial / (P'.card : ℝ) ^ r) ≤ 1 / 8)
    (hN : 0 < (P'.card : ℝ))
    (g : ZMod Q) (hg : IsUnit g)
    (Φ : DirichletCharacter ℂ Q → ℂ) (a σ : ℕ) (hσ : s - 2 ≤ σ)
    (hΦ1 : Φ 1 = (P'.card : ℂ) ^ (a + σ))
    (hΦ : ∀ ϑ : DirichletCharacter ℂ Q, ϑ ≠ 1 →
      ‖Φ ϑ‖ ≤ (P'.card : ℝ) ^ a * ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ σ) :
    ‖∑ ϑ : DirichletCharacter ℂ Q, ϑ g⁻¹ * Φ ϑ * ∏ j, (1 + ϑ (qs j : ZMod Q))
        - (2 : ℂ) ^ k * (P'.card : ℂ) ^ (a + σ)‖ ≤ (1 / 4) * 2 ^ k * (P'.card : ℝ) ^ (a + σ) := by
  classical
  set N : ℝ := (P'.card : ℝ) with hNdef
  set f : DirichletCharacter ℂ Q → ℂ := fun ϑ => ϑ g⁻¹ * Φ ϑ * ∏ j, (1 + ϑ (qs j : ZMod Q)) with hf
  have hginv : IsUnit g⁻¹ := IsUnit.of_mul_eq_one g (ZMod.inv_mul_of_unit g hg)
  have hf1 : f 1 = (2 : ℂ) ^ k * (P'.card : ℂ) ^ (a + σ) := by
    simp only [hf]
    rw [MulChar.one_apply hginv, hΦ1]
    have : ∀ j, (1 : DirichletCharacter ℂ Q) (qs j : ZMod Q) = 1 := fun j => MulChar.one_apply (hq j)
    simp only [this]
    simp [one_add_one_eq_two]
    ring
  have hsub : 𝒳 ⊆ Finset.univ.erase (1 : DirichletCharacter ℂ Q) :=
    fun ϑ hϑ => Finset.mem_erase.2 ⟨h𝒳1 ϑ hϑ, Finset.mem_univ _⟩
  have hsplit : ∑ ϑ : DirichletCharacter ℂ Q, f ϑ =
      f 1 + (∑ ϑ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)) \ 𝒳, f ϑ + ∑ ϑ ∈ 𝒳, f ϑ) := by
    rw [Finset.sum_sdiff hsub, Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  show ‖∑ ϑ : DirichletCharacter ℂ Q, f ϑ - (2 : ℂ) ^ k * (P'.card : ℂ) ^ (a + σ)‖ ≤ _
  rw [hsplit, hf1, add_sub_cancel_left]
  -- norm of the product factor
  have hprod : ∀ ϑ : DirichletCharacter ℂ Q,
      ‖∏ j, (1 + ϑ (qs j : ZMod Q))‖ = 2 ^ k * ∏ j, ‖(1 + ϑ (qs j : ZMod Q)) / 2‖ := by
    intro ϑ
    rw [norm_prod]
    have : ∀ j, ‖1 + ϑ (qs j : ZMod Q)‖ = 2 * ‖(1 + ϑ (qs j : ZMod Q)) / 2‖ := by
      intro j; rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp]; ring
    rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_mul_distrib]
    simp
  have hprod2 : ∀ ϑ : DirichletCharacter ℂ Q, ‖∏ j, (1 + ϑ (qs j : ZMod Q))‖ ≤ 2 ^ k := by
    intro ϑ
    rw [norm_prod]
    calc ∏ j, ‖1 + ϑ (qs j : ZMod Q)‖ ≤ ∏ _j : Fin k, (2 : ℝ) := by
          apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          intro j _
          calc ‖1 + ϑ (qs j : ZMod Q)‖ ≤ ‖(1 : ℂ)‖ + ‖ϑ (qs j : ZMod Q)‖ := norm_add_le _ _
            _ ≤ 1 + 1 := by
              rw [norm_one]; exact add_le_add_right (DirichletCharacter.norm_le_one ϑ _) _
            _ = 2 := by norm_num
      _ = 2 ^ k := by simp
  have hfnorm : ∀ ϑ ∈ (Finset.univ : Finset (DirichletCharacter ℂ Q)), ϑ ≠ 1 →
      ‖f ϑ‖ ≤ N ^ a * ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ σ * ‖∏ j, (1 + ϑ (qs j : ZMod Q))‖ := by
    intro ϑ _ hϑ
    simp only [hf]
    rw [norm_mul, norm_mul]
    apply mul_le_mul _ le_rfl (norm_nonneg _) (by positivity)
    calc ‖ϑ g⁻¹‖ * ‖Φ ϑ‖ ≤ 1 * ‖Φ ϑ‖ :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one ϑ _) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hΦ ϑ hϑ
  -- the non-exceptional part
  have hrest := p5_moment_tail hM hQ X P' hP' t₁ ht₁ ht₁' 𝒳 h𝒳 r s σ hr hs hσ hXr ht hN
  have hB : ‖∑ ϑ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)) \ 𝒳, f ϑ‖ ≤
      2 ^ k * N ^ a * (N ^ σ / 8) := by
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ ϑ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)) \ 𝒳, ‖f ϑ‖
        ≤ ∑ ϑ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)) \ 𝒳,
          2 ^ k * N ^ a * ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ σ := by
          apply Finset.sum_le_sum
          intro ϑ hϑ
          rw [Finset.mem_sdiff, Finset.mem_erase] at hϑ
          refine le_trans (hfnorm ϑ (Finset.mem_univ _) hϑ.1.1) ?_
          have := hprod2 ϑ
          calc N ^ a * ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ σ * ‖∏ j, (1 + ϑ (qs j : ZMod Q))‖
              ≤ N ^ a * ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ σ * 2 ^ k :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
      _ = 2 ^ k * N ^ a * ∑ ϑ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)) \ 𝒳,
          ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ σ := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hrest (by positivity)
  have hA : ‖∑ ϑ ∈ 𝒳, f ϑ‖ ≤ 2 ^ k * N ^ (a + σ) * (1 / 8) := by
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ ϑ ∈ 𝒳, ‖f ϑ‖ ≤ ∑ ϑ ∈ 𝒳, 2 ^ k * N ^ (a + σ) * ∏ j, ‖(1 + ϑ (qs j : ZMod Q)) / 2‖ := by
          apply Finset.sum_le_sum
          intro ϑ hϑ
          refine le_trans (hfnorm ϑ (Finset.mem_univ _) (h𝒳1 ϑ hϑ)) ?_
          rw [hprod ϑ]
          have hS : ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ σ ≤ N ^ σ :=
            pow_le_pow_left₀ (norm_nonneg _) (p5_norm_S_le P' ϑ) _
          have h0 : 0 ≤ ∏ j, ‖(1 + ϑ (qs j : ZMod Q)) / 2‖ :=
            Finset.prod_nonneg (fun _ _ => norm_nonneg _)
          calc N ^ a * ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ σ *
                (2 ^ k * ∏ j, ‖(1 + ϑ (qs j : ZMod Q)) / 2‖)
              ≤ N ^ a * N ^ σ * (2 ^ k * ∏ j, ‖(1 + ϑ (qs j : ZMod Q)) / 2‖) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hS (by positivity)
            _ = _ := by rw [pow_add]; ring
      _ = 2 ^ k * N ^ (a + σ) * ∑ ϑ ∈ 𝒳, ∏ j, ‖(1 + ϑ (qs j : ZMod Q)) / 2‖ := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left h𝒳' (by positivity)
  calc ‖∑ ϑ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)) \ 𝒳, f ϑ + ∑ ϑ ∈ 𝒳, f ϑ‖
      ≤ ‖∑ ϑ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ Q)) \ 𝒳, f ϑ‖ + ‖∑ ϑ ∈ 𝒳, f ϑ‖ :=
        norm_add_le _ _
    _ ≤ 2 ^ k * N ^ a * (N ^ σ / 8) + 2 ^ k * N ^ (a + σ) * (1 / 8) := add_le_add hB hA
    _ = (1 / 4) * 2 ^ k * N ^ (a + σ) := by rw [pow_add]; ring


private theorem p5_real_of_complex (x y z : ℝ) (h : ‖(x : ℂ) - (y : ℂ)‖ ≤ z) : |x - y| ≤ z := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

private theorem p5_pairs_card (s : ℕ) :
    2 * ((Finset.univ : Finset (Fin s × Fin s)).filter (fun x => x.1 < x.2)).card ≤ s * s := by
  classical
  have h1 : ((Finset.univ : Finset (Fin s × Fin s)).filter (fun x => x.1 < x.2)).card =
      ((Finset.univ : Finset (Fin s × Fin s)).filter (fun x => x.2 < x.1)).card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · intro x hx; simpa using hx
    · intro x hx; simpa using hx
    · intro x _; simp
    · intro x _; simp
  have h2 : Disjoint ((Finset.univ : Finset (Fin s × Fin s)).filter (fun x => x.1 < x.2))
      ((Finset.univ : Finset (Fin s × Fin s)).filter (fun x => x.2 < x.1)) := by
    rw [Finset.disjoint_filter]
    intro x _ h h'
    exact lt_asymm h h'
  have h3 := Finset.card_le_univ (((Finset.univ : Finset (Fin s × Fin s)).filter (fun x => x.1 < x.2)) ∪
      ((Finset.univ : Finset (Fin s × Fin s)).filter (fun x => x.2 < x.1)))
  rw [Finset.card_union_of_disjoint h2, Fintype.card_prod, Fintype.card_fin] at h3
  omega

private theorem p5_unit_of_prime {Q p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ Q) : IsUnit (p : ZMod Q) := by
  rw [ZMod.isUnit_iff_coprime]
  exact (Nat.Prime.coprime_iff_not_dvd hp).2 hnd

private theorem p5_S_one {Q : ℕ} (P' : Finset ℕ) (hP : ∀ p ∈ P', IsUnit (p : ZMod Q)) (e : ℕ) :
    ∑ p ∈ P', (1 : DirichletCharacter ℂ Q) (p : ZMod Q) ^ e = (P'.card : ℂ) := by
  rw [Finset.sum_congr rfl (fun p hp => by rw [MulChar.one_apply (hP p hp), one_pow])]
  simp


private theorem solution_of (hM : ExactMomentStatement) (Q : ℕ) (hQ : 2 ≤ Q) (X : ℝ) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ ¬ p ∣ Q ∧ (p : ℝ) ≤ X)
    (k : ℕ) (qs : Fin k → ℕ) (hqi : Function.Injective qs)
    (hqs : ∀ j, (qs j).Prime ∧ ¬ qs j ∣ Q ∧ qs j ∉ P')
    (t₁ : ℝ) (ht₁ : 0 < t₁) (ht₁' : t₁ ≤ 1) (𝒳 : Finset (DirichletCharacter ℂ Q))
    (h𝒳1 : ∀ ϑ ∈ 𝒳, ϑ ≠ 1)
    (h𝒳 : ∀ ϑ : DirichletCharacter ℂ Q, ϑ ≠ 1 → ϑ ∉ 𝒳 → ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ≤ t₁ * P'.card)
    (h𝒳' : ∑ ϑ ∈ 𝒳, ∏ j, ‖(1 + ϑ (qs j : ZMod Q)) / 2‖ ≤ 1 / 8)
    (r s : ℕ) (hr : 1 ≤ r) (hs : 2 * r + 2 ≤ s) (hXr : X ^ r < Q)
    (ht : t₁ ^ (s - 2 - 2 * r) * ((Nat.totient Q : ℝ) * r.factorial / (P'.card : ℝ) ^ r) ≤ 1 / 8)
    (hsN : (s : ℝ) ^ 2 ≤ P'.card) (g : ℤ) (hg : IsCoprime g (Q : ℤ)) :
    ∃ ps : Fin s → ℕ, Function.Injective ps ∧ (∀ i, ps i ∈ P') ∧
      ∃ I : Finset (Fin k), ((((∏ i, ps i) * ∏ j ∈ I, qs j : ℕ) : ℤ) : ZMod Q) = (g : ZMod Q) := by
  classical
  haveI : NeZero Q := ⟨by omega⟩
  set N : ℝ := (P'.card : ℝ) with hNdef
  have hs4 : 4 ≤ s := by omega
  have hs4' : (4 : ℝ) ≤ s := by exact_mod_cast hs4
  have hN16 : (16 : ℝ) ≤ N := by nlinarith
  have hNpos : 0 < N := by linarith
  have hgu : IsUnit (g : ZMod Q) := by
    obtain ⟨a, b, hab⟩ := hg
    have := congrArg (Int.cast : ℤ → ZMod Q) hab
    push_cast at this
    simp only [ZMod.natCast_self, mul_zero, add_zero] at this
    exact IsUnit.of_mul_eq_one (a : ZMod Q) (by rw [mul_comm]; exact this)
  have hPu : ∀ p ∈ P', IsUnit (p : ZMod Q) := fun p hp =>
    p5_unit_of_prime (hP' p hp).1 (hP' p hp).2.1
  have hqu : ∀ j, IsUnit (qs j : ZMod Q) := fun j => p5_unit_of_prime (hqs j).1 (hqs j).2.1
  have hφ : (0 : ℝ) < (Nat.totient Q : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (by omega)
  set T : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ : Fin s => P') with hT
  set U : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset with hU
  set cond : (Fin s → ℕ) × Finset (Fin k) → Prop :=
    fun x => (((∏ i, x.1 i) * ∏ j ∈ x.2, qs j : ℕ) : ZMod Q) = (g : ZMod Q) with hcond
  set A : ℝ := 2 ^ k * N ^ s with hA
  have hApos : 0 < A := by positivity
  -- main count
  have hmain : |(Nat.totient Q : ℝ) * (((T ×ˢ U).filter cond).card : ℝ) - A| ≤ (1 / 4) * 2 ^ k * N ^ s := by
    apply p5_real_of_complex
    have h1 := p5_orth_count (Q := Q) qs (g : ZMod Q) hgu T
    simp only [hT, p5_tuple_main] at h1
    have h2 := p5_core hM hQ X P' hP' qs hqu t₁ ht₁ ht₁' 𝒳 h𝒳1 h𝒳 h𝒳' r s hr hs hXr ht hNpos
      (g : ZMod Q) hgu (fun ϑ => (∑ p ∈ P', ϑ (p : ZMod Q)) ^ s) 0 s (by omega)
      (by
        simp only [zero_add]
        rw [Finset.sum_congr rfl (fun p hp => by rw [MulChar.one_apply (hPu p hp)])]
        simp)
      (by
        intro ϑ _
        rw [norm_pow, pow_zero, one_mul])
    push_cast
    simp only [hT, hU, hcond] at h1 ⊢
    rw [h1]
    simpa [hA, hNdef] using h2
  -- repeated pairs
  set pairs : Finset (Fin s × Fin s) := (Finset.univ : Finset (Fin s × Fin s)).filter (fun x => x.1 < x.2) with hpairs
  have hdiag : ∀ x ∈ pairs, (Nat.totient Q : ℝ) *
      ((((T.filter (fun t => t x.1 = t x.2)) ×ˢ U).filter cond).card : ℝ) * N ≤ (5 / 4) * A := by
    intro x hx
    have hxlt : x.1 < x.2 := by simpa [hpairs] using hx
    have hne : x.1 ≠ x.2 := ne_of_lt hxlt
    have h1 := p5_orth_count (Q := Q) qs (g : ZMod Q) hgu (T.filter (fun t => t x.1 = t x.2))
    simp only [hT, p5_tuple_diag P' _ x.1 x.2 hne] at h1
    have hb : |(Nat.totient Q : ℝ) * ((((T.filter (fun t => t x.1 = t x.2)) ×ˢ U).filter cond).card : ℝ)
        - 2 ^ k * N ^ (1 + (s - 2))| ≤ (1 / 4) * 2 ^ k * N ^ (1 + (s - 2)) := by
      apply p5_real_of_complex
      have h2 := p5_core hM hQ X P' hP' qs hqu t₁ ht₁ ht₁' 𝒳 h𝒳1 h𝒳 h𝒳' r s hr hs hXr ht hNpos
        (g : ZMod Q) hgu
        (fun ϑ => (∑ p ∈ P', ϑ (p : ZMod Q) ^ 2) * (∑ p ∈ P', ϑ (p : ZMod Q)) ^ (s - 2)) 1 (s - 2)
        le_rfl
        (by
          have e1 := p5_S_one P' hPu 1
          simp only [pow_one] at e1
          rw [p5_S_one P' hPu 2, e1, pow_add, pow_one])
        (by
          intro ϑ _
          rw [norm_mul, norm_pow, pow_one]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc ‖∑ p ∈ P', ϑ (p : ZMod Q) ^ 2‖ ≤ ∑ p ∈ P', ‖ϑ (p : ZMod Q) ^ 2‖ := norm_sum_le _ _
            _ ≤ ∑ _p ∈ P', (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro p _
                rw [norm_pow]
                exact pow_le_one₀ (norm_nonneg _) (DirichletCharacter.norm_le_one ϑ _)
            _ = N := by simp [hNdef])
      push_cast
      simp only [hT, hU, hcond] at h1 ⊢
      rw [h1]
      simpa [hNdef] using h2
    have hb2 := (abs_le.1 hb).2
    have hNN : N ^ (1 + (s - 2)) * N = N ^ s := by
      rw [← pow_succ]; congr 1; omega
    calc (Nat.totient Q : ℝ) * ((((T.filter (fun t => t x.1 = t x.2)) ×ˢ U).filter cond).card : ℝ) * N
        ≤ (2 ^ k * N ^ (1 + (s - 2)) + (1 / 4) * 2 ^ k * N ^ (1 + (s - 2))) * N := by
          apply mul_le_mul_of_nonneg_right _ hNpos.le
          linarith
      _ = (5 / 4) * A := by rw [hA, ← hNN]; ring
  have hP2 : 2 * pairs.card ≤ s * s := p5_pairs_card s
  set Ball : Finset ((Fin s → ℕ) × Finset (Fin k)) := (T ×ˢ U).filter cond with hBall
  have hsplit : Ball.card = (Ball.filter (fun x => Function.Injective x.1)).card +
      (Ball.filter (fun x => ¬ Function.Injective x.1)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hsub : Ball.filter (fun x => ¬ Function.Injective x.1) ⊆
      pairs.biUnion (fun x => ((T.filter (fun t => t x.1 = t x.2)) ×ˢ U).filter cond) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨hyB, hyn⟩ := hy
    rw [hBall, Finset.mem_filter, Finset.mem_product] at hyB
    obtain ⟨⟨hyT, hyU⟩, hyc⟩ := hyB
    have : ∃ a b, y.1 a = y.1 b ∧ a ≠ b := by
      by_contra hcon
      push Not at hcon
      exact hyn (fun a b hab => hcon a b hab)
    obtain ⟨a, b, hab, hne⟩ := this
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(a, b), by simp [hpairs, h], ?_⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hyT, hab⟩, hyU⟩, hyc⟩
    · refine ⟨(b, a), by simp [hpairs, h], ?_⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hyT, hab.symm⟩, hyU⟩, hyc⟩
  have hbadcard : (Ball.filter (fun x => ¬ Function.Injective x.1)).card ≤
      ∑ x ∈ pairs, (((T.filter (fun t => t x.1 = t x.2)) ×ˢ U).filter cond).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hbadR : (Nat.totient Q : ℝ) * ((Ball.filter (fun x => ¬ Function.Injective x.1)).card : ℝ) * N
      ≤ pairs.card * ((5 / 4) * A) := by
    have h1 : ((Ball.filter (fun x => ¬ Function.Injective x.1)).card : ℝ) ≤
        ((∑ x ∈ pairs, (((T.filter (fun t => t x.1 = t x.2)) ×ˢ U).filter cond).card : ℕ) : ℝ) :=
      Nat.cast_le.2 hbadcard
    rw [Nat.cast_sum] at h1
    calc (Nat.totient Q : ℝ) * ((Ball.filter (fun x => ¬ Function.Injective x.1)).card : ℝ) * N
        ≤ (Nat.totient Q : ℝ) * (∑ x ∈ pairs,
          ((((T.filter (fun t => t x.1 = t x.2)) ×ˢ U).filter cond).card : ℝ)) * N := by
          apply mul_le_mul_of_nonneg_right _ hNpos.le
          exact mul_le_mul_of_nonneg_left h1 hφ.le
      _ = ∑ x ∈ pairs, (Nat.totient Q : ℝ) *
          ((((T.filter (fun t => t x.1 = t x.2)) ×ˢ U).filter cond).card : ℝ) * N := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ _x ∈ pairs, (5 / 4) * A := Finset.sum_le_sum hdiag
      _ = pairs.card * ((5 / 4) * A) := by simp
  have hpairsR : (2 : ℝ) * pairs.card ≤ N := by
    have : (2 * pairs.card : ℝ) ≤ (s : ℝ) * s := by exact_mod_cast hP2
    nlinarith [hsN]
  have hBallR : (3 / 4) * A ≤ (Nat.totient Q : ℝ) * (Ball.card : ℝ) := by
    have := (abs_le.1 hmain).1
    rw [hA]
    linarith
  have hsplitR : (Ball.card : ℝ) = ((Ball.filter (fun x => Function.Injective x.1)).card : ℝ) +
      ((Ball.filter (fun x => ¬ Function.Injective x.1)).card : ℝ) := by exact_mod_cast hsplit
  have hBnn : (0 : ℝ) ≤ ((Ball.filter (fun x => ¬ Function.Injective x.1)).card : ℝ) := Nat.cast_nonneg _
  have hbad : (Nat.totient Q : ℝ) * ((Ball.filter (fun x => ¬ Function.Injective x.1)).card : ℝ)
      ≤ (5 / 8) * A := by
    have h1 : (Nat.totient Q : ℝ) * ((Ball.filter (fun x => ¬ Function.Injective x.1)).card : ℝ) * N
        ≤ ((5 / 8) * A) * N := by
      calc _ ≤ pairs.card * ((5 / 4) * A) := hbadR
        _ ≤ (N / 2) * ((5 / 4) * A) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith
        _ = ((5 / 8) * A) * N := by ring
    exact le_of_mul_le_mul_right h1 hNpos
  have hgood : (0 : ℝ) < ((Ball.filter (fun x => Function.Injective x.1)).card : ℝ) := by
    by_contra hneg
    have hz : ((Ball.filter (fun x => Function.Injective x.1)).card : ℝ) = 0 :=
      le_antisymm (not_lt.1 hneg) (Nat.cast_nonneg _)
    rw [hsplitR, hz, zero_add] at hBallR
    linarith
  have hgoodN : 0 < (Ball.filter (fun x => Function.Injective x.1)).card := by exact_mod_cast hgood
  obtain ⟨y, hy⟩ := Finset.card_pos.1 hgoodN
  rw [Finset.mem_filter, hBall, Finset.mem_filter, Finset.mem_product] at hy
  obtain ⟨⟨⟨hyT, _⟩, hyc⟩, hyinj⟩ := hy
  refine ⟨y.1, hyinj, fun i => Fintype.mem_piFinset.1 hyT i, y.2, ?_⟩
  rw [Int.cast_natCast]
  exact hyc


theorem _root_.P2MRelease.sol_CarmichaelShort_tuples_prescribed_product (Q : ℕ) (hQ : 2 ≤ Q) (X : ℝ) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ ¬ p ∣ Q ∧ (p : ℝ) ≤ X)
    (k : ℕ) (qs : Fin k → ℕ) (hqi : Function.Injective qs)
    (hqs : ∀ j, (qs j).Prime ∧ ¬ qs j ∣ Q ∧ qs j ∉ P')
    (t₁ : ℝ) (ht₁ : 0 < t₁) (ht₁' : t₁ ≤ 1) (𝒳 : Finset (DirichletCharacter ℂ Q))
    (h𝒳1 : ∀ ϑ ∈ 𝒳, ϑ ≠ 1)
    (h𝒳 : ∀ ϑ : DirichletCharacter ℂ Q, ϑ ≠ 1 → ϑ ∉ 𝒳 → ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ≤ t₁ * P'.card)
    (h𝒳' : ∑ ϑ ∈ 𝒳, ∏ j, ‖(1 + ϑ (qs j : ZMod Q)) / 2‖ ≤ 1 / 8)
    (r s : ℕ) (hr : 1 ≤ r) (hs : 2 * r + 2 ≤ s) (hXr : X ^ r < Q)
    (ht : t₁ ^ (s - 2 - 2 * r) * ((Nat.totient Q : ℝ) * r.factorial / (P'.card : ℝ) ^ r) ≤ 1 / 8)
    (hsN : (s : ℝ) ^ 2 ≤ P'.card) (g : ℤ) (hg : IsCoprime g (Q : ℤ)) :
    ∃ ps : Fin s → ℕ, Function.Injective ps ∧ (∀ i, ps i ∈ P') ∧
      ∃ I : Finset (Fin k), ((((∏ i, ps i) * ∏ j ∈ I, qs j : ℕ) : ℤ) : ZMod Q) = (g : ZMod Q) :=
  solution_of (fun Q hQ X P' hP' r hr hXr => CarmichaelShort.exact_moment Q hQ X P' hP' r hr hXr)
    Q hQ X P' hP' k qs hqi hqs t₁ ht₁ ht₁' 𝒳 h𝒳1 h𝒳 h𝒳' r s hr hs hXr ht hsN g hg
