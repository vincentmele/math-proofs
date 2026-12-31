/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_5_4_large_sieve`, Prove2Me theorem b2e25225-981a-5bf4-b02d-54719987f302
  https://prove2.me/theorems/b2e25225-981a-5bf4-b02d-54719987f302
Submission a8ff2257-9082-4269-858e-0c2fa191a9d4 by vincentmele,
  submitted 2026-12-28 01:31 UTC, accepted 2026-12-28 01:33 UTC.
Statement by vincentmele, published 2026-12-27 17:52 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:33 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_5_4_large_sieve`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246c_card_chars
import Theorems.Thm_LarsenShiftedCarmichael_p246c_shift_data

open LarsenShiftedCarmichael

private lemma l54_norm_one {q N : ℕ} (hN : N ≠ 0) (χ : DirichletCharacter ℂ q) (hχ : χ ^ N = 1)
    {y : ZMod q} (hy : IsUnit y) : ‖χ y‖ = 1 := by
  have h : χ y ^ N = 1 := by
    have := congrArg (fun ψ : DirichletCharacter ℂ q => ψ y) hχ
    simpa [MulChar.pow_apply' _ hN, MulChar.one_apply hy] using this
  exact Complex.norm_eq_one_of_pow_eq_one h hN

private lemma l54_inv_apply {q N : ℕ} (hN : N ≠ 0) (χ : DirichletCharacter ℂ q) (hχ : χ ^ N = 1)
    {y : ZMod q} (hy : IsUnit y) : χ y⁻¹ = starRingEnd ℂ (χ y) := by
  have h1 : χ y * χ y⁻¹ = 1 := by rw [← map_mul, ZMod.mul_inv_of_unit _ hy, MulChar.map_one]
  have h2 : χ y * starRingEnd ℂ (χ y) = 1 := by
    rw [Complex.mul_conj', l54_norm_one hN χ hχ hy]; simp
  have hne : χ y ≠ 0 := by
    intro h
    rw [h] at h2
    simp at h2
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma l54_normsq_expand {q N : ℕ} (hN : N ≠ 0) (χ : DirichletCharacter ℂ q) (hχ : χ ^ N = 1)
    (P : Finset ℕ) (hu : ∀ x ∈ P, IsUnit (x : ZMod q)) :
    ((‖∑ x ∈ P, χ (x : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ P, ∑ y ∈ P, χ ((x : ZMod q) * (y : ZMod q)⁻¹) := by
  have h1 : ((‖∑ x ∈ P, χ (x : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
      (∑ x ∈ P, χ (x : ZMod q)) * starRingEnd ℂ (∑ x ∈ P, χ (x : ZMod q)) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  rw [h1, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [map_mul, l54_inv_apply hN χ hχ (hu y hy)]

private lemma l54_coprime_of_gt (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (h : ∀ ℓ ∈ q.primeFactors, m < ℓ) :
    Nat.Coprime q m := by
  apply Nat.coprime_of_dvd
  intro k hk hkq hkm
  have := h k (Nat.mem_primeFactors.2 ⟨hk, hkq, hq.ne'⟩)
  have := Nat.le_of_dvd hm hkm
  omega

private lemma l54_swap {α : Type} {β : α → Type} {γ δ : Type} (s : Finset α) (t : (p : α) → Finset (β p))
    (u : Finset γ) (v : γ → Finset δ) (f : (p : α) → β p → γ → δ → ℂ) :
    ∑ p ∈ s, ∑ χ ∈ t p, ∑ x ∈ u, ∑ y ∈ v x, f p χ x y =
      ∑ x ∈ u, ∑ y ∈ v x, ∑ p ∈ s, ∑ χ ∈ t p, f p χ x y := by
  calc ∑ p ∈ s, ∑ χ ∈ t p, ∑ x ∈ u, ∑ y ∈ v x, f p χ x y
      = ∑ p ∈ s, ∑ x ∈ u, ∑ χ ∈ t p, ∑ y ∈ v x, f p χ x y :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ p ∈ s, ∑ x ∈ u, ∑ y ∈ v x, ∑ χ ∈ t p, f p χ x y :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x ∈ u, ∑ p ∈ s, ∑ y ∈ v x, ∑ χ ∈ t p, f p χ x y := Finset.sum_comm
    _ = ∑ x ∈ u, ∑ y ∈ v x, ∑ p ∈ s, ∑ χ ∈ t p, f p χ x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_5_4_large_sieve (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : InE b) (T : ℕ) (hLS : HypothesisLS a b T) :
    ∃ N₀ : ℕ, ∀ n₂ : ℕ, N₀ ≤ n₂ → ∃ N₃ : ℕ, ∀ n₃ : ℕ, N₃ ≤ n₃ →
      ∑ p ∈ P3set a b T n₂ n₃, ∑ χ ∈ chars2T T (halfShift a p),
          ‖∑ p₂ ∈ P2set a T n₂, χ (p₂ : ZMod (halfShift a p))‖ ^ 2 ≤
        ((2 : ℝ) ^ (100 * T) + 1) * (P3set a b T n₂ n₃).card * (P2set a T n₂).card := by
  classical
  obtain ⟨N₀, hN₀⟩ := hLS
  refine ⟨N₀, fun n₂ hn₂ => ?_⟩
  set P2 := P2set a T n₂ with hP2
  set m := P2.card with hm
  by_cases hm0 : m = 0
  · refine ⟨0, fun n₃ _ => ?_⟩
    have : P2 = ∅ := Finset.card_eq_zero.1 hm0
    simp [this, hm0]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hpair : ∀ x ∈ P2 ×ˢ P2, ∃ N₃ : ℕ, x.1 ≠ x.2 → ∀ n₃ : ℕ, N₃ ≤ n₃ → (P3set a b T n₂ n₃).Nonempty →
      (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100) →
      ‖(∑ p ∈ P3set a b T n₂ n₃, charSumLS a T p x.1 x.2) / ((P3set a b T n₂ n₃).card : ℂ)‖ ≤
        1 / (m : ℝ) + 1 / (m : ℝ) ^ 2 := by
    intro x hx
    by_cases hxy : x.1 ≠ x.2
    · obtain ⟨N₃, hN₃⟩ := hN₀ n₂ hn₂ x.1 (Finset.mem_product.1 hx).1 x.2 (Finset.mem_product.1 hx).2 hxy
        (1 / (m : ℝ) ^ 2) (by positivity)
      exact ⟨N₃, fun _ n₃ h1 h2 h3 => hN₃ n₃ h1 h2 h3⟩
    · exact ⟨0, fun h => absurd h hxy⟩
  choose! f hf using hpair
  refine ⟨max ((P2 ×ˢ P2).sup f) ((2 * n₂ + 3) ^ 100), fun n₃ hn₃ => ?_⟩
  have hn3a : (2 * n₂ + 3) ^ 100 ≤ n₃ := le_trans (le_max_right _ _) hn₃
  have hn3f : (P2 ×ˢ P2).sup f ≤ n₃ := le_trans (le_max_left _ _) hn₃
  have hr3 : ((n₃ : ℝ) ^ ((1 : ℝ) / 100)) ^ 100 = n₃ := by
    have := Real.rpow_inv_natCast_pow (x := (n₃ : ℝ)) (n := 100) (Nat.cast_nonneg n₃) (by norm_num)
    simpa [one_div] using this
  have hr0 : (0 : ℝ) ≤ (n₃ : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_nonneg (Nat.cast_nonneg n₃) _
  have hbig : (2 * n₂ + 3 : ℝ) ≤ (n₃ : ℝ) ^ ((1 : ℝ) / 100) := by
    by_contra h
    push_neg at h
    have h1 : ((n₃ : ℝ) ^ ((1 : ℝ) / 100)) ^ 100 < (2 * n₂ + 3 : ℝ) ^ 100 :=
      pow_lt_pow_left₀ h hr0 (by norm_num)
    rw [hr3] at h1
    have h2 : (n₃ : ℝ) < (((2 * n₂ + 3) ^ 100 : ℕ) : ℝ) := by push_cast; exact h1
    have := Nat.cast_lt.1 h2
    omega
  have hbig2 : (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100) := by linarith
  have hn3pow : 2 ^ 100 < n₃ := by
    calc 2 ^ 100 < (2 * n₂ + 3) ^ 100 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      _ ≤ n₃ := hn3a
  set S := P3set a b T n₂ n₃ with hS
  by_cases hSe : S = ∅
  · simp [hSe]
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hSe
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 hSne
  have hS_facts : ∀ p ∈ S, Odd (halfShift a p) ∧ (halfShift a p).primeFactors.card ≤ 100 ∧
      (∀ ℓ ∈ (halfShift a p).primeFactors, (n₃ : ℝ) ^ ((1 : ℝ) / 100) ≤ ℓ) := by
    intro p hp
    simp only [hS, P3set, Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨h1, h2⟩, hpr, hT, hmin, -⟩ := hp
    obtain ⟨-, -, hodd, -, hfac, hcard⟩ := p246c_shift_data a ha T n₃ p hn3pow hpr h1 h2 hT hmin
    exact ⟨hodd, hcard, hfac⟩
  have hP2_facts : ∀ x ∈ P2, 0 < x ∧ (x : ℝ) < 2 * n₂ := by
    intro x hx
    simp only [hP2, P2set, Finset.mem_filter, Finset.mem_Ico] at hx
    exact ⟨hx.2.1.pos, by exact_mod_cast hx.1.2⟩
  have hunit : ∀ p ∈ S, ∀ x ∈ P2, IsUnit (x : ZMod (halfShift a p)) := by
    intro p hp x hx
    obtain ⟨hodd, -, hfac⟩ := hS_facts p hp
    obtain ⟨hx0, hx2⟩ := hP2_facts x hx
    rw [ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.symm (l54_coprime_of_gt _ _ hodd.pos hx0 ?_)
    intro ℓ hℓ
    have h1 := hfac ℓ hℓ
    have : (x : ℝ) < ℓ := by linarith
    exact_mod_cast this
  have hchi : ∀ p ∈ S, ∀ χ ∈ chars2T T (halfShift a p), χ ^ (2 ^ T) = 1 := by
    intro p hp χ hχ
    simp only [chars2T, Finset.mem_filter] at hχ
    exact hχ.2.2
  have hcard : ∀ p ∈ S, ((chars2T T (halfShift a p)).card : ℝ) ≤ 2 ^ (100 * T) := by
    intro p hp
    obtain ⟨hodd, hω, -⟩ := hS_facts p hp
    have h1 := p246c_card_chars T (halfShift a p) hodd
    have h2 : 2 ^ (T * (halfShift a p).primeFactors.card) ≤ 2 ^ (100 * T) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    exact_mod_cast h1.trans h2
  have hN : (2 : ℕ) ^ T ≠ 0 := by positivity
  set E : ℂ := ∑ p ∈ S, ∑ χ ∈ chars2T T (halfShift a p), ∑ x ∈ P2, ∑ y ∈ P2,
      χ ((x : ZMod (halfShift a p)) * (y : ZMod (halfShift a p))⁻¹) with hE
  have hLHS : (∑ p ∈ S, ∑ χ ∈ chars2T T (halfShift a p),
      ‖∑ x ∈ P2, χ (x : ZMod (halfShift a p))‖ ^ 2) = E.re := by
    rw [hE, Complex.re_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    rw [← l54_normsq_expand hN χ (hchi p hp χ hχ) P2 (hunit p hp), Complex.ofReal_re]
  have hdiag : ∀ p ∈ S, ∀ χ ∈ chars2T T (halfShift a p),
      ∑ x ∈ P2, ∑ y ∈ P2, χ ((x : ZMod (halfShift a p)) * (y : ZMod (halfShift a p))⁻¹) =
        (m : ℂ) + ∑ x ∈ P2, ∑ y ∈ P2.erase x,
          χ ((x : ZMod (halfShift a p)) * (y : ZMod (halfShift a p))⁻¹) := by
    intro p hp χ hχ
    have h1 : ∀ x ∈ P2, ∑ y ∈ P2, χ ((x : ZMod (halfShift a p)) * (y : ZMod (halfShift a p))⁻¹) =
        1 + ∑ y ∈ P2.erase x, χ ((x : ZMod (halfShift a p)) * (y : ZMod (halfShift a p))⁻¹) := by
      intro x hx
      rw [← Finset.add_sum_erase P2 _ hx, ZMod.mul_inv_of_unit _ (hunit p hp x hx), MulChar.map_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hE2 : E = (∑ p ∈ S, (((chars2T T (halfShift a p)).card * m : ℕ) : ℂ)) +
      ∑ x ∈ P2, ∑ y ∈ P2.erase x, ∑ p ∈ S, charSumLS a T p x y := by
    rw [hE, Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun χ hχ => hdiag p hp χ hχ]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    · exact Finset.sum_congr rfl fun p _ => by push_cast; ring
    · exact l54_swap S (fun p => chars2T T (halfShift a p)) P2 (fun x => P2.erase x)
        (fun p χ x y => χ ((x : ZMod (halfShift a p)) * (y : ZMod (halfShift a p))⁻¹))
  -- the off-diagonal terms
  have hB : ∀ x ∈ P2, ∀ y ∈ P2.erase x, ‖∑ p ∈ S, charSumLS a T p x y‖ ≤
      (1 / (m : ℝ) + 1 / (m : ℝ) ^ 2) * S.card := by
    intro x hx y hy
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    have hyP : y ∈ P2 := Finset.mem_of_mem_erase hy
    have hmem : (x, y) ∈ P2 ×ˢ P2 := Finset.mem_product.2 ⟨hx, hyP⟩
    have h := hf (x, y) hmem hxy n₃ (le_trans (Finset.le_sup (f := f) hmem) hn3f) hSne hbig2
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hSpos] at h
    exact h
  have hoff : ‖∑ x ∈ P2, ∑ y ∈ P2.erase x, ∑ p ∈ S, charSumLS a T p x y‖ ≤
      (m : ℝ) * ((m : ℝ) - 1) * ((1 / (m : ℝ) + 1 / (m : ℝ) ^ 2) * S.card) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ x ∈ P2, ‖∑ y ∈ P2.erase x, ∑ p ∈ S, charSumLS a T p x y‖ ≤
        ((m : ℝ) - 1) * ((1 / (m : ℝ) + 1 / (m : ℝ) ^ 2) * S.card) := by
      intro x hx
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (hB x hx)).trans ?_
      rw [nsmul_eq_mul, Finset.card_erase_of_mem hx, ← hm, Nat.cast_sub hmpos, Nat.cast_one]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← hm]
    exact le_of_eq (by ring)
  have hDre : (∑ p ∈ S, (((chars2T T (halfShift a p)).card * m : ℕ) : ℂ)).re ≤
      S.card * (2 ^ (100 * T) * m) := by
    rw [Complex.re_sum]
    simp only [Complex.natCast_re]
    push_cast
    calc ∑ p ∈ S, ((chars2T T (halfShift a p)).card : ℝ) * m ≤ ∑ p ∈ S, (2 ^ (100 * T) * m : ℝ) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hcard p hp) hmR.le
      _ = S.card * (2 ^ (100 * T) * m) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmB : (m : ℝ) * ((m : ℝ) - 1) * (1 / (m : ℝ) + 1 / (m : ℝ) ^ 2) ≤ m := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
    have : (m : ℝ) * ((m : ℝ) - 1) * (1 / (m : ℝ) + 1 / (m : ℝ) ^ 2) = ((m : ℝ) - 1) + ((m : ℝ) - 1) / m := by
      field_simp
    rw [this]
    have : ((m : ℝ) - 1) / m ≤ 1 := by
      rw [div_le_one hmR]; linarith
    linarith
  rw [hLHS, hE2, Complex.add_re]
  have h1 : (∑ x ∈ P2, ∑ y ∈ P2.erase x, ∑ p ∈ S, charSumLS a T p x y).re ≤
      (m : ℝ) * ((m : ℝ) - 1) * ((1 / (m : ℝ) + 1 / (m : ℝ) ^ 2) * S.card) :=
    (Complex.re_le_norm _).trans hoff
  have h2 : (m : ℝ) * ((m : ℝ) - 1) * ((1 / (m : ℝ) + 1 / (m : ℝ) ^ 2) * S.card) ≤ m * S.card := by
    calc _ = ((m : ℝ) * ((m : ℝ) - 1) * (1 / (m : ℝ) + 1 / (m : ℝ) ^ 2)) * S.card := by ring
      _ ≤ m * S.card := mul_le_mul_of_nonneg_right hmB hSpos.le
  nlinarith
