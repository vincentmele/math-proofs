/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246j_two_inert`, Prove2Me theorem fd28fa48-881b-50d5-9275-650bfe2f1991
  https://prove2.me/theorems/fd28fa48-881b-50d5-9275-650bfe2f1991
Submission 639a0d37-1290-45d1-84c7-ce579dbd16cc by vincentmele,
  submitted 2026-12-30 18:12 UTC, accepted 2026-12-30 18:14 UTC.
Statement by vincentmele, published 2026-12-30 18:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:14 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_two_inert`;
  11 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_MertensTheorems_mertens_second
import Theorems.Thm_LarsenShiftedCarmichael_lemma_4_3_minus
import Theorems.Thm_LarsenShiftedCarmichael_p246s_euler_split

open LarsenShiftedCarmichael Filter

namespace SQ1Two

/-- Mertens' second theorem in the form `∑_{a ≤ p ≤ b} 1/p ≤ loglog b - loglog a + C / log a`
(as in the proof of the mission's `p246g_l2_dim_one`). -/
private lemma mertens_diff : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℕ, 2 ≤ a → a ≤ b →
    ∑ p ∈ (Finset.Ico a (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log b) - Real.log (Real.log a) + C / Real.log a := by
  obtain ⟨M, C, hC, h⟩ := MertensTheorems.mertens_second
  refine ⟨2 * C + 1, by positivity, ?_⟩
  intro a b ha hab
  set f : ℕ → ℝ := fun p => if p.Prime then (1 : ℝ) / p else 0 with hf
  have hsum : ∀ s : Finset ℕ, ∑ p ∈ s.filter Nat.Prime, (1 : ℝ) / p = ∑ p ∈ s, f p := by
    intro s; rw [Finset.sum_filter]
  have hSb := h b (ha.trans hab)
  have hSa := h a ha
  rw [hsum] at hSb hSa ⊢
  rw [Finset.range_eq_Ico] at hSb hSa
  have hc : ∑ p ∈ Finset.Ico a (b + 1), f p =
      f a + (∑ p ∈ Finset.Ico 0 (b + 1), f p - ∑ p ∈ Finset.Ico 0 (a + 1), f p) := by
    have h1 := Finset.sum_Ico_consecutive f (Nat.zero_le (a + 1)) (Nat.succ_le_succ hab)
    have h3 : ∑ p ∈ Finset.Ico a (b + 1), f p = f a + ∑ p ∈ Finset.Ico (a + 1) (b + 1), f p := by
      rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [h3]; linarith
  rw [hc]
  have hfa : f a ≤ 1 / (a : ℝ) := by
    simp only [hf]; split_ifs <;> [exact le_rfl; positivity]
  have hla : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  have hlb : Real.log a ≤ Real.log b := Real.log_le_log (by positivity) (by exact_mod_cast hab)
  have hlog_le : Real.log a ≤ a := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < a by positivity); linarith
  have h1a : 1 / (a : ℝ) ≤ 1 / Real.log a := one_div_le_one_div_of_le hla hlog_le
  have e1 := (abs_le.mp hSb).2
  have e2 := (abs_le.mp hSa).1
  have hCb : C / Real.log b ≤ C / Real.log a := div_le_div_of_nonneg_left hC hla hlb
  have : (2 * C + 1) / Real.log a = 2 * (C / Real.log a) + 1 / Real.log a := by ring
  rw [this]
  linarith

private lemma mertens_real : ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
    ∑ p ∈ (Finset.Ico ⌊z₁⌋₊ (⌊z₂⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log z₂ / Real.log z₁) + C / Real.log z₁ := by
  obtain ⟨C₀, hC₀, h⟩ := mertens_diff
  refine ⟨3 * (C₀ + 1), by positivity, ?_⟩
  intro z₁ z₂ h1 h12
  have ha : 2 ≤ ⌊z₁⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have hab : ⌊z₁⌋₊ ≤ ⌊z₂⌋₊ := Nat.floor_le_floor h12
  have hmain := h _ _ ha hab
  set a := ⌊z₁⌋₊ with hadef
  set b := ⌊z₂⌋₊ with hbdef
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hz1 : 0 < z₁ := by linarith
  have hlz1 : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hbz : (b : ℝ) ≤ z₂ := Nat.floor_le (by linarith)
  have haz : (a : ℝ) ≤ z₁ := Nat.floor_le hz1.le
  have hza : z₁ < a + 1 := Nat.lt_floor_add_one z₁
  have hb2R : (2 : ℝ) ≤ b := by exact_mod_cast ha.trans hab
  have hlogb : Real.log b ≤ Real.log z₂ := Real.log_le_log (by linarith) hbz
  have hb2 : 0 < Real.log b := Real.log_pos (by linarith)
  have hllb : Real.log (Real.log b) ≤ Real.log (Real.log z₂) := Real.log_le_log hb2 hlogb
  have h2 : Real.log ((a : ℝ) + 1) = Real.log a + Real.log (1 + 1 / (a : ℝ)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have h3' : Real.log (1 + 1 / (a : ℝ)) ≤ 1 / (a : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (a : ℝ) by positivity); linarith
  have h4 : 1 / (a : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hlza : Real.log z₁ ≤ Real.log a + 1 := by
    have : Real.log z₁ ≤ Real.log ((a : ℝ) + 1) := Real.log_le_log hz1 hza.le
    linarith
  have hlaz : Real.log a ≤ Real.log z₁ := Real.log_le_log (by positivity) haz
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hla2 : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) haR
  have h3 : Real.log z₁ ≤ 3 * Real.log a := by linarith
  have hdd : Real.log (Real.log z₁) - Real.log (Real.log a) ≤ 1 / Real.log a := by
    rw [← Real.log_div hlz1.ne' hla.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hla.ne', div_le_div_iff_of_pos_right hla]
    linarith
  have hC1 : C₀ / Real.log a ≤ 3 * C₀ / Real.log z₁ := by
    rw [div_le_div_iff₀ hla hlz1]; nlinarith
  have hinv : 1 / Real.log a ≤ 3 / Real.log z₁ := by
    rw [div_le_div_iff₀ hla hlz1]; linarith
  have hrw : Real.log (Real.log z₂ / Real.log z₁) =
      Real.log (Real.log z₂) - Real.log (Real.log z₁) := by
    have : 0 < Real.log z₂ := lt_of_lt_of_le hlz1 (Real.log_le_log hz1 h12)
    rw [Real.log_div this.ne' hlz1.ne']
  rw [hrw]
  have hsplit : 3 * (C₀ + 1) / Real.log z₁ = 3 * C₀ / Real.log z₁ + 3 / Real.log z₁ := by ring
  rw [hsplit]
  linarith

/-- the prime-pair constant -/
private noncomputable def Sg (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹

private lemma Sg_factor_ge_one (p : ℕ) (hp : 2 < p) : 1 ≤ (1 - 2 / (p : ℝ))⁻¹ := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < 1 - 2 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [one_le_inv₀ h0]
  have : 0 ≤ 2 / (p : ℝ) := by positivity
  linarith

private lemma Sg_nonneg (d : ℕ) : 0 ≤ Sg d := by
  unfold Sg
  apply Finset.prod_nonneg
  intro p hp
  exact (zero_le_one).trans (Sg_factor_ge_one p (Finset.mem_filter.mp hp).2)

/-- `𝔖(2sℓ) ≤ 2𝔖(s)` for a prime `ℓ ≥ 4`. -/
private lemma Sg_le (s ℓ : ℕ) (hs : s ≠ 0) (hℓ : ℓ.Prime) (hℓ4 : 4 ≤ ℓ) : Sg (2 * s * ℓ) ≤ 2 * Sg s := by
  unfold Sg
  have hsub : (2 * s * ℓ).primeFactors.filter (fun p => 2 < p) ⊆
      insert ℓ (s.primeFactors.filter (fun p => 2 < p)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp1
    rw [Finset.mem_insert, Finset.mem_filter, Nat.mem_primeFactors]
    rcases (Nat.Prime.dvd_mul hpp).mp hpd with h | h
    · rcases (Nat.Prime.dvd_mul hpp).mp h with h' | h'
      · exfalso; have := Nat.le_of_dvd (by norm_num) h'; omega
      · exact Or.inr ⟨⟨hpp, h', hs⟩, hp2⟩
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpp hℓ).mp h)
  have hge : ∀ p ∈ insert ℓ (s.primeFactors.filter (fun p => 2 < p)), 1 ≤ (1 - 2 / (p : ℝ))⁻¹ := by
    intro p hp
    rcases Finset.mem_insert.mp hp with h | h
    · rw [h]; exact Sg_factor_ge_one ℓ (by omega)
    · exact Sg_factor_ge_one p (Finset.mem_filter.mp h).2
  have h1 : ∏ p ∈ (2 * s * ℓ).primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ ≤
      ∏ p ∈ insert ℓ (s.primeFactors.filter (fun p => 2 < p)), (1 - 2 / (p : ℝ))⁻¹ := by
    rw [← Finset.prod_sdiff hsub]
    have hA : 0 ≤ ∏ p ∈ (2 * s * ℓ).primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ := by
      apply Finset.prod_nonneg
      intro p hp
      exact (zero_le_one).trans (Sg_factor_ge_one p (Finset.mem_filter.mp hp).2)
    have hB : 1 ≤ ∏ p ∈ insert ℓ (s.primeFactors.filter (fun p => 2 < p)) \
        (2 * s * ℓ).primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ := by
      have := Finset.prod_le_prod (s := insert ℓ (s.primeFactors.filter (fun p => 2 < p)) \
        (2 * s * ℓ).primeFactors.filter (fun p => 2 < p)) (f := fun _ : ℕ => (1 : ℝ))
        (g := fun p : ℕ => (1 - 2 / (p : ℝ))⁻¹) (fun _ _ => zero_le_one)
        (fun p hp => hge p (Finset.mem_sdiff.mp hp).1)
      simpa using this
    nlinarith
  have hℓ2 : (1 - 2 / (ℓ : ℝ))⁻¹ ≤ 2 := by
    have h4 : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ4
    have h0 : 0 < 1 - 2 / (ℓ : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [inv_le_comm₀ h0 (by norm_num)]
    have : 2 / (ℓ : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hS0 : 0 ≤ ∏ p ∈ s.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ := by
    apply Finset.prod_nonneg
    intro p hp
    exact (zero_le_one).trans (Sg_factor_ge_one p (Finset.mem_filter.mp hp).2)
  refine h1.trans ?_
  by_cases hmem : ℓ ∈ s.primeFactors.filter (fun p => 2 < p)
  · rw [Finset.insert_eq_of_mem hmem]; linarith
  · rw [Finset.prod_insert hmem]
    exact mul_le_mul_of_nonneg_right hℓ2 hS0

/-- The `k` with `2sℓk-1` prime, `k ≤ Y = (x+1)/(2sℓ)`, `minFac k ≥ Y^(1/3)` and `k > ℓ`. -/
private noncomputable def Kset (x : ℝ) (s ℓ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊(x + 1) / (2 * s * ℓ)⌋₊).filter (fun k => (2 * s * ℓ * k - 1).Prime ∧
    ((x + 1) / (2 * s * ℓ)) ^ ((1 : ℝ) / 3) ≤ (k.minFac : ℝ) ∧ ℓ < k)

private lemma card_K (CL : ℝ)
    (hCL : ∀ (d : ℕ) (y : ℝ), 2 ≤ y →
      ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ y ∧ (d * k - 1).Prime ∧ y ^ ((1 : ℝ) / 3) ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤
        CL * (∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) * y / Real.log y ^ 2)
    (x : ℝ) (hx1 : 1 < x) (s ℓ : ℕ) (hs : 1 ≤ s) (hzℓ : x ^ ((1 : ℝ) / 3) ≤ (ℓ : ℝ))
    (hx3 : 2 ≤ x ^ ((1 : ℝ) / 3)) :
    ((Kset x s ℓ).card : ℝ) ≤ 9 * max CL 0 * Sg (2 * s * ℓ) * ((x + 1) / (2 * s * ℓ)) / Real.log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hS0 := Sg_nonneg (2 * s * ℓ)
  have hRHS : 0 ≤ 9 * max CL 0 * Sg (2 * s * ℓ) * ((x + 1) / (2 * s * ℓ)) / Real.log x ^ 2 := by
    have : (0 : ℝ) ≤ max CL 0 := le_max_right _ _
    positivity
  by_cases hK : (Kset x s ℓ).Nonempty
  · obtain ⟨k, hk⟩ := hK
    unfold Kset at hk
    obtain ⟨hk1, -, -, hℓk⟩ := Finset.mem_filter.mp hk
    obtain ⟨-, hkY⟩ := Finset.mem_Icc.mp hk1
    set Y : ℝ := (x + 1) / (2 * s * ℓ) with hY
    have hℓ2 : (2 : ℝ) ≤ ℓ := hx3.trans hzℓ
    have hY0 : 0 ≤ Y := by positivity
    have hkY' : (k : ℝ) ≤ Y := (Nat.cast_le.mpr hkY).trans (Nat.floor_le hY0)
    have hℓk' : (ℓ : ℝ) < k := by exact_mod_cast hℓk
    have hYz : x ^ ((1 : ℝ) / 3) ≤ Y := by linarith
    have hY2 : 2 ≤ Y := by linarith
    have hlY : (1 / 3) * Real.log x ≤ Real.log Y := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hYz
      rwa [Real.log_rpow hx0] at this
    have hlY0 : 0 < Real.log Y := Real.log_pos (by linarith)
    have hsub : (↑(Kset x s ℓ) : Set ℕ) ⊆ {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ Y ∧ ((2 * s * ℓ) * k - 1).Prime ∧
        Y ^ ((1 : ℝ) / 3) ≤ (k.minFac : ℝ)} := by
      intro k hk
      rw [Finset.mem_coe] at hk
      unfold Kset at hk
      obtain ⟨hk1, hkp, hkm, -⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1', hkY⟩ := Finset.mem_Icc.mp hk1
      exact ⟨hk1', (Nat.cast_le.mpr hkY).trans (Nat.floor_le hY0), hkp, hkm⟩
    have hfin : {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ Y ∧ ((2 * s * ℓ) * k - 1).Prime ∧
        Y ^ ((1 : ℝ) / 3) ≤ (k.minFac : ℝ)}.Finite := by
      apply (Set.finite_Iic ⌊Y⌋₊).subset
      intro k hk; exact Nat.le_floor hk.2.1
    have h1 : ((Kset x s ℓ).card : ℝ) ≤ CL * Sg (2 * s * ℓ) * Y / Real.log Y ^ 2 := by
      have := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset] at this
      exact (Nat.cast_le.mpr this).trans (hCL _ Y hY2)
    refine h1.trans ?_
    have hlsq : Real.log x ^ 2 ≤ 9 * Real.log Y ^ 2 := by nlinarith
    calc CL * Sg (2 * s * ℓ) * Y / Real.log Y ^ 2 ≤ max CL 0 * Sg (2 * s * ℓ) * Y / Real.log Y ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hY0
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
      _ ≤ 9 * max CL 0 * Sg (2 * s * ℓ) * Y / Real.log x ^ 2 := by
          have hm : (0 : ℝ) ≤ max CL 0 := le_max_right _ _
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hA : 0 ≤ max CL 0 * Sg (2 * s * ℓ) * Y := by positivity
          nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hK, Finset.card_empty, Nat.cast_zero]
    exact hRHS

/-- Every element of the counted set other than `2` comes from some `(s, ℓ₁)` and `k = ℓ₂`. -/
private lemma cover (v : ℤ) (W : ℕ) (η x : ℝ) (hη0 : 0 < η) (hη6 : η ≤ 1 / 6) (hx1 : 1 < x)
    (p : ℕ) (hp : p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ s ℓ₁ ℓ₂ : ℕ, (∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1) ∧
          ℓ₁.Prime ∧ ℓ₂.Prime ∧ x ^ (1 / 2 - η) ≤ (ℓ₁ : ℝ) ∧ ℓ₁ < ℓ₂ ∧ (p + 1) / 2 = s * ℓ₁ * ℓ₂)
    (hp2 : p ≠ 2) :
    ∃ s ∈ (Finset.Icc 1 ⌊x ^ (2 * η)⌋₊).filter
        (fun s => ∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1),
      ∃ ℓ ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ x ^ (1 / 2 - η) ≤ (ℓ : ℝ)),
        p ∈ (Kset x s ℓ).image (fun k => 2 * s * ℓ * k - 1) := by
  obtain ⟨hpp, hpx, s, ℓ₁, ℓ₂, hU, hℓ₁, hℓ₂, hzℓ₁, h12, hn⟩ := hp
  have hx0 : 0 < x := by linarith
  have hp3 : 3 ≤ p := by have := hpp.two_le; omega
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
  have hpn : p + 1 = 2 * (s * ℓ₁ * ℓ₂) := by omega
  have hs0 : s ≠ 0 := by rintro rfl; simp at hn; omega
  set z : ℝ := x ^ (1 / 2 - η) with hz
  have hz0 : 0 < z := Real.rpow_pos_of_pos hx0 _
  have hℓ₁R : z ≤ (ℓ₁ : ℝ) := hzℓ₁
  have hℓ₂R : (ℓ₁ : ℝ) < ℓ₂ := by exact_mod_cast h12
  have hnR : (2 : ℝ) * ((s : ℝ) * ℓ₁ * ℓ₂) ≤ x + 1 := by
    have : (p : ℝ) + 1 = 2 * ((s : ℝ) * ℓ₁ * ℓ₂) := by exact_mod_cast hpn
    linarith
  have hnR' : (s : ℝ) * ℓ₁ * ℓ₂ ≤ x := by linarith
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs0
  -- s ≤ x^(2η)
  have hzz : z * z = x ^ (1 - 2 * η) := by rw [hz, ← Real.rpow_add hx0]; ring_nf
  have hsx : (s : ℝ) ≤ x ^ (2 * η) := by
    have h1 : (s : ℝ) * (z * z) ≤ (s : ℝ) * ℓ₁ * ℓ₂ := by
      have : z * z ≤ (ℓ₁ : ℝ) * ℓ₂ := mul_le_mul hℓ₁R (by linarith) hz0.le (by positivity)
      calc (s : ℝ) * (z * z) ≤ (s : ℝ) * ((ℓ₁ : ℝ) * ℓ₂) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (s : ℝ) * ℓ₁ * ℓ₂ := by ring
    rw [hzz] at h1
    have h2 : (s : ℝ) * x ^ (1 - 2 * η) ≤ x := by linarith
    have hsplit : x = x ^ (2 * η) * x ^ (1 - 2 * η) := by
      rw [← Real.rpow_add hx0]; simp
    have hpos : 0 < x ^ (1 - 2 * η) := Real.rpow_pos_of_pos hx0 _
    rw [hsplit] at h2
    exact le_of_mul_le_mul_right (by linarith) hpos
  have hsT : s ≤ ⌊x ^ (2 * η)⌋₊ := Nat.le_floor hsx
  -- ℓ₁ ≤ √x
  have hℓ₁x : (ℓ₁ : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) hx0.le]
    have : (ℓ₁ : ℝ) ^ 2 ≤ (s : ℝ) * ℓ₁ * ℓ₂ := by
      have h1 : (ℓ₁ : ℝ) ^ 2 ≤ (ℓ₁ : ℝ) * ℓ₂ := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hℓ₂R.le (by positivity)
      have h2 : (ℓ₁ : ℝ) * ℓ₂ ≤ (s : ℝ) * ℓ₁ * ℓ₂ := by
        have : (0 : ℝ) ≤ (ℓ₁ : ℝ) * ℓ₂ := by positivity
        nlinarith
      linarith
    linarith
  have hpk : 2 * s * ℓ₁ * ℓ₂ - 1 = p := by
    have e : 2 * s * ℓ₁ * ℓ₂ = 2 * (s * ℓ₁ * ℓ₂) := by ring
    rw [e]; omega
  refine ⟨s, ?_, ℓ₁, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hs0, hsT⟩, hU⟩
  · rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hℓ₁.one_lt.le, Nat.le_floor hℓ₁x⟩, hℓ₁, hzℓ₁⟩
  · rw [Finset.mem_image]
    refine ⟨ℓ₂, ?_, hpk⟩
    unfold Kset
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hℓ₁2 : (2 : ℝ) ≤ ℓ₁ := by exact_mod_cast hℓ₁.two_le
    have hd0 : (0 : ℝ) < 2 * (s : ℝ) * ℓ₁ := by positivity
    have hℓ₂Y : (ℓ₂ : ℝ) ≤ (x + 1) / (2 * s * ℓ₁) := by
      rw [le_div_iff₀ hd0]; nlinarith
    have hYx : (x + 1) / (2 * s * ℓ₁) ≤ x := by
      rw [div_le_iff₀ hd0]
      have h2 : (2 : ℝ) ≤ 2 * s * ℓ₁ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 hx0.le]
    have h13 : ((x + 1) / (2 * s * ℓ₁)) ^ ((1 : ℝ) / 3) ≤ (ℓ₂ : ℝ) := by
      calc ((x + 1) / (2 * s * ℓ₁)) ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hYx (by norm_num)
        _ ≤ x ^ (1 / 2 - η) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
        _ ≤ ℓ₂ := by linarith
    refine ⟨⟨hℓ₂.one_lt.le, ?_⟩, ?_, ?_, h12⟩
    · exact Nat.le_floor hℓ₂Y
    · rw [hpk]; exact hpp
    · rw [hℓ₂.minFac_eq]; exact h13

/-- `∑_{z ≤ ℓ ≤ √x} 1/ℓ ≤ 4η` for large `x`. -/
private lemma ell_sum (C₁ : ℝ) (hm : ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      ∑ p ∈ (Finset.Ico ⌊z₁⌋₊ (⌊z₂⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p ≤
        Real.log (Real.log z₂ / Real.log z₁) + C₁ / Real.log z₁)
    (η x : ℝ) (hη0 : 0 < η) (hη6 : η ≤ 1 / 6) (hx1 : 1 < x) (hz2 : 2 ≤ x ^ (1 / 2 - η))
    (hC : C₁ / η ≤ (1 / 2 - η) * Real.log x) :
    ∑ ℓ ∈ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ x ^ (1 / 2 - η) ≤ (ℓ : ℝ)),
      (1 : ℝ) / ℓ ≤ 4 * η := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hzs : x ^ (1 / 2 - η) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have hsub : (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ x ^ (1 / 2 - η) ≤ (ℓ : ℝ)) ⊆
      (Finset.Ico ⌊x ^ (1 / 2 - η)⌋₊ (⌊Real.sqrt x⌋₊ + 1)).filter Nat.Prime := by
    intro ℓ hℓ
    obtain ⟨h1, hp, hz⟩ := Finset.mem_filter.mp hℓ
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, by have := (Finset.mem_Icc.mp h1).2; omega⟩, hp⟩
    exact (Nat.floor_le_floor hz).trans (by simp)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ℓ : ℕ => (1 : ℝ) / ℓ) hsub
    (fun i _ _ => by positivity)
  have h2 := hm _ _ hz2 hzs
  have hlz : Real.log (x ^ (1 / 2 - η)) = (1 / 2 - η) * Real.log x := Real.log_rpow hx0 _
  have hls : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0.le
  rw [hlz, hls] at h2
  have hlz0 : 0 < (1 / 2 - η) * Real.log x := by apply mul_pos _ hlx; linarith
  have hratio : Real.log x / 2 / ((1 / 2 - η) * Real.log x) = 1 / (1 - 2 * η) := by
    field_simp
  rw [hratio] at h2
  have hlog : Real.log (1 / (1 - 2 * η)) ≤ 3 * η := by
    have h0 : 0 < 1 - 2 * η := by linarith
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one h0.ne', div_le_iff₀ h0]
    nlinarith
  have hCz : C₁ / ((1 / 2 - η) * Real.log x) ≤ η := by
    rw [div_le_iff₀ hlz0]
    have := (div_le_iff₀ hη0).mp hC
    linarith
  linarith

private lemma eventually_facts (η C₁ : ℝ) (hη0 : 0 < η) (hη6 : η ≤ 1 / 6) :
    ∀ᶠ x : ℝ in atTop, 1 < x ∧ 4 ≤ x ^ (1 / 2 - η) ∧ 2 ≤ x ^ ((1 : ℝ) / 3) ∧ 3 ≤ x ^ (2 * η) ∧
      C₁ / η ≤ (1 / 2 - η) * Real.log x ∧ Real.log x ^ ((3 : ℝ) / 2) ≤ η ^ ((3 : ℝ) / 2) * x := by
  have t1 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 - η by linarith)).eventually_ge_atTop 4
  have t2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop 2
  have t3 := (tendsto_rpow_atTop (show (0 : ℝ) < 2 * η by linarith)).eventually_ge_atTop 3
  have t4 := (Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 2 - η by linarith)
    Real.tendsto_log_atTop).eventually_ge_atTop (C₁ / η)
  have t5 := (isLittleO_log_rpow_rpow_atTop ((3 : ℝ) / 2) (show (0 : ℝ) < 1 by norm_num)).def
    (show (0 : ℝ) < η ^ ((3 : ℝ) / 2) by positivity)
  filter_upwards [t1, t2, t3, t4, t5, eventually_gt_atTop (1 : ℝ)] with x h1 h2 h3 h4 h5 h6
  have hlx : 0 < Real.log x := Real.log_pos h6
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx.le _), Real.norm_of_nonneg (by positivity),
    Real.rpow_one] at h5
  exact ⟨h6, h1, h2, h3, h4, h5⟩

end SQ1Two

open SQ1Two in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_two_inert (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ C₂ : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 / 6 → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ s ℓ₁ ℓ₂ : ℕ, (∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1) ∧
          ℓ₁.Prime ∧ ℓ₂.Prime ∧ x ^ (1 / 2 - η) ≤ (ℓ₁ : ℝ) ∧ ℓ₁ < ℓ₂ ∧ (p + 1) / 2 = s * ℓ₁ * ℓ₂}.ncard : ℝ) ≤
        C₂ * η ^ ((3 : ℝ) / 2) * x / Real.log x ^ ((3 : ℝ) / 2) := by
  classical
  obtain ⟨CL, hCL⟩ := lemma_4_3_minus (1 / 3) (by norm_num)
  obtain ⟨E, hE⟩ := p246s_euler_split v hv hv1 W hW hWv
  obtain ⟨C₁, hC₁0, hm⟩ := mertens_real
  set CL' : ℝ := max CL 0 with hCL'
  set E' : ℝ := max E 0 with hE'
  have hCL'0 : 0 ≤ CL' := le_max_right _ _
  have hE'0 : 0 ≤ E' := le_max_right _ _
  refine ⟨72 * Real.sqrt 2 * CL' * E' + 1, ?_⟩
  intro η hη0 hη6
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (eventually_facts η C₁ hη0 hη6)
  refine ⟨x₀, ?_⟩
  intro x hx
  obtain ⟨hx1, hz4, hx3, hT3, hCz, hlog32⟩ := hx₀ x hx
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  set B2 : Set ℕ := {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ s ℓ₁ ℓ₂ : ℕ,
    (∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1) ∧
    ℓ₁.Prime ∧ ℓ₂.Prime ∧ x ^ (1 / 2 - η) ≤ (ℓ₁ : ℝ) ∧ ℓ₁ < ℓ₂ ∧ (p + 1) / 2 = s * ℓ₁ * ℓ₂} with hB2
  set S₀ := (Finset.Icc 1 ⌊x ^ (2 * η)⌋₊).filter
    (fun s => ∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1) with hS₀
  set L₁ := (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ x ^ (1 / 2 - η) ≤ (ℓ : ℝ)) with hL₁
  set G : Finset ℕ := insert 2 (S₀.biUnion (fun s => L₁.biUnion
    (fun ℓ => (Kset x s ℓ).image (fun k => 2 * s * ℓ * k - 1)))) with hG
  have hsub : B2 ⊆ ↑G := by
    intro p hp
    by_cases h2 : p = 2
    · rw [hG, Finset.coe_insert]; exact Set.mem_insert_iff.mpr (Or.inl h2)
    obtain ⟨s, hs, ℓ, hℓ, hpk⟩ := cover v W η x hη0 hη6 hx1 p hp h2
    rw [hG, Finset.coe_insert]
    apply Set.mem_insert_of_mem
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨s, hs, Finset.mem_biUnion.mpr ⟨ℓ, hℓ, hpk⟩⟩
  have hcard : (B2.ncard : ℝ) ≤ 1 + ∑ s ∈ S₀, ∑ ℓ ∈ L₁, ((Kset x s ℓ).card : ℝ) := by
    have h1 : B2.ncard ≤ G.card := by
      rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    have h2 : G.card ≤ 1 + ∑ s ∈ S₀, ∑ ℓ ∈ L₁, (Kset x s ℓ).card := by
      rw [hG]
      refine (Finset.card_insert_le _ _).trans ?_
      rw [add_comm]
      apply Nat.add_le_add_left
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun s _ => ?_))
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun ℓ _ => ?_))
      exact Finset.card_image_le
    have := h1.trans h2
    exact_mod_cast this
  -- each term
  have hterm : ∀ s ∈ S₀, ∀ ℓ ∈ L₁, ((Kset x s ℓ).card : ℝ) ≤
      (9 * CL' * (x + 1) / Real.log x ^ 2) * (Sg s / s * (1 / ℓ)) := by
    intro s hs ℓ hℓ
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
    obtain ⟨-, hℓp, hzℓ⟩ := Finset.mem_filter.mp hℓ
    have hz13 : x ^ ((1 : ℝ) / 3) ≤ (ℓ : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)).trans hzℓ
    have h1 := card_K CL hCL x hx1 s ℓ hs1 hz13 hx3
    have hℓ4 : 4 ≤ ℓ := by
      have : (4 : ℝ) ≤ ℓ := hz4.trans hzℓ
      exact_mod_cast this
    have h2 := Sg_le s ℓ (by omega) hℓp hℓ4
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
    have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓp.pos
    refine h1.trans ?_
    have hs0' : (s : ℝ) ≠ 0 := hsR.ne'
    have hℓ0' : (ℓ : ℝ) ≠ 0 := hℓR.ne'
    have hl0' : Real.log x ≠ 0 := hlx.ne'
    have e : 9 * CL' * Sg (2 * s * ℓ) * ((x + 1) / (2 * s * ℓ)) / Real.log x ^ 2 =
        (9 * CL' * (x + 1) / Real.log x ^ 2) * (Sg (2 * s * ℓ) / 2 / s * (1 / ℓ)) := by
      push_cast; field_simp
    rw [hCL'] at e ⊢
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ hsR.le
    linarith
  have hdouble : ∑ s ∈ S₀, ∑ ℓ ∈ L₁, ((Kset x s ℓ).card : ℝ) ≤
      (9 * CL' * (x + 1) / Real.log x ^ 2) * ((∑ s ∈ S₀, Sg s / s) * ∑ ℓ ∈ L₁, (1 : ℝ) / ℓ) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro s hs
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro ℓ hℓ
    exact hterm s hs ℓ hℓ
  -- the two sums
  have hT : 3 ≤ ⌊x ^ (2 * η)⌋₊ := Nat.le_floor (by exact_mod_cast hT3)
  have hS : ∑ s ∈ S₀, Sg s / s ≤ E' * Real.sqrt (2 * η * Real.log x) := by
    have h1 := hE _ hT
    have hlT : Real.log (⌊x ^ (2 * η)⌋₊ : ℝ) ≤ 2 * η * Real.log x := by
      have hT0 : (0 : ℝ) < (⌊x ^ (2 * η)⌋₊ : ℝ) := by
        have : (3 : ℝ) ≤ (⌊x ^ (2 * η)⌋₊ : ℝ) := by exact_mod_cast hT
        linarith
      calc Real.log (⌊x ^ (2 * η)⌋₊ : ℝ) ≤ Real.log (x ^ (2 * η)) :=
            Real.log_le_log hT0 (Nat.floor_le (Real.rpow_nonneg hx0.le _))
        _ = 2 * η * Real.log x := Real.log_rpow hx0 _
    calc ∑ s ∈ S₀, Sg s / s = ∑ s ∈ S₀, (∏ p ∈ s.primeFactors.filter (fun p => 2 < p),
          (1 - 2 / (p : ℝ))⁻¹) / s := rfl
      _ ≤ E * Real.sqrt (Real.log (⌊x ^ (2 * η)⌋₊ : ℝ)) := h1
      _ ≤ E' * Real.sqrt (Real.log (⌊x ^ (2 * η)⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ E' * Real.sqrt (2 * η * Real.log x) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlT) hE'0
  have hL : ∑ ℓ ∈ L₁, (1 : ℝ) / ℓ ≤ 4 * η := ell_sum C₁ hm η x hη0 hη6 hx1 (by linarith) hCz
  have hS0 : 0 ≤ ∑ s ∈ S₀, Sg s / s :=
    Finset.sum_nonneg (fun s _ => div_nonneg (Sg_nonneg s) (Nat.cast_nonneg _))
  have hprod : (∑ s ∈ S₀, Sg s / s) * ∑ ℓ ∈ L₁, (1 : ℝ) / ℓ ≤
      E' * Real.sqrt (2 * η * Real.log x) * (4 * η) :=
    mul_le_mul hS hL (Finset.sum_nonneg (fun ℓ _ => by positivity)) (by positivity)
  -- the shape of the bound
  have hL32 : Real.log x ^ ((3 : ℝ) / 2) = Real.log x * Real.sqrt (Real.log x) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hlx.le (by norm_num)]; norm_num
  have hη32 : η ^ ((3 : ℝ) / 2) = η * Real.sqrt η := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hη0.le (by norm_num)]; norm_num
  have hsq : Real.sqrt (2 * η * Real.log x) = Real.sqrt 2 * Real.sqrt η * Real.sqrt (Real.log x) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
  have hsx : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlx
  have hmain : (18 * CL' * x / Real.log x ^ 2) * (E' * Real.sqrt (2 * η * Real.log x) * (4 * η)) =
      72 * Real.sqrt 2 * CL' * E' * η ^ ((3 : ℝ) / 2) * x / Real.log x ^ ((3 : ℝ) / 2) := by
    rw [hsq, hη32, hL32]
    have hsl : Real.log x = Real.sqrt (Real.log x) * Real.sqrt (Real.log x) :=
      (Real.mul_self_sqrt hlx.le).symm
    rw [hsl]
    have : Real.sqrt (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) = Real.sqrt (Real.log x) := by
      rw [← hsl]
    rw [this]
    field_simp
    ring
  have hone : (1 : ℝ) ≤ η ^ ((3 : ℝ) / 2) * x / Real.log x ^ ((3 : ℝ) / 2) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlx _)]; linarith
  have hfin : (B2.ncard : ℝ) ≤ 1 + 72 * Real.sqrt 2 * CL' * E' * η ^ ((3 : ℝ) / 2) * x /
      Real.log x ^ ((3 : ℝ) / 2) := by
    have h9 : 0 ≤ 9 * CL' * (x + 1) / Real.log x ^ 2 := by positivity
    have h18 : 9 * CL' * (x + 1) / Real.log x ^ 2 ≤ 18 * CL' * x / Real.log x ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg hCL'0 (by linarith : (0 : ℝ) ≤ x - 1)]
    have hP0 : 0 ≤ (∑ s ∈ S₀, Sg s / s) * ∑ ℓ ∈ L₁, (1 : ℝ) / ℓ :=
      mul_nonneg hS0 (Finset.sum_nonneg (fun ℓ _ => by positivity))
    have := mul_le_mul h18 hprod hP0 (by positivity)
    rw [hmain] at this
    linarith
  calc (B2.ncard : ℝ) ≤ 1 + 72 * Real.sqrt 2 * CL' * E' * η ^ ((3 : ℝ) / 2) * x /
        Real.log x ^ ((3 : ℝ) / 2) := hfin
    _ ≤ η ^ ((3 : ℝ) / 2) * x / Real.log x ^ ((3 : ℝ) / 2) + 72 * Real.sqrt 2 * CL' * E' *
        η ^ ((3 : ℝ) / 2) * x / Real.log x ^ ((3 : ℝ) / 2) := by linarith
    _ = (72 * Real.sqrt 2 * CL' * E' + 1) * η ^ ((3 : ℝ) / 2) * x / Real.log x ^ ((3 : ℝ) / 2) := by ring
