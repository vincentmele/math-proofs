/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246s_inert_omega`, Prove2Me theorem c99d9769-e934-508f-b1bc-817b397d622f
  https://prove2.me/theorems/c99d9769-e934-508f-b1bc-817b397d622f
Submission 2a64d7ce-89e8-4382-bd3c-3c2a3f214684 by vincentmele,
  submitted 2026-12-29 23:25 UTC, accepted 2026-12-29 23:26 UTC.
Statement by vincentmele, published 2026-12-29 23:13 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_inert_omega`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_MertensTheorems_mertens_second
import Theorems.Thm_LarsenShiftedCarmichael_p246s_chi_count
import Theorems.Thm_LarsenShiftedCarmichael_p246s_abel

open LarsenShiftedCarmichael

namespace S6Om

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

private lemma log_le_floor (z : ℝ) (hz : 2 ≤ z) : Real.log z ≤ Real.log (⌊z⌋₊ : ℝ) + 1 ∧
    Real.log z ≤ (⌊z⌋₊ : ℝ) := by
  have hz0 : 0 < z := by linarith
  have ha : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have haR : (2 : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast ha
  have hza : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
  have h1 : Real.log z ≤ Real.log ((⌊z⌋₊ : ℝ) + 1) := Real.log_le_log hz0 hza.le
  have h2 : Real.log ((⌊z⌋₊ : ℝ) + 1) = Real.log (⌊z⌋₊ : ℝ) + Real.log (1 + 1 / (⌊z⌋₊ : ℝ)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have h3 : Real.log (1 + 1 / (⌊z⌋₊ : ℝ)) ≤ 1 / (⌊z⌋₊ : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (⌊z⌋₊ : ℝ) by positivity); linarith
  have h4 : 1 / (⌊z⌋₊ : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨by linarith, ?_⟩
  have := Real.log_le_sub_one_of_pos hz0
  linarith

/-- Real endpoints. -/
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
  have hb2R : (2 : ℝ) ≤ b := by exact_mod_cast ha.trans hab
  have hlogb : Real.log b ≤ Real.log z₂ := Real.log_le_log (by linarith) hbz
  have hb2 : 0 < Real.log b := Real.log_pos (by linarith)
  have hllb : Real.log (Real.log b) ≤ Real.log (Real.log z₂) := Real.log_le_log hb2 hlogb
  have hlza : Real.log z₁ ≤ Real.log a + 1 := (log_le_floor z₁ h1).1
  have hlaz : Real.log a ≤ Real.log z₁ := Real.log_le_log (by positivity) haz
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hla2 : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) haR
  have h3 : Real.log z₁ ≤ 3 * Real.log a := by linarith
  have hinv : 1 / Real.log a ≤ 3 / Real.log z₁ := by
    rw [div_le_div_iff₀ hla hlz1]; linarith
  have hdd : Real.log (Real.log z₁) - Real.log (Real.log a) ≤ 1 / Real.log a := by
    rw [← Real.log_div hlz1.ne' hla.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hla.ne', div_le_div_iff_of_pos_right hla]
    linarith
  have hC1 : C₀ / Real.log a ≤ 3 * C₀ / Real.log z₁ := by
    rw [div_le_div_iff₀ hla hlz1]; nlinarith
  have hrw : Real.log (Real.log z₂ / Real.log z₁) =
      Real.log (Real.log z₂) - Real.log (Real.log z₁) := by
    have : 0 < Real.log z₂ := lt_of_lt_of_le hlz1 (Real.log_le_log hz1 h12)
    rw [Real.log_div this.ne' hlz1.ne']
  rw [hrw]
  have hsplit : 3 * (C₀ + 1) / Real.log z₁ = 3 * C₀ / Real.log z₁ + 3 / Real.log z₁ := by ring
  rw [hsplit]
  linarith

private lemma tail_sq (z₁ z₂ : ℝ) (h1 : 2 ≤ z₁) :
    ∑ p ∈ (Finset.Ico ⌊z₁⌋₊ (⌊z₂⌋₊ + 1)).filter Nat.Prime, ((1 : ℝ) / p) ^ 2 ≤
      4 / Real.log z₁ := by
  have ha : 2 ≤ ⌊z₁⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  set a := ⌊z₁⌋₊ with hadef
  set b := ⌊z₂⌋₊ with hbdef
  have hz1 : 0 < z₁ := by linarith
  have hlz1 : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hza : z₁ < a + 1 := Nat.lt_floor_add_one z₁
  calc ∑ p ∈ (Finset.Ico a (b + 1)).filter Nat.Prime, ((1 : ℝ) / p) ^ 2
      ≤ ∑ i ∈ Finset.Ioo (a - 1) (b + 1), ((i : ℝ) ^ 2)⁻¹ := by
        have hsub : (Finset.Ico a (b + 1)).filter Nat.Prime ⊆ Finset.Ioo (a - 1) (b + 1) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioo] at hp ⊢
          omega
        calc ∑ p ∈ (Finset.Ico a (b + 1)).filter Nat.Prime, ((1 : ℝ) / p) ^ 2
            = ∑ p ∈ (Finset.Ico a (b + 1)).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ := by
              apply Finset.sum_congr rfl; intro p _; rw [div_pow, one_pow, one_div]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ ≤ 2 / ((a - 1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le (a - 1) (b + 1)
    _ = 2 / a := by
        congr 1
        have : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [this]; ring
    _ ≤ 4 / z₁ := by rw [div_le_div_iff₀ (by positivity) hz1]; nlinarith
    _ ≤ 4 / Real.log z₁ := by
        apply div_le_div_of_nonneg_left (by norm_num) hlz1
        have := Real.log_le_sub_one_of_pos hz1; linarith

private lemma inv_one_sub_le {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1 / 2) :
    (1 - ν)⁻¹ ≤ Real.exp (ν + 2 * ν ^ 2) := by
  have hpos : 0 < 1 - ν := by linarith
  have h2 : (1 - ν)⁻¹ ≤ 1 + ν + 2 * ν ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith [sq_nonneg ν, mul_nonneg (sq_nonneg ν) (by linarith : 0 ≤ 1 - 2 * ν)]
  have h3 : 1 + (ν + 2 * ν ^ 2) ≤ Real.exp (ν + 2 * ν ^ 2) := by
    have := Real.add_one_le_exp (ν + 2 * ν ^ 2); linarith
  linarith

private lemma factor_le (p : ℕ) (hp : 3 ≤ p) :
    (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ Real.exp (1 / (p : ℝ) + 10 * ((1 : ℝ) / p) ^ 2) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  set ν : ℝ := 1 / ((p : ℝ) - 1) with hν
  have hν0 : 0 ≤ ν := by positivity
  have hν2 : ν ≤ 1 / 2 := by rw [hν]; apply one_div_le_one_div_of_le (by norm_num); linarith
  refine (inv_one_sub_le hν0 hν2).trans (Real.exp_le_exp.mpr ?_)
  set u : ℝ := 1 / (p : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hup : u ≤ 1 / 3 := by rw [hu]; apply one_div_le_one_div_of_le (by norm_num) hp3
  have hνu : ν ≤ u + 2 * u ^ 2 := by
    have : ν = u / (1 - u) := by rw [hν, hu]; field_simp
    rw [this, div_le_iff₀ (by linarith)]
    nlinarith
  have hν2' : ν ^ 2 ≤ (u + 2 * u ^ 2) ^ 2 := pow_le_pow_left₀ hν0 hνu 2
  nlinarith

end S6Om

open S6Om in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_inert_omega (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ → ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ ¬ p ∣ W ∧ jacobiSym v p = -1 ∧ z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
      ∏ p ∈ F, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        Real.sqrt (Real.log z₂ / Real.log z₁) * (1 + K / Real.log z₁) := by
  classical
  have hW2 : 2 ∣ W := by
    have h : (2 : ℤ) ∣ (W : ℤ) := (Dvd.intro (4 * v) (by ring)).trans hWv
    exact_mod_cast h
  obtain ⟨Cχ, hCχ⟩ := p246s_chi_count v hv hv1 W hW hWv
  set c : ℕ → ℝ := fun k => if k.Prime ∧ Nat.Coprime k W then (jacobiSym v k : ℝ) else 0 with hc
  obtain ⟨KA, hKA0, hKA⟩ := p246s_abel c Cχ hCχ
  obtain ⟨C₁, hC₁0, hm⟩ := mertens_real
  have hcabs : ∀ k, |c k| ≤ 1 := by
    intro k; simp only [hc]
    split_ifs
    · rcases jacobiSym.trichotomy v k with h | h | h <;> rw [h] <;> norm_num
    · simp
  set E : ℝ := C₁ / 2 + (1 + KA) / 2 + 40 with hE
  have hE0 : 0 ≤ E := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set w₀ : ℝ := E / Real.log 2 with hw₀
  refine ⟨max 1 (E * Real.exp w₀), le_max_left _ _, ?_⟩
  intro z₁ z₂ h1 h12 F hF
  have hz1 : 0 < z₁ := by linarith
  have hlz1 : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hlz2 : 0 < Real.log z₂ := lt_of_lt_of_le hlz1 (Real.log_le_log hz1 h12)
  set a := ⌊z₁⌋₊ with hadef
  set b := ⌊z₂⌋₊ with hbdef
  have ha2 : 2 ≤ a := Nat.le_floor (by exact_mod_cast h1)
  have hab : a ≤ b := Nat.floor_le_floor h12
  set T := (Finset.Ico a (b + 1)).filter Nat.Prime with hT
  have hFT : F ⊆ T := by
    intro p hp
    obtain ⟨hpp, -, -, hp1, hp2⟩ := hF p hp
    simp only [hT, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨Nat.floor_le_floor hp1 |>.trans (by simp), Nat.lt_succ_of_le (Nat.le_floor hp2.le)⟩, hpp⟩
  have hp3 : ∀ p ∈ F, 3 ≤ p := by
    intro p hp
    obtain ⟨hpp, hpW, -⟩ := hF p hp
    have : p ≠ 2 := by rintro rfl; exact hpW hW2
    have := hpp.two_le; omega
  have hcF : ∀ p ∈ F, c p = -1 := by
    intro p hp
    obtain ⟨hpp, hpW, hpJ, -⟩ := hF p hp
    have hcop : Nat.Coprime p W := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hpW
    simp only [hc, if_pos (And.intro hpp hcop), hpJ]; norm_num
  -- the reciprocal sum over F
  have hrecip : ∑ p ∈ F, (1 : ℝ) / p ≤
      (1 / 2) * Real.log (Real.log z₂ / Real.log z₁) + (C₁ / 2 + (1 + KA) / 2) / Real.log z₁ := by
    have h1' : ∑ p ∈ F, (1 : ℝ) / p = ∑ p ∈ F, ((1 - c p) / 2) / p := by
      apply Finset.sum_congr rfl; intro p hp; rw [hcF p hp]; ring
    have h2' : ∑ p ∈ F, ((1 - c p) / 2) / p ≤ ∑ p ∈ T, ((1 - c p) / 2) / p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hFT
      intro p _ _
      have := hcabs p
      have : c p ≤ 1 := (abs_le.mp this).2
      apply div_nonneg (by linarith) (Nat.cast_nonneg _)
    have h3' : ∑ p ∈ T, ((1 - c p) / 2) / p =
        (1 / 2) * ∑ p ∈ T, (1 : ℝ) / p - (1 / 2) * ∑ p ∈ T, c p / p := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro p _; ring
    have h4' : ∑ p ∈ T, c p / p = c a / a + ∑ k ∈ Finset.Ioc a b, c k / k := by
      have hT' : ∑ p ∈ T, c p / p = ∑ k ∈ Finset.Ico a (b + 1), c k / k := by
        rw [hT, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        split_ifs with hk
        · rfl
        · simp [hc, hk]
      rw [hT', Finset.Ico_add_one_right_eq_Icc, Finset.Icc_eq_cons_Ioc hab, Finset.sum_cons]
    have h5' : |c a / a| ≤ 1 / Real.log z₁ := by
      have haR : (0 : ℝ) < a := by positivity
      rw [abs_div, abs_of_pos haR]
      calc |c a| / a ≤ 1 / a := div_le_div_of_nonneg_right (hcabs a) haR.le
        _ ≤ 1 / Real.log z₁ := one_div_le_one_div_of_le hlz1 (log_le_floor z₁ h1).2
    have h6' := hKA z₁ z₂ h1 h12
    have h7' := hm z₁ z₂ h1 h12
    rw [h1']
    refine h2'.trans ?_
    rw [h3', h4']
    have := (abs_le.mp h5').1
    have := (abs_le.mp h6').1
    have e : (C₁ / 2 + (1 + KA) / 2) / Real.log z₁ =
        (1 / 2) * (C₁ / Real.log z₁) + (1 / 2) * (1 / Real.log z₁) + (1 / 2) * (KA / Real.log z₁) := by
      ring
    rw [e]
    nlinarith
  have hsq : ∑ p ∈ F, 10 * ((1 : ℝ) / p) ^ 2 ≤ 40 / Real.log z₁ := by
    rw [← Finset.mul_sum]
    have := tail_sq z₁ z₂ h1
    have h' : ∑ p ∈ F, ((1 : ℝ) / p) ^ 2 ≤ ∑ p ∈ T, ((1 : ℝ) / p) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hFT (fun i _ _ => by positivity)
    have e : (40 : ℝ) / Real.log z₁ = 10 * (4 / Real.log z₁) := by ring
    rw [e]; linarith
  calc ∏ p ∈ F, (1 - 1 / ((p : ℝ) - 1))⁻¹
      ≤ ∏ p ∈ F, Real.exp (1 / (p : ℝ) + 10 * ((1 : ℝ) / p) ^ 2) := by
        apply Finset.prod_le_prod
        · intro p hp
          have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3 p hp
          have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
            apply one_div_le_one_div_of_le (by norm_num); linarith
          have : 0 < 1 - 1 / ((p : ℝ) - 1) := by linarith
          positivity
        · intro p hp; exact factor_le p (hp3 p hp)
    _ = Real.exp (∑ p ∈ F, (1 / (p : ℝ) + 10 * ((1 : ℝ) / p) ^ 2)) := by rw [Real.exp_sum]
    _ ≤ Real.exp ((1 / 2) * Real.log (Real.log z₂ / Real.log z₁) + E / Real.log z₁) := by
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_add_distrib]
        have e : E / Real.log z₁ = (C₁ / 2 + (1 + KA) / 2) / Real.log z₁ + 40 / Real.log z₁ := by
          rw [hE]; ring
        rw [e]; linarith
    _ = Real.sqrt (Real.log z₂ / Real.log z₁) * Real.exp (E / Real.log z₁) := by
        rw [Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hlz2 hlz1)]
        ring_nf
    _ ≤ Real.sqrt (Real.log z₂ / Real.log z₁) * (1 + max 1 (E * Real.exp w₀) / Real.log z₁) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        set w := E / Real.log z₁ with hw
        have hw0 : 0 ≤ w := by positivity
        have hlog2 : Real.log 2 ≤ Real.log z₁ := Real.log_le_log (by norm_num) h1
        have hww : w ≤ w₀ := by
          rw [hw, hw₀]; exact div_le_div_of_nonneg_left hE0 hl2 hlog2
        have e1 : Real.exp w ≤ 1 + w * Real.exp w₀ := by
          have h := Real.add_one_le_exp (-w)
          have hexp : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
          have : Real.exp w ≤ 1 + w * Real.exp w := by
            nlinarith [Real.exp_pos w, Real.exp_pos (-w)]
          have h4 : w * Real.exp w ≤ w * Real.exp w₀ :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hww) hw0
          linarith
        have e2 : w * Real.exp w₀ ≤ max 1 (E * Real.exp w₀) / Real.log z₁ := by
          rw [hw, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (le_max_right _ _) hlz1.le
        linarith
