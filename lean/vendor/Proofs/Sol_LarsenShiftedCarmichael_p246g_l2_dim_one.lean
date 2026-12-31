/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246g_l2_dim_one`, Prove2Me theorem 24b9c6ad-907d-5bd3-a2a4-5fc5563f11b6
  https://prove2.me/theorems/24b9c6ad-907d-5bd3-a2a4-5fc5563f11b6
Submission 8f1ddd84-0ad5-42cf-8f64-94c78c6187ba by vincentmele,
  submitted 2026-12-29 17:48 UTC, accepted 2026-12-29 17:51 UTC.
Statement by vincentmele, published 2026-12-29 17:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:51 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_dim_one`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Theorems.Thm_MertensTheorems_mertens_second


namespace L2Aux

open MathlibNt.SieveTheory.SwitchingPrinciple
open scoped Classical

/-- Mertens' second theorem in the form `∑_{a ≤ p ≤ b} 1/p ≤ loglog b - loglog a + C / log a`. -/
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
    have h2 := Finset.sum_Ico_consecutive f (Nat.zero_le a) (Nat.le_succ a)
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
  have h1a : 1 / (a : ℝ) ≤ 1 / Real.log a := by
    apply one_div_le_one_div_of_le hla hlog_le
  have e1 := (abs_le.mp hSb).2
  have e2 := (abs_le.mp hSa).1
  have hCb : C / Real.log b ≤ C / Real.log a := div_le_div_of_nonneg_left hC hla hlb
  have : (2 * C + 1) / Real.log a = 2 * (C / Real.log a) + 1 / Real.log a := by ring
  rw [this]
  have : 1 / (a : ℝ) ≤ 1 / Real.log a := h1a
  linarith

/-- The same with real endpoints. -/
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
  have hlogb : Real.log b ≤ Real.log z₂ :=
    Real.log_le_log (by have : (2:ℝ) ≤ b := by exact_mod_cast ha.trans hab
                        linarith) hbz
  have hb2 : 0 < Real.log b := Real.log_pos (by
    have : (2:ℝ) ≤ b := by exact_mod_cast ha.trans hab
    linarith)
  have hllb : Real.log (Real.log b) ≤ Real.log (Real.log z₂) := Real.log_le_log hb2 hlogb
  -- log z₁ ≤ log a + 1
  have hlza : Real.log z₁ ≤ Real.log a + 1 := by
    have : Real.log z₁ ≤ Real.log ((a : ℝ) + 1) := Real.log_le_log hz1 hza.le
    have h2 : Real.log ((a : ℝ) + 1) = Real.log a + Real.log (1 + 1 / (a : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have h3 : Real.log (1 + 1 / (a : ℝ)) ≤ 1 / (a : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1 / (a : ℝ) by positivity); linarith
    have h4 : 1 / (a : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hlaz : Real.log a ≤ Real.log z₁ := Real.log_le_log (by positivity) haz
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hla2 : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) haR
  have h3 : Real.log z₁ ≤ 3 * Real.log a := by linarith
  have hinv : 1 / Real.log a ≤ 3 / Real.log z₁ := by
    rw [div_le_div_iff₀ hla hlz1]; linarith
  -- loglog z₁ - loglog a ≤ 1 / log a
  have hdd : Real.log (Real.log z₁) - Real.log (Real.log a) ≤ 1 / Real.log a := by
    rw [← Real.log_div hlz1.ne' hla.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hla.ne', div_le_div_iff_of_pos_right hla]
    have : Real.log z₁ ≤ Real.log ((a : ℝ) + 1) := Real.log_le_log hz1 hza.le
    have h2 : Real.log ((a : ℝ) + 1) = Real.log a + Real.log (1 + 1 / (a : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have h3 : Real.log (1 + 1 / (a : ℝ)) ≤ 1 / (a : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1 / (a : ℝ) by positivity); linarith
    have h4 : 1 / (a : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hC1 : C₀ / Real.log a ≤ 3 * C₀ / Real.log z₁ := by
    rw [div_le_div_iff₀ hla hlz1]; nlinarith
  have hrw : Real.log (Real.log z₂ / Real.log z₁) = Real.log (Real.log z₂) - Real.log (Real.log z₁) := by
    have : 0 < Real.log z₂ := lt_of_lt_of_le hlz1 (Real.log_le_log hz1 h12)
    rw [Real.log_div this.ne' hlz1.ne']
  rw [hrw]
  have hsplit : 3 * (C₀ + 1) / Real.log z₁ = 3 * C₀ / Real.log z₁ + 3 / Real.log z₁ := by ring
  rw [hsplit]
  linarith

private lemma tail_sq (z₁ z₂ : ℝ) (h1 : 2 ≤ z₁) (h12 : z₁ ≤ z₂) :
    ∑ p ∈ (Finset.Ico ⌊z₁⌋₊ (⌊z₂⌋₊ + 1)).filter Nat.Prime, ((1 : ℝ) / p) ^ 2 ≤ 4 / Real.log z₁ := by
  have ha : 2 ≤ ⌊z₁⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  set a := ⌊z₁⌋₊ with hadef
  set b := ⌊z₂⌋₊ with hbdef
  have hz1 : 0 < z₁ := by linarith
  have hlz1 : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hza : z₁ < a + 1 := Nat.lt_floor_add_one z₁
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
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
        have : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [this]; ring
    _ ≤ 4 / z₁ := by
        rw [div_le_div_iff₀ (by linarith) hz1]; nlinarith
    _ ≤ 4 / Real.log z₁ := by
        apply div_le_div_of_nonneg_left (by norm_num) hlz1
        have := Real.log_le_sub_one_of_pos hz1; linarith

private lemma inv_one_sub_le {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1 / 2) :
    (1 - ν)⁻¹ ≤ Real.exp (ν + 2 * ν ^ 2) := by
  have hpos : 0 < 1 - ν := by linarith
  have h2 : (1 - ν)⁻¹ ≤ 1 + ν + 2 * ν ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith [sq_nonneg ν, mul_nonneg (sq_nonneg ν) (by linarith : 0 ≤ 1 - 2 * ν)]
  have h3 : 1 + (ν + 2 * ν ^ 2) ≤ Real.exp (ν + 2 * ν ^ 2) := Real.add_one_le_exp _ |>.trans' (by linarith)
  linarith

end L2Aux

open L2Aux Filter
open MathlibNt.SieveTheory.SwitchingPrinciple

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_dim_one : ∃ K : ℝ, 2 ≤ K ∧ ∀ S : BoundingSieve,
    (∀ p : ℕ, p.Prime → p ∣ S.prodPrimes →
      S.nu p ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ∧ S.nu p ≤ 1 / 2) →
    MathlibNt.SieveTheory.SwitchingPrinciple.HasDimensionOneLocalProductBound S K := by
  obtain ⟨C₁, hC₁, hm⟩ := mertens_real
  set E : ℝ := C₁ + 40 with hE
  have hE0 : 0 ≤ E := by positivity
  set w₀ : ℝ := E / Real.log 2 with hw₀
  refine ⟨max 2 (E * Real.exp w₀), le_max_left _ _, ?_⟩
  intro S hS z₁ z₂ h1 h12
  have hz1 : 0 < z₁ := by linarith
  have hlz1 : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hlz2 : 0 < Real.log z₂ := lt_of_lt_of_le hlz1 (Real.log_le_log hz1 h12)
  set a := ⌊z₁⌋₊ with hadef
  set b := ⌊z₂⌋₊ with hbdef
  set F := S.prodPrimes.primeFactors.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) with hF
  set T := (Finset.Ico a (b + 1)).filter Nat.Prime with hT
  have hFT : F ⊆ T := by
    intro p hp
    simp only [hF, Finset.mem_filter, Nat.mem_primeFactors] at hp
    simp only [hT, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, hp.1.1⟩
    · exact Nat.floor_le_floor hp.2.1 |>.trans (by simp)
    · exact Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)
  have hnu : ∀ p ∈ F, 0 < S.nu p ∧ S.nu p ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ∧ S.nu p ≤ 1 / 2 := by
    intro p hp
    simp only [hF, Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact ⟨S.nu_pos_of_prime p hp.1.1 hp.1.2.1, hS p hp.1.1 hp.1.2.1⟩
  -- each factor
  have hfac : ∀ p ∈ F, (1 - S.nu p)⁻¹ ≤ Real.exp (1 / (p : ℝ) + 10 * ((1 : ℝ) / p) ^ 2) := by
    intro p hp
    obtain ⟨hpos, hle, hhalf⟩ := hnu p hp
    have hpp : p.Prime := by
      simp only [hF, Finset.mem_filter, Nat.mem_primeFactors] at hp; exact hp.1.1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    refine (inv_one_sub_le hpos.le hhalf).trans (Real.exp_le_exp.mpr ?_)
    have hpp0 : 0 < (p : ℝ) := by linarith
    set u : ℝ := 1 / (p : ℝ) with hu
    have hu0 : 0 < u := by positivity
    have hup : u ≤ 1 / 2 := by rw [hu]; rw [div_le_div_iff₀ hpp0 (by norm_num)]; linarith
    have h2p : 2 / (p : ℝ) ^ 2 = 2 * u ^ 2 := by rw [hu]; field_simp
    have hle' : S.nu p ≤ u + 2 * u ^ 2 := by rw [← h2p]; exact hle
    have hν2 : S.nu p ^ 2 ≤ (u + 2 * u ^ 2) ^ 2 := by
      exact pow_le_pow_left₀ hpos.le hle' 2
    nlinarith [sq_nonneg u]
  calc ∏ p ∈ F, (1 - S.nu p)⁻¹
      ≤ ∏ p ∈ F, Real.exp (1 / (p : ℝ) + 10 * ((1 : ℝ) / p) ^ 2) := by
        apply Finset.prod_le_prod
        · intro p hp
          obtain ⟨hpos, hle, hhalf⟩ := hnu p hp
          have : 0 < 1 - S.nu p := by linarith
          positivity
        · exact hfac
    _ = Real.exp (∑ p ∈ F, (1 / (p : ℝ) + 10 * ((1 : ℝ) / p) ^ 2)) := by rw [Real.exp_sum]
    _ ≤ Real.exp (∑ p ∈ T, (1 / (p : ℝ) + 10 * ((1 : ℝ) / p) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        apply Finset.sum_le_sum_of_subset_of_nonneg hFT
        intro i _ _; positivity
    _ ≤ Real.exp (Real.log (Real.log z₂ / Real.log z₁) + E / Real.log z₁) := by
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1' := hm z₁ z₂ h1 h12
        have h2' := tail_sq z₁ z₂ h1 h12
        have : E / Real.log z₁ = C₁ / Real.log z₁ + 10 * (4 / Real.log z₁) := by
          rw [hE]; ring
        rw [this]
        linarith
    _ = Real.log z₂ / Real.log z₁ * Real.exp (E / Real.log z₁) := by
        rw [Real.exp_add, Real.exp_log (div_pos hlz2 hlz1)]
    _ ≤ Real.log z₂ / Real.log z₁ * (1 + max 2 (E * Real.exp w₀) / Real.log z₁) := by
        apply mul_le_mul_of_nonneg_left _ (div_pos hlz2 hlz1).le
        set w := E / Real.log z₁ with hw
        have hw0 : 0 ≤ w := by positivity
        have hlog2 : Real.log 2 ≤ Real.log z₁ := Real.log_le_log (by norm_num) h1
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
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
        have e2 : w * Real.exp w₀ ≤ max 2 (E * Real.exp w₀) / Real.log z₁ := by
          rw [hw, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right ((le_max_right _ _)) hlz1.le
        linarith
