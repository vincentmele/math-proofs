/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244f_supply`, Prove2Me theorem dc1be83d-c1ee-5ff6-9e0b-e8b25f0de176
  https://prove2.me/theorems/dc1be83d-c1ee-5ff6-9e0b-e8b25f0de176
Submission 013686b2-f81d-46cf-8380-fb4ac855332b by vincentmele,
  submitted 2026-12-27 13:32 UTC, accepted 2026-12-27 13:34 UTC.
Statement by vincentmele, published 2026-12-27 13:00 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244f_supply`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_divisors_in_interval
import Theorems.Thm_GP2aLowerHalf_one_multiplier

open GP2aLowerHalf

/-- The primes in `(√Y, Y]` that are `≡ 1 (mod d)`, and the difference of the two counting functions. -/
private theorem p244f_supply_card (Y : ℝ) (hY : 1 < Y) (d : ℕ) :
    (((Finset.Iic ⌊Y⌋₊).filter fun p : ℕ => p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]).card : ℝ) =
      (piOneMod Y d : ℝ) - (piOneMod (Real.sqrt Y) d : ℝ) := by
  classical
  set R : Finset ℕ := (Finset.Iic ⌊Y⌋₊).filter fun p : ℕ => p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]
    with hR
  set S1 : Set ℕ := {p : ℕ | p.Prime ∧ (p : ℝ) ≤ Real.sqrt Y ∧ p ≡ 1 [MOD d]} with hS1
  set S2 : Set ℕ := {p : ℕ | p.Prime ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]} with hS2
  have hY0 : 0 < Y := by linarith
  have hfin2 : S2.Finite := by
    refine (Finset.Iic ⌊Y⌋₊).finite_toSet.subset ?_
    intro p hp
    simp only [Finset.coe_Iic, Set.mem_Iic]
    exact Nat.le_floor hp.2.1
  have hsq : Real.sqrt Y ≤ Y := by
    rw [Real.sqrt_le_left hY0.le]; nlinarith only [hY]
  have hsub : S1 ⊆ S2 := fun p hp => ⟨hp.1, hp.2.1.trans hsq, hp.2.2⟩
  have hfin1 : S1.Finite := hfin2.subset hsub
  have hdisj : Disjoint S1 (R : Set ℕ) := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    simp only [hR, Finset.coe_filter, Set.mem_setOf_eq] at hp2
    have := hp2.2.2.1
    have := hp1.2.1
    linarith
  have hunion : S1 ∪ (R : Set ℕ) = S2 := by
    ext p
    simp only [Set.mem_union, hS1, hS2, hR, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Iic]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.1.trans hsq, h.2.2⟩
      · exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · rintro ⟨hp, hpY, hmod⟩
      by_cases h : (p : ℝ) ≤ Real.sqrt Y
      · exact Or.inl ⟨hp, h, hmod⟩
      · exact Or.inr ⟨Nat.le_floor hpY, hp, not_le.1 h, hpY, hmod⟩
  have hcard : S2.ncard = S1.ncard + R.card := by
    rw [← hunion, Set.ncard_union_eq hdisj hfin1 R.finite_toSet, Set.ncard_coe_finset]
  unfold piOneMod
  have : (S2.ncard : ℝ) = S1.ncard + R.card := by exact_mod_cast hcard
  show (R.card : ℝ) = (S2.ncard : ℝ) - (S1.ncard : ℝ)
  linarith

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244f_supply (θ B : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB : 1 < B) (hAP : APStarB θ B)
    (c : ℝ) (hc : 0 < c) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ (h : ℕ) (P : Finset ℕ), 1 ≤ h ∧ (h : ℝ) ≤ Y ∧
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B)) ∧
      Y ^ (θ * (1 - 1 / B) - c) ≤ (P.card : ℝ) := by
  classical
  set ε : ℝ := min (c / 4) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεc : ε ≤ c / 4 := min_le_left _ _
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨Y₁, hY₁⟩ := hAP ε hε0
  obtain ⟨T₀, hT₀⟩ := divisors_in_interval B (B + 1) ε hB (by linarith) hε0 hε1 (c / 4) (by linarith)
  set Λ₀ : ℝ := max (1 / θ + 1) (Real.exp (-(B + 1) * Real.log θ)) with hΛ₀
  have hΛ1 : 1 / θ + 1 ≤ Λ₀ := le_max_left _ _
  have hΛ2 : Real.exp (-(B + 1) * Real.log θ) ≤ Λ₀ := le_max_right _ _
  refine ⟨max (max Y₁ 2) (max ((max T₀ 1) ^ (1 / θ)) (Real.exp Λ₀)), ?_⟩
  intro Y hY
  have hYY₁ : Y₁ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hY2 : 2 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hYT : (max T₀ 1) ^ (1 / θ) ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
  have hYΛ : Real.exp Λ₀ ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  set l : ℝ := Real.log Y with hl
  have hlΛ : Λ₀ ≤ l := (Real.le_log_iff_exp_le hY0).2 hYΛ
  have hθl : 1 + θ ≤ θ * l := by
    have h1 : 1 / θ + 1 ≤ l := le_trans hΛ1 hlΛ
    have h2 : 1 / θ ≤ l - 1 := by linarith
    rw [div_le_iff₀ hθ0] at h2
    linarith only [h2]
  have hl1 : 1 < l := by
    have : 1 / θ + 1 ≤ l := le_trans hΛ1 hlΛ
    have : 0 < 1 / θ := by positivity
    linarith
  have hl0 : 0 < l := by linarith
  -- T = Y^θ
  set T : ℝ := Y ^ θ with hT
  have hTpos : 0 < T := Real.rpow_pos_of_pos hY0 _
  have hT1 : 1 ≤ T := Real.one_le_rpow hY1.le hθ0.le
  have hTT₀ : T₀ ≤ T := by
    have h1 : ((max T₀ 1) ^ (1 / θ)) ^ θ ≤ Y ^ θ := Real.rpow_le_rpow (by positivity) hYT hθ0.le
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hθ0.ne', Real.rpow_one] at h1
    exact le_trans (le_max_left _ _) h1
  have hlogT : Real.log T = θ * l := by rw [hT, Real.log_rpow hY0]
  have hθlpos : 0 < θ * l := by positivity
  have hlogθl : Real.log (θ * l) = Real.log θ + Real.log l := Real.log_mul hθ0.ne' hl0.ne'
  have hloglogpos : 0 < Real.log (θ * l) := Real.log_pos (by linarith)
  have hlθ : Real.log (θ * l) ≤ Real.log l :=
    Real.log_le_log hθlpos (mul_le_of_le_one_left hl0.le hθ1.le)
  have hlogθ0 : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hloglam : -(B + 1) * Real.log θ ≤ Real.log l := by
    have : Real.exp (-(B + 1) * Real.log θ) ≤ l := le_trans hΛ2 hlΛ
    exact (Real.le_log_iff_exp_le hl0).2 this
  -- the value of b
  have hlogy : Real.log (l ^ B) = B * Real.log l := Real.log_rpow hl0 B
  have hb1 : B ≤ Real.log (l ^ B) / Real.log (Real.log T) := by
    rw [hlogT, hlogy, le_div_iff₀ hloglogpos]
    exact mul_le_mul_of_nonneg_left hlθ (by linarith)
  have hb2 : Real.log (l ^ B) / Real.log (Real.log T) ≤ B + 1 := by
    rw [hlogT, hlogy, div_le_iff₀ hloglogpos, hlogθl]
    linarith only [hloglam]
  have hy1 : 1 ≤ l ^ B := Real.one_le_rpow hl1.le (by linarith)
  have hDin := hT₀ T hTT₀ (l ^ B) hy1 hb1 hb2
  set b : ℝ := Real.log (l ^ B) / Real.log (Real.log T) with hb
  set Ds : Finset ℕ := divisorsIn (lcmUpTo (l ^ B)) T ε with hDs
  have hB0 : 0 < B := by linarith
  have hDcard : T ^ (1 - 1 / B - c / 4) ≤ (Ds.card : ℝ) := by
    refine le_trans ?_ hDin
    refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
    have : 1 / b ≤ 1 / B := one_div_le_one_div_of_le hB0 hb1
    linarith
  -- the sets of primes
  set Rd : ℕ → Finset ℕ := fun d => (Finset.Iic ⌊Y⌋₊).filter fun p : ℕ =>
    p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d] with hRd
  have hDmem : ∀ d ∈ Ds, T ^ (1 - ε) < (d : ℝ) ∧ (d : ℝ) ≤ T ∧ d ∣ lcmUpTo (l ^ B) := by
    intro d hd
    simp only [hDs, divisorsIn, Finset.mem_filter, Nat.mem_divisors] at hd
    exact ⟨hd.2.1, hd.2.2, hd.1.1⟩
  have hT₀1 : 1 ≤ T ^ (1 - ε) := Real.one_le_rpow hT1 (by linarith)
  have hT₀Y : T ^ (1 - ε) < Y := by
    rw [hT, ← Real.rpow_mul hY0.le]
    have : θ * (1 - ε) < 1 := by linarith only [mul_pos hθ0 hε0, hθ1]
    calc Y ^ (θ * (1 - ε)) < Y ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hY1 this
      _ = Y := Real.rpow_one Y
  obtain ⟨h, hh1, hhY, hmult⟩ := one_multiplier Y (T ^ (1 - ε)) hY2 hT₀1 hT₀Y Ds
    (fun d hd => (hDmem d hd).1.le) Rd
    (fun d hd p hp => by
      simp only [hRd, Finset.mem_filter] at hp
      exact ⟨hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩)
  set Df : Finset ℕ := Ds.filter fun d => d * h + 1 ∈ Rd d with hDf
  refine ⟨h, Df.image fun d => d * h + 1, hh1, ?_, ?_, ?_⟩
  · refine le_trans hhY ?_
    rw [div_le_iff₀ (by linarith only [hT₀1])]
    exact le_mul_of_one_le_right hY0.le hT₀1
  · intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hp
    simp only [hDf, Finset.mem_filter] at hd
    have hp' := hd.2
    simp only [hRd, Finset.mem_filter] at hp'
    refine ⟨hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, ?_⟩
    have : d * h + 1 - 1 = d * h := by omega
    rw [this, mul_comm d h]
    exact Nat.mul_dvd_mul_left h (hDmem d hd.1).2.2
  · -- the count
    have hinj : Function.Injective fun d : ℕ => d * h + 1 := by
      intro d d' hdd
      have : d * h = d' * h := by simpa using hdd
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    rw [Finset.card_image_of_injective _ hinj]
    have hAP' := hY₁ Y hYY₁
    -- AP*
    have hsumR : ∑ d ∈ Ds, ((Rd d).card : ℝ) = ∑ d ∈ Ds, ((piOneMod Y d : ℝ) - (piOneMod (Real.sqrt Y) d : ℝ)) :=
      Finset.sum_congr rfl fun d _ => p244f_supply_card Y hY1 d
    have hAP2 : Y ^ (-ε) * ∑ d ∈ Ds, Y / (d : ℝ) ≤ ∑ d ∈ Ds, ((Rd d).card : ℝ) := by
      rw [hsumR]
      have : Ds = divisorsIn (lcmUpTo (Real.log Y ^ B)) (Y ^ θ) ε := rfl
      exact hAP'
    have hsumY : (Ds.card : ℝ) * (Y / T) ≤ ∑ d ∈ Ds, Y / (d : ℝ) := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun d hd => ?_
      have h1 := hDmem d hd
      have h2 : 1 ≤ T ^ (1 - ε) := hT₀1
      have hd0 : (0 : ℝ) < d := by linarith [h1.1]
      exact div_le_div_of_nonneg_left hY0.le hd0 h1.2.1
    -- the main inequality
    have hYε : 0 < Y ^ (-ε) := Real.rpow_pos_of_pos hY0 _
    have h1 : T ^ (1 - ε) / Y * (Y ^ (-ε) * ((Ds.card : ℝ) * (Y / T))) ≤ (Df.card : ℝ) := by
      refine le_trans ?_ hmult
      have h2 : Y ^ (-ε) * ((Ds.card : ℝ) * (Y / T)) ≤ ∑ d ∈ Ds, ((Rd d).card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hsumY hYε.le) hAP2
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hTe : T ^ (1 - ε) = T * T ^ (-ε) := by
      rw [← Real.rpow_one_add' hTpos.le (by linarith)]; ring_nf
    have hkey : T ^ (1 - ε) / Y * (Y ^ (-ε) * ((Ds.card : ℝ) * (Y / T))) =
        (Ds.card : ℝ) * (T ^ (-ε) * Y ^ (-ε)) := by
      rw [hTe]; field_simp
    rw [hkey] at h1
    refine le_trans ?_ h1
    -- the exponents
    have hTpow : ∀ s : ℝ, T ^ s = Y ^ (θ * s) := by
      intro s; rw [hT, ← Real.rpow_mul hY0.le]
    have hmain : Y ^ (θ * (1 - 1 / B) - c) ≤
        T ^ (1 - 1 / B - c / 4) * (T ^ (-ε) * Y ^ (-ε)) := by
      rw [hTpow, hTpow, ← Real.rpow_add hY0, ← Real.rpow_add hY0]
      refine Real.rpow_le_rpow_of_exponent_le hY1.le ?_
      have e1 : θ * (c / 4) ≤ c / 4 := mul_le_of_le_one_left (by linarith) hθ1.le
      have e2 : θ * ε ≤ ε := mul_le_of_le_one_left hε0.le hθ1.le
      linarith only [e1, e2, hεc, hε0]
    calc Y ^ (θ * (1 - 1 / B) - c) ≤ T ^ (1 - 1 / B - c / 4) * (T ^ (-ε) * Y ^ (-ε)) := hmain
      _ ≤ (Ds.card : ℝ) * (T ^ (-ε) * Y ^ (-ε)) :=
          mul_le_mul_of_nonneg_right hDcard (by positivity)
