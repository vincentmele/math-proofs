/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244g_grhpass`, Prove2Me theorem 409e59a2-48eb-54de-ada6-570f36c78f24
  https://prove2.me/theorems/409e59a2-48eb-54de-ada6-570f36c78f24
Submission a7c6b0a3-6011-4e06-bee0-e01299d6a1de by vincentmele,
  submitted 2026-12-27 13:34 UTC, accepted 2026-12-27 13:36 UTC.
Statement by vincentmele, published 2026-12-27 13:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244g_grhpass`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_grh_primes_one_mod
import Theorems.Thm_GP2aLowerHalf_one_multiplier
import Theorems.Thm_GP2aLowerHalf_divisors_in_interval
import Theorems.Thm_GP2aLowerHalf_p244g_asym

open GP2aLowerHalf

set_option maxHeartbeats 1000000 in
/-- The passengers of Theorem 1.3 under GRH: one multiplier `h` and at least `Y^{θ(1 − 1/b − 3ε)}` primes
`dh + 1 ∈ (0.55Y, 0.95Y)` with `d ∣ L_y`, where `b = log y / log log Y^θ` (Lemmas 5.4, 5.5 and 5.7). -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244g_grhpass (hGRH : ABCarmichael.GRHStatement) (θ b₁ b₂ ε : ℝ) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1 / 2) (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ y : ℝ, 1 ≤ y →
      b₁ ≤ Real.log y / Real.log (Real.log (Y ^ θ)) → Real.log y / Real.log (Real.log (Y ^ θ)) ≤ b₂ →
      ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y ^ (1 - θ * (1 - ε)) ∧ ∃ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ 0.55 * Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo y) ∧
        Y ^ (θ * (1 - 1 / (Real.log y / Real.log (Real.log (Y ^ θ))) - 3 * ε)) ≤ P.card := by
  obtain ⟨Yθ, hYθ⟩ := grh_primes_one_mod hGRH θ hθ₀ hθ₁
  obtain ⟨T₀, hT₀⟩ := divisors_in_interval b₁ b₂ ε hb₁ hb₁₂ hε₀ hε₁ ε hε₀
  obtain ⟨-, asym2, -⟩ := p244g_asym
  obtain ⟨Ta, -, hTa⟩ := asym2 (1 / 0.29) (θ * ε) (mul_pos hθ₀ hε₀)
  refine ⟨max (max Yθ ((max T₀ 1) ^ (1 / θ))) (max Ta 3), fun Y hY y hy hb1 hb2 => ?_⟩
  obtain ⟨⟨hYθ', hYT⟩, hYa, hY3⟩ := by simpa only [max_le_iff] using hY
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  set b : ℝ := Real.log y / Real.log (Real.log (Y ^ θ)) with hbdef
  have hb0 : 0 < b := by linarith
  set T : ℝ := Y ^ θ with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hY1.le hθ₀.le
  have hTT₀ : T₀ ≤ T := by
    have hm0 : (0 : ℝ) ≤ max T₀ 1 := le_trans zero_le_one (le_max_right _ _)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hm0 _) hYT hθ₀.le
    rw [← Real.rpow_mul hm0, one_div_mul_cancel hθ₀.ne', Real.rpow_one] at h1
    exact le_trans (le_max_left _ _) h1
  -- `|𝒟| ≥ T^{1 − 1/b − ε}` (Lemma 5.4)
  set Ds := divisorsIn (lcmUpTo y) T ε with hDs
  have hDcard : T ^ (1 - 1 / b - ε) ≤ (Ds.card : ℝ) := hT₀ T hTT₀ y hy hb1 hb2
  -- the classes and the multiplier (Lemmas 5.5 and 5.7)
  set Rd : ℕ → Finset ℕ := fun d =>
    (Finset.Iic ⌊Y⌋₊).filter fun p : ℕ => p.Prime ∧ 0.55 * Y < p ∧ (p : ℝ) < 0.95 * Y ∧ p ≡ 1 [MOD d]
    with hRd
  set T₁ : ℝ := T ^ (1 - ε) with hT₁
  have hT₁Y : T₁ = Y ^ (θ * (1 - ε)) := by rw [hT₁, hT, ← Real.rpow_mul hY0.le]
  have hT₁1 : 1 ≤ T₁ := Real.one_le_rpow hT1 (by linarith)
  have hT₁lt : T₁ < Y := by
    rw [hT₁Y]
    calc Y ^ (θ * (1 - ε)) < Y ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hY1 (by nlinarith [mul_pos hθ₀ hε₀])
      _ = Y := Real.rpow_one Y
  have hDsT : ∀ d ∈ Ds, T₁ ≤ d ∧ (d : ℝ) ≤ T ∧ d ∣ lcmUpTo y := by
    intro d hd
    rw [hDs] at hd
    unfold divisorsIn at hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    exact ⟨hd.2.1.le, hd.2.2, hd.1.1⟩
  have hRdlow : ∀ d ∈ Ds, 0.29 * Y / ((d : ℝ) * Real.log Y) ≤ ((Rd d).card : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := by
      have : (1 : ℝ) ≤ d := le_trans hT₁1 (hDsT d hd).1
      exact_mod_cast this
    refine le_trans (hYθ Y hYθ' d hd1 (hDsT d hd).2.1) ?_
    have hsub : {p : ℕ | p.Prime ∧ 0.55 * Y < p ∧ (p : ℝ) < 0.95 * Y ∧ p ≡ 1 [MOD d]} ⊆ (↑(Rd d) : Set ℕ) := by
      intro p hp
      rw [Finset.mem_coe, hRd, Finset.mem_filter, Finset.mem_Iic]
      exact ⟨Nat.le_floor (by linarith [hp.2.2.1]), hp⟩
    have := Set.ncard_le_ncard hsub (Rd d).finite_toSet
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  obtain ⟨h, hh1, hhY, hcnt⟩ := one_multiplier Y T₁ (by linarith) hT₁1 hT₁lt Ds
    (fun d hd => (hDsT d hd).1) Rd (fun d _ p hp => by
      simp only [hRd, Finset.mem_filter] at hp
      exact ⟨hp.2.1, by linarith [hp.2.2.2.1], hp.2.2.2.2⟩)
  refine ⟨h, hh1, ?_, (Ds.filter fun d => d * h + 1 ∈ Rd d).image (fun d => d * h + 1), ?_, ?_⟩
  · calc (h : ℝ) ≤ Y / T₁ := hhY
      _ = Y ^ (1 - θ * (1 - ε)) := by rw [hT₁Y, Real.rpow_sub hY0, Real.rpow_one]
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨d, hd, rfl⟩ := hp
    rw [Finset.mem_filter] at hd
    obtain ⟨hdD, hdR⟩ := hd
    have hdR' := hdR
    simp only [hRd, Finset.mem_filter] at hdR'
    refine ⟨hdR'.2.1, hdR'.2.2.1, by linarith [hdR'.2.2.2.1], ?_⟩
    rw [Nat.add_sub_cancel, mul_comm]
    exact mul_dvd_mul_left h (hDsT d hdD).2.2
  · have hinj : Function.Injective fun d : ℕ => d * h + 1 := fun d₁ d₂ e =>
      Nat.eq_of_mul_eq_mul_right hh1 (Nat.add_right_cancel e)
    rw [Finset.card_image_of_injective _ hinj]
    have hlY : 0 < Real.log Y := Real.log_pos hY1
    -- `Σ |Rd d| ≥ |𝒟| · 0.29 Y/(T log Y)`
    have hsum : (Ds.card : ℝ) * (0.29 * Y / (T * Real.log Y)) ≤ ∑ d ∈ Ds, ((Rd d).card : ℝ) := by
      have h' : ∑ _d ∈ Ds, (0.29 * Y / (T * Real.log Y)) ≤ ∑ d ∈ Ds, ((Rd d).card : ℝ) := by
        refine Finset.sum_le_sum fun d hd => le_trans ?_ (hRdlow d hd)
        have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (by linarith) (hDsT d hd).1
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hd0 hlY)
          (mul_le_mul_of_nonneg_right (hDsT d hd).2.1 hlY.le)
      rwa [Finset.sum_const, nsmul_eq_mul] at h'
    have hchain : T₁ / Y * ((Ds.card : ℝ) * (0.29 * Y / (T * Real.log Y))) ≤
        ((Ds.filter fun d => d * h + 1 ∈ Rd d).card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hsum (div_nonneg (by linarith) hY0.le)) hcnt
    -- the exponents: `0.29 T^{−ε} |𝒟| / log Y ≥ T^{1 − 1/b − 3ε}`
    have hTpos : 0 < T := by linarith
    have hval : T₁ / Y * ((Ds.card : ℝ) * (0.29 * Y / (T * Real.log Y))) =
        T ^ (-ε) * (0.29 / Real.log Y) * Ds.card := by
      have e1 : T₁ / T = T ^ (-ε) := by
        rw [hT₁, ← Real.rpow_sub_one hTpos.ne']; congr 1; ring
      have hYne : Y ≠ 0 := hY0.ne'
      have hTne : T ≠ 0 := hTpos.ne'
      have hlne : Real.log Y ≠ 0 := hlY.ne'
      rw [← e1]
      first | (field_simp; done) | (field_simp; ring)
    rw [hval] at hchain
    have hTa' := hTa Y hYa
    have hTε : Real.log Y ≤ 0.29 * T ^ ε := by
      rw [hT, ← Real.rpow_mul hY0.le]
      have : (1 / 0.29 : ℝ) * Real.log Y = Real.log Y / 0.29 := by ring
      rw [this, div_le_iff₀ (by norm_num)] at hTa'
      linarith
    have hfinal : T ^ (1 - 1 / b - 3 * ε) ≤ T ^ (-ε) * (0.29 / Real.log Y) * Ds.card := by
      have k1 : T ^ (-ε) * T ^ (1 - 1 / b - ε) = T ^ (1 - 1 / b - 2 * ε) := by
        rw [← Real.rpow_add hTpos]; congr 1; ring
      have k2 : T ^ (1 - 1 / b - 3 * ε) = T ^ (1 - 1 / b - 2 * ε) * T ^ (-ε) := by
        rw [← Real.rpow_add hTpos]; congr 1; ring
      have k3 : T ^ (-ε) ≤ 0.29 / Real.log Y := by
        have hTεpos : 0 < T ^ ε := Real.rpow_pos_of_pos hTpos ε
        rw [Real.rpow_neg hTpos.le, le_div_iff₀ hlY, inv_mul_le_iff₀ hTεpos]
        linarith
      have hA0 : 0 ≤ T ^ (1 - 1 / b - 2 * ε) := Real.rpow_nonneg hTpos.le _
      have hc0 : 0 ≤ T ^ (-ε) * (0.29 / Real.log Y) :=
        mul_nonneg (Real.rpow_nonneg hTpos.le _) (div_nonneg (by norm_num) hlY.le)
      calc T ^ (1 - 1 / b - 3 * ε) = T ^ (1 - 1 / b - 2 * ε) * T ^ (-ε) := k2
        _ ≤ T ^ (1 - 1 / b - 2 * ε) * (0.29 / Real.log Y) := mul_le_mul_of_nonneg_left k3 hA0
        _ = T ^ (-ε) * (0.29 / Real.log Y) * T ^ (1 - 1 / b - ε) := by rw [← k1]; ring
        _ ≤ T ^ (-ε) * (0.29 / Real.log Y) * Ds.card := mul_le_mul_of_nonneg_left hDcard hc0
    calc Y ^ (θ * (1 - 1 / b - 3 * ε)) = T ^ (1 - 1 / b - 3 * ε) := by rw [hT, Real.rpow_mul hY0.le]
      _ ≤ _ := hfinal
      _ ≤ _ := hchain
