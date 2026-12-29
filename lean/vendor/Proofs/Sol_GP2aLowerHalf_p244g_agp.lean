/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244g_agp`, Prove2Me theorem db168f2e-aaab-529a-92a8-b41f22177a07
  https://prove2.me/theorems/db168f2e-aaab-529a-92a8-b41f22177a07
Submission 3fa565a9-9807-4761-83b5-09cb59acdd55 by vincentmele,
  submitted 2026-12-27 13:32 UTC, accepted 2026-12-27 13:34 UTC.
Statement by vincentmele, published 2026-12-27 13:01 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244g_agp`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_one_multiplier
import Theorems.Thm_GP2aLowerHalf_divisors_in_interval

open GP2aLowerHalf

/-- The primes `p ∈ (√Y, Y]` with `p ≡ 1 (mod d)` are at least `π(Y; d, 1) − π(√Y; d, 1)` in number. -/
private lemma pi_diff_le (Y : ℝ) (d : ℕ) :
    (piOneMod Y d : ℝ) - piOneMod (Real.sqrt Y) d ≤
      (((Finset.Iic ⌊Y⌋₊).filter fun p : ℕ => p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]).card : ℝ) := by
  set Rd := (Finset.Iic ⌊Y⌋₊).filter fun p : ℕ => p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]
  set Bs : Set ℕ := {p : ℕ | p.Prime ∧ (p : ℝ) ≤ Real.sqrt Y ∧ p ≡ 1 [MOD d]}
  have hBs : Bs.Finite := (Set.finite_Iic ⌊Real.sqrt Y⌋₊).subset fun p hp =>
    Set.mem_Iic.2 (Nat.le_floor hp.2.1)
  have hsub : {p : ℕ | p.Prime ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]} ⊆ (↑Rd : Set ℕ) ∪ Bs := by
    intro p hp
    by_cases h : (p : ℝ) ≤ Real.sqrt Y
    · exact Or.inr ⟨hp.1, h, hp.2.2⟩
    · left
      simp only [Finset.coe_filter, Finset.mem_Iic, Set.mem_setOf_eq, Rd]
      exact ⟨Nat.le_floor hp.2.1, hp.1, lt_of_not_ge h, hp.2.1, hp.2.2⟩
  have h1 := Set.ncard_le_ncard hsub ((Rd.finite_toSet).union hBs)
  have h2 := Set.ncard_union_le (↑Rd : Set ℕ) Bs
  rw [Set.ncard_coe_finset] at h2
  unfold piOneMod
  have h3 : ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]}.ncard : ℝ) ≤ Rd.card + Bs.ncard := by
    exact_mod_cast le_trans h1 h2
  linarith

set_option maxHeartbeats 1000000 in
/-- The supply of Alford, Granville and Pomerance at level `θ`, from `AP*(θ; B)`: one multiplier `h` and at least
`Y^{θ(1 − 1/B) − 3ε}` primes `dh + 1 ∈ (√Y, Y]` with `d ∣ L_{(log Y)^B}`. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244g_agp (θ B ε : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hB : 1 < B) (hAP : APStarB θ B)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y ^ (1 - θ * (1 - ε)) ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B)) ∧
      Y ^ (θ * (1 - 1 / B) - 3 * ε) ≤ P.card := by
  obtain ⟨YA, hYA⟩ := hAP ε hε₀
  obtain ⟨T₀, hT₀⟩ := divisors_in_interval B (2 * B) ε hB (by linarith) hε₀ hε₁ ε hε₀
  have hB0 : 0 < B := by linarith
  have hlθ : Real.log θ < 0 := Real.log_neg hθ₀ hθ₁
  refine ⟨max (max YA (Real.exp (Real.exp (max 1 (-2 * Real.log θ)))))
    (max ((max T₀ 1) ^ (1 / θ)) 3), fun Y hY => ?_⟩
  obtain ⟨⟨hYA', hYe⟩, hYT, hY3⟩ := by simpa only [max_le_iff] using hY
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  -- `log Y ≥ e^{max(1, −2 log θ)}`, so `log log Y ≥ max(1, −2 log θ)`
  have hlY : Real.exp (max 1 (-2 * Real.log θ)) ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hY0]; exact hYe
  have hlY0 : 0 < Real.log Y := lt_of_lt_of_le (Real.exp_pos _) hlY
  have hLL : max 1 (-2 * Real.log θ) ≤ Real.log (Real.log Y) := by
    rw [Real.le_log_iff_exp_le hlY0]; exact hlY
  have hLL1 : 1 ≤ Real.log (Real.log Y) := le_trans (le_max_left _ _) hLL
  have hLLθ : -2 * Real.log θ ≤ Real.log (Real.log Y) := le_trans (le_max_right _ _) hLL
  have hlY1 : 1 ≤ Real.log Y := by
    have := Real.add_one_le_exp (max 1 (-2 * Real.log θ))
    have h' : (1 : ℝ) ≤ max 1 (-2 * Real.log θ) := le_max_left _ _
    linarith
  -- the scale `T = Y^θ`, the smoothness `y = (log Y)^B`, the ratio `b = log y / log log T ∈ [B, 2B]`
  set T : ℝ := Y ^ θ with hT
  set y : ℝ := Real.log Y ^ B with hy
  have hT1 : 1 ≤ T := Real.one_le_rpow hY1.le hθ₀.le
  have hTT₀ : T₀ ≤ T := by
    have hm0 : (0 : ℝ) ≤ max T₀ 1 := le_trans zero_le_one (le_max_right _ _)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hm0 _) hYT hθ₀.le
    rw [← Real.rpow_mul hm0, one_div_mul_cancel hθ₀.ne', Real.rpow_one] at h1
    exact le_trans (le_max_left _ _) h1
  have hy1 : 1 ≤ y := Real.one_le_rpow hlY1 hB0.le
  have hlogy : Real.log y = B * Real.log (Real.log Y) := Real.log_rpow hlY0 B
  have hlogT : Real.log (Real.log T) = Real.log θ + Real.log (Real.log Y) := by
    rw [hT, Real.log_rpow hY0, Real.log_mul hθ₀.ne' hlY0.ne']
  have hden : 0 < Real.log (Real.log T) := by rw [hlogT]; linarith
  have hb₁ : B ≤ Real.log y / Real.log (Real.log T) := by
    rw [le_div_iff₀ hden, hlogy, hlogT]; nlinarith
  have hb₂ : Real.log y / Real.log (Real.log T) ≤ 2 * B := by
    rw [div_le_iff₀ hden, hlogy, hlogT]; nlinarith
  have hbpos : 0 < Real.log y / Real.log (Real.log T) := lt_of_lt_of_le hB0 hb₁
  -- `|𝒟| ≥ T^{1 − 1/B − ε}` (Lemma 5.4)
  set Ds := divisorsIn (lcmUpTo y) T ε with hDs
  have hDcard : T ^ (1 - 1 / B - ε) ≤ (Ds.card : ℝ) := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hT1 ?_) (hT₀ T hTT₀ y hy1 hb₁ hb₂)
    have := one_div_le_one_div_of_le hB0 hb₁
    linarith
  -- the classes `Rd d` and the multiplier (Lemma 5.7)
  set Rd : ℕ → Finset ℕ := fun d =>
    (Finset.Iic ⌊Y⌋₊).filter fun p : ℕ => p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d] with hRd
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
  obtain ⟨h, hh1, hhY, hcnt⟩ := one_multiplier Y T₁ (by linarith) hT₁1 hT₁lt Ds
    (fun d hd => (hDsT d hd).1) Rd (fun d _ p hp => by
      simp only [hRd, Finset.mem_filter] at hp
      exact ⟨hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩)
  refine ⟨h, hh1, ?_, (Ds.filter fun d => d * h + 1 ∈ Rd d).image (fun d => d * h + 1), ?_, ?_⟩
  · calc (h : ℝ) ≤ Y / T₁ := hhY
      _ = Y ^ (1 - θ * (1 - ε)) := by
          rw [hT₁Y, Real.rpow_sub hY0, Real.rpow_one]
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨d, hd, rfl⟩ := hp
    rw [Finset.mem_filter] at hd
    obtain ⟨hdD, hdR⟩ := hd
    have hdR' := hdR
    simp only [hRd, Finset.mem_filter] at hdR'
    refine ⟨hdR'.2.1, hdR'.2.2.1, hdR'.2.2.2.1, ?_⟩
    rw [Nat.add_sub_cancel, mul_comm]
    exact mul_dvd_mul_left h (hDsT d hdD).2.2
  · have hinj : Function.Injective fun d : ℕ => d * h + 1 := fun d₁ d₂ e => by
      exact Nat.eq_of_mul_eq_mul_right hh1 (Nat.add_right_cancel e)
    rw [Finset.card_image_of_injective _ hinj]
    -- `Σ |Rd d| ≥ Y^{−ε} Σ Y/d ≥ Y^{−ε} |𝒟| Y/T`
    have hsum1 : ∑ d ∈ Ds, ((piOneMod Y d : ℝ) - piOneMod (Real.sqrt Y) d) ≤ ∑ d ∈ Ds, ((Rd d).card : ℝ) :=
      Finset.sum_le_sum fun d _ => pi_diff_le Y d
    have hsum2 : (Ds.card : ℝ) * (Y / T) ≤ ∑ d ∈ Ds, Y / (d : ℝ) := by
      have h' : ∑ _d ∈ Ds, (Y / T) ≤ ∑ d ∈ Ds, Y / (d : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (by linarith) (hDsT d hd).1
        exact div_le_div_of_nonneg_left hY0.le hd0 (hDsT d hd).2.1
      rwa [Finset.sum_const, nsmul_eq_mul] at h'
    have hAPY := hYA Y hYA'
    have hYε : 0 < Y ^ (-ε) := Real.rpow_pos_of_pos hY0 _
    have hchain : T₁ / Y * (Y ^ (-ε) * ((Ds.card : ℝ) * (Y / T))) ≤
        ((Ds.filter fun d => d * h + 1 ∈ Rd d).card : ℝ) := by
      refine le_trans ?_ hcnt
      have hTY : 0 ≤ T₁ / Y := div_nonneg (by linarith) hY0.le
      refine mul_le_mul_of_nonneg_left ?_ hTY
      refine le_trans (mul_le_mul_of_nonneg_left hsum2 hYε.le) (le_trans hAPY hsum1)
    -- the exponents
    have hval : T₁ / Y * (Y ^ (-ε) * ((Ds.card : ℝ) * (Y / T))) = Y ^ (-(θ * ε) - ε) * Ds.card := by
      rw [hT₁Y, hT]
      have hYθ : 0 < Y ^ θ := Real.rpow_pos_of_pos hY0 θ
      have hYne : Y ≠ 0 := hY0.ne'
      have hYθne : Y ^ θ ≠ 0 := hYθ.ne'
      have e1 : Y ^ (-(θ * ε) - ε) = Y ^ (θ * (1 - ε)) * Y ^ (-ε) / Y ^ θ := by
        rw [← Real.rpow_add hY0, ← Real.rpow_sub hY0]; ring_nf
      rw [e1]; field_simp
    rw [hval] at hchain
    have hTD : Y ^ (θ * (1 - 1 / B - ε)) ≤ (Ds.card : ℝ) := by
      rw [Real.rpow_mul hY0.le]; exact hDcard
    calc Y ^ (θ * (1 - 1 / B) - 3 * ε) ≤ Y ^ (-(θ * ε) - ε + θ * (1 - 1 / B - ε)) :=
          Real.rpow_le_rpow_of_exponent_le hY1.le (by nlinarith [mul_pos hε₀ (sub_pos.2 hθ₁)])
      _ = Y ^ (-(θ * ε) - ε) * Y ^ (θ * (1 - 1 / B - ε)) := Real.rpow_add hY0 _ _
      _ ≤ Y ^ (-(θ * ε) - ε) * Ds.card := mul_le_mul_of_nonneg_left hTD (Real.rpow_nonneg hY0.le _)
      _ ≤ _ := hchain
