/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245j_pcount`, Prove2Me theorem 5c48379d-8142-538b-a2f7-c1a9dbd7a206
  https://prove2.me/theorems/5c48379d-8142-538b-a2f7-c1a9dbd7a206
Submission 7c719b8b-b18a-48a7-9901-a07a227007c9 by vincentmele,
  submitted 2026-12-27 03:21 UTC, accepted 2026-12-27 03:22 UTC.
Statement by vincentmele, published 2026-12-27 03:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:22 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245j_pcount`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_5_siegel_walfisz_pi

open L2MinusVanishing

namespace P245JPc

private lemma integrable_inv_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hx]
  apply continuousOn_const.div
  · exact Real.continuousOn_log.mono (fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
  · intro t ht; exact (Real.log_pos (by linarith [ht.1])).ne'

/-- `li Y - li T ≥ (Y - T) / log Y`. -/
private lemma li_diff {T Y : ℝ} (hT : 2 ≤ T) (hTY : T ≤ Y) : (Y - T) / Real.log Y ≤ li Y - li T := by
  have hY : 2 ≤ Y := hT.trans hTY
  have hl : 0 < Real.log Y := Real.log_pos (by linarith)
  have hsub : li Y - li T = ∫ t in T..Y, 1 / Real.log t := by
    unfold li
    exact intervalIntegral.integral_interval_sub_left (integrable_inv_log hY) (integrable_inv_log hT)
  rw [hsub]
  have hint : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume T Y :=
    IntervalIntegrable.mono_set (integrable_inv_log hY) (by
      intro t ht
      rw [Set.uIcc_of_le hTY] at ht
      rw [Set.uIcc_of_le hY]
      exact ⟨by linarith [ht.1], ht.2⟩)
  have hmono : ∫ t in T..Y, 1 / Real.log Y ≤ ∫ t in T..Y, 1 / Real.log t := by
    apply intervalIntegral.integral_mono_on hTY intervalIntegrable_const hint
    intro t ht
    have h2 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact one_div_le_one_div_of_le h2 (Real.log_le_log (by linarith [ht.1]) ht.2)
  rw [intervalIntegral.integral_const] at hmono
  simp only [smul_eq_mul] at hmono
  calc (Y - T) / Real.log Y = (Y - T) * (1 / Real.log Y) := by ring
    _ ≤ _ := hmono

/-- the primes in a class: counting difference -/
private lemma count_ge (x Y : ℝ) (M c : ℕ) (hM : 1 ≤ M) (hT : Real.sqrt x ≤ Y) (hx : 0 < x) :
    (piAP Y M (c : ℤ) : ℝ) - piAP (Real.sqrt x) M (c : ℤ) ≤
      (((Finset.Icc 1 ⌊Y⌋₊).filter
            (fun P : ℕ => P.Prime ∧ Real.sqrt x < P ∧ P ≡ c [MOD M])).card : ℝ) := by
  classical
  have : piAP Y M (c : ℤ) ≤ piAP (Real.sqrt x) M (c : ℤ) +
      ((Finset.Icc 1 ⌊Y⌋₊).filter
            (fun P : ℕ => P.Prime ∧ Real.sqrt x < P ∧ P ≡ c [MOD M])).card := by
    unfold piAP
    calc _ ≤ (((Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ (c : ℤ) [ZMOD M]) ∪
          ((Finset.Icc 1 ⌊Y⌋₊).filter
            (fun P : ℕ => P.Prime ∧ Real.sqrt x < P ∧ P ≡ c [MOD M]))).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hp ⊢
          obtain ⟨⟨h1, h2⟩, hpp, hpm⟩ := hp
          by_cases hlt : (p : ℝ) ≤ Real.sqrt x
          · exact Or.inl ⟨⟨h1, Nat.le_floor hlt⟩, hpp, hpm⟩
          · exact Or.inr ⟨⟨h1, h2⟩, hpp, not_le.1 hlt, Int.natCast_modEq_iff.1 hpm⟩
      _ ≤ _ := Finset.card_union_le _ _
  have h2 : (piAP Y M (c : ℤ) : ℝ) ≤ (piAP (Real.sqrt x) M (c : ℤ) : ℝ) +
      (((Finset.Icc 1 ⌊Y⌋₊).filter
            (fun P : ℕ => P.Prime ∧ Real.sqrt x < P ∧ P ≡ c [MOD M])).card : ℝ) := by
    exact_mod_cast this
  linarith

end P245JPc

open P245JPc in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245j_pcount :
    ∃ x₁ : ℝ, ∀ (x Y : ℝ) (M c : ℕ), x₁ ≤ x → 1 ≤ M → (M : ℝ) ≤ Real.log x → Nat.Coprime c M →
      x ^ (3 / 5 : ℝ) ≤ Y → Y ≤ x →
        Y / (4 * (Nat.totient M : ℝ) * Real.log x) ≤
          (((Finset.Icc 1 ⌊Y⌋₊).filter
            (fun P : ℕ => P.Prime ∧ Real.sqrt x < P ∧ P ≡ c [MOD M])).card : ℝ) := by
  obtain ⟨C, hC⟩ := lemma_4_5_siegel_walfisz_pi 3 (by norm_num)
  set C₀ := max C 0 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  refine ⟨max 1024 (Real.exp (52 * C₀)), fun x Y M c hx hM hMx hcop hY1 hY2 => ?_⟩
  have hx1024 : 1024 ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp (52 * C₀) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  set Lx := Real.log x with hLx
  have hLx52 : 52 * C₀ ≤ Lx := by
    have := Real.log_le_log (Real.exp_pos _) hxe
    rwa [Real.log_exp] at this
  have hLx7 : 6 ≤ Lx := by
    have : Real.log 1024 ≤ Lx := Real.log_le_log (by norm_num) hx1024
    have h2 : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hLx0 : 0 < Lx := by linarith
  set T := Real.sqrt x with hT
  have hT0 : 0 < T := Real.sqrt_pos.2 hx0
  have hT2 : 2 ≤ T := by
    rw [hT]; apply Real.le_sqrt_of_sq_le; linarith
  have hTx : T = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hx10 : 2 ≤ x ^ (1 / 10 : ℝ) := by
    have h1 : (1024 : ℝ) ^ (1 / 10 : ℝ) ≤ x ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hx1024 (by norm_num)
    have h2 : (1024 : ℝ) ^ (1 / 10 : ℝ) = 2 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h2TY : 2 * T ≤ Y := by
    have : x ^ (3 / 5 : ℝ) = x ^ (1 / 2 : ℝ) * x ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have h3 : T * 2 ≤ x ^ (3 / 5 : ℝ) := by
      rw [this, hTx]; exact mul_le_mul_of_nonneg_left hx10 (Real.rpow_nonneg hx0.le _)
    linarith
  have hY0 : 0 < Y := by linarith
  have hTY : T ≤ Y := by linarith
  have hlogY_lo : 3 / 5 * Lx ≤ Real.log Y := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hY1
    rwa [Real.log_rpow hx0] at this
  have hlogY_hi : Real.log Y ≤ Lx := Real.log_le_log hY0 hY2
  have hlogT : Real.log T = Lx / 2 := by
    rw [hTx, Real.log_rpow hx0]; ring
  have hlogYpos : 0 < Real.log Y := by linarith
  have hφpos : (0 : ℝ) < Nat.totient M := by exact_mod_cast Nat.totient_pos.2 (by omega)
  set φ : ℝ := (Nat.totient M : ℝ) with hφ
  have hφM : φ ≤ M := by rw [hφ]; exact_mod_cast Nat.totient_le M
  have hcop' : IsCoprime (c : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  have hA := hC M Y (c : ℤ) hM (by linarith) hcop'
  have hB := hC M T (c : ℤ) hM hT2 hcop'
  have hcount := count_ge x Y M c hM hTY hx0
  have hli := li_diff hT2 hTY
  -- bounds
  have hAe : C * Y / Real.log Y ^ 3 ≤ 5 * C₀ * Y / Lx ^ 3 := by
    have h1 : C * Y ≤ C₀ * Y := mul_le_mul_of_nonneg_right (le_max_left _ _) hY0.le
    have h2 : (3 / 5 * Lx) ^ 3 ≤ Real.log Y ^ 3 := pow_le_pow_left₀ (by positivity) hlogY_lo 3
    calc C * Y / Real.log Y ^ 3 ≤ C₀ * Y / Real.log Y ^ 3 := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ C₀ * Y / (3 / 5 * Lx) ^ 3 := div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      _ ≤ 5 * C₀ * Y / Lx ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ C₀ * Y * Lx ^ 3 := by positivity
        nlinarith
  have hBe : C * T / Real.log T ^ 3 ≤ 8 * C₀ * Y / Lx ^ 3 := by
    have h1 : C * T ≤ C₀ * Y := mul_le_mul (le_max_left _ _) hTY hT0.le hC₀0
    calc C * T / Real.log T ^ 3 ≤ C₀ * Y / Real.log T ^ 3 := div_le_div_of_nonneg_right h1 (by rw [hlogT]; positivity)
      _ = 8 * C₀ * Y / Lx ^ 3 := by rw [hlogT]; field_simp; ring
  have hmain : Y / (2 * φ * Lx) ≤ (li Y - li T) / φ := by
    have h1 : (Y - T) / Real.log Y ≤ li Y - li T := hli
    have h2 : Y / (2 * Lx) ≤ (Y - T) / Real.log Y := by
      rw [div_le_div_iff₀ (by positivity) hlogYpos]
      have h2T : Y ≤ 2 * (Y - T) := by linarith
      calc Y * Real.log Y ≤ Y * Lx := mul_le_mul_of_nonneg_left hlogY_hi hY0.le
        _ ≤ 2 * (Y - T) * Lx := mul_le_mul_of_nonneg_right h2T hLx0.le
        _ = (Y - T) * (2 * Lx) := by ring
    have h3 : Y / (2 * Lx) ≤ li Y - li T := h2.trans h1
    have : Y / (2 * φ * Lx) = (Y / (2 * Lx)) / φ := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right h3 hφpos.le
  have herr : 13 * C₀ * Y / Lx ^ 3 ≤ Y / (4 * φ * Lx) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hφL : φ ≤ Lx := hφM.trans hMx
    have h1 : 52 * C₀ * φ ≤ Lx * Lx :=
      calc 52 * C₀ * φ ≤ Lx * φ := mul_le_mul_of_nonneg_right hLx52 hφpos.le
        _ ≤ Lx * Lx := mul_le_mul_of_nonneg_left hφL hLx0.le
    have e : 13 * C₀ * Y * (4 * φ * Lx) = Y * Lx * (52 * C₀ * φ) := by ring
    rw [e]
    calc Y * Lx * (52 * C₀ * φ) ≤ Y * Lx * (Lx * Lx) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Y * Lx ^ 3 := by ring
  rw [← hφ] at hA hB
  simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hA hB
  rw [← hT] at hcount
  have e1 := (abs_le.1 hA).1
  have e2 := (abs_le.1 hB).2
  have hsplit : (li Y - li T) / φ = li Y / φ - li T / φ := by ring
  have hdiv : Y / (2 * φ * Lx) = 2 * (Y / (4 * φ * Lx)) := by field_simp; ring
  have hsum : 5 * C₀ * Y / Lx ^ 3 + 8 * C₀ * Y / Lx ^ 3 = 13 * C₀ * Y / Lx ^ 3 := by ring
  have s1 : (li Y - li T) / φ - 13 * C₀ * Y / Lx ^ 3 ≤ (piAP Y M (c : ℤ) : ℝ) - piAP T M (c : ℤ) := by
    have a1 : li Y / φ - 5 * C₀ * Y / Lx ^ 3 ≤ (piAP Y M (c : ℤ) : ℝ) := by linarith [e1, hAe]
    have a2 : (piAP T M (c : ℤ) : ℝ) ≤ li T / φ + 8 * C₀ * Y / Lx ^ 3 := by linarith [e2, hBe]
    rw [hsplit, ← hsum]; linarith
  have s2 : Y / (4 * φ * Lx) ≤ (li Y - li T) / φ - 13 * C₀ * Y / Lx ^ 3 := by
    rw [hdiv] at hmain; linarith
  exact (s2.trans s1).trans hcount
