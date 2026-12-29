/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.hypothesisU_VS`, Prove2Me theorem d5bc783e-96bf-5592-a22e-15ef50d5498b
  https://prove2.me/theorems/d5bc783e-96bf-5592-a22e-15ef50d5498b
Submission 1807a7ee-bae5-4d0d-80d3-ddc98d9a24f5 by vincentmele,
  submitted 2026-12-27 02:01 UTC, accepted 2026-12-27 02:07 UTC.
Statement by vincentmele, published 2026-12-26 21:08 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:07 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_hypothesisU_VS`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_GP2aLowerHalf_lcmUpTo_facts

namespace GP2aLowerHalf

private theorem p244b_exp_ge (t : ℝ) (ht : 0 ≤ t) : (t / 2) ^ 2 ≤ Real.exp t := by
  have h1 : t / 2 + 1 ≤ Real.exp (t / 2) := Real.add_one_le_exp _
  have h2 : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2]
  have h3 : t / 2 ≤ Real.exp (t / 2) := by linarith
  have h0 : 0 ≤ t / 2 := by linarith
  exact pow_le_pow_left₀ h0 h3 2

private theorem p244b_PiStar_le (x y : ℝ) : (PiStar x y : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
  have : PiStar x y ≤ ⌊x⌋₊ := by
    unfold PiStar
    calc {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ (primePowerPart (p - 1) : ℝ) ≤ y}.ncard
        ≤ ((Finset.Icc 1 ⌊x⌋₊ : Finset ℕ) : Set ℕ).ncard := by
          apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
          intro p hp
          simp only [Finset.coe_Icc, Set.mem_Icc]
          exact ⟨hp.1.one_lt.le, Nat.le_floor hp.2.1⟩
      _ = ⌊x⌋₊ := by rw [Set.ncard_coe_finset]; simp
  exact_mod_cast this

private theorem p244b_pi_ge (Y : ℝ) (hY : 144 ≤ Y) :
    Y / (2 * Real.log Y) ≤ (Nat.primeCounting ⌊Y⌋₊ : ℝ) := by
  have hY1 : 1 < Y := by linarith
  have hlogpos : 0 < Real.log Y := Real.log_pos hY1
  refine le_trans ?_ (Chebyshev.pi_ge' hY1)
  rw [show Y / (2 * Real.log Y) = (Y / 2) / Real.log Y by field_simp]
  apply div_le_div_of_nonneg_right _ hlogpos.le
  have hs : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt (by linarith)
  have hs12 : 12 ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have h12 : 12 * Real.sqrt Y ≤ Y := by nlinarith
  have hlog : Real.log Y ≤ 2 * Real.sqrt Y - 2 := by
    have h1 : Real.log (Real.sqrt Y) = Real.log Y / 2 := Real.log_sqrt (by linarith)
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0:ℝ) < Y))
    linarith
  have hlogY2 : Real.log (Y + 2) ≤ Real.log 2 + Real.log Y := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have h3 : (Y - 1) * 0.6931471803 ≤ (Y - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left l2a.le (by linarith)
  linarith

/-- The lower bound for `Π*` from Hypothesis U along `y = (log Y)^B`. -/
private theorem p244b_lower (hU : HypothesisU) (B : ℝ) (hB : 2 < B) (c' : ℝ) (hc' : 0 < c') :
    ∃ Λ : ℝ, 24 ≤ Λ ∧ ∀ Y : ℝ, Real.exp Λ ≤ Y →
      Y ^ (1 - 1 / B - c' / 2) ≤ (PiStar Y (Real.log Y ^ B) : ℝ) := by
  have hB0 : 0 < B := by linarith
  obtain ⟨M, hM⟩ := hU (B - 1) (by linarith) (B * c' / 4) (by positivity)
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = max M 1 := ⟨_, rfl⟩
  have hM'1 : 1 ≤ M' := by rw [hM']; exact le_max_right _ _
  have hMM' : M ≤ M' := by rw [hM']; exact le_max_left _ _
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = c' / 4 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  refine ⟨max 24 (max M' (max ((2 * B * M') ^ 2) (8 / η ^ 2))), le_max_left _ _, ?_⟩
  intro Y hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, Real.log Y = lam := ⟨_, rfl⟩
  have hlamΛ := (Real.le_log_iff_exp_le hY0).2 hY
  rw [hlam] at hlamΛ
  obtain ⟨h24, hrest⟩ := max_le_iff.1 hlamΛ
  obtain ⟨hM'l, hrest2⟩ := max_le_iff.1 hrest
  obtain ⟨hsq, h8⟩ := max_le_iff.1 hrest2
  have hlam0 : 0 < lam := by linarith
  have hYexp : Y = Real.exp lam := by rw [← hlam, Real.exp_log hY0]
  have hY144 : 144 ≤ Y := by
    have := p244b_exp_ge lam hlam0.le
    rw [← hYexp] at this
    nlinarith
  have hloglam : 1 ≤ Real.log lam := by
    rw [Real.le_log_iff_exp_le hlam0]; linarith [Real.exp_one_lt_d9]
  have hBlog : 1 ≤ B * Real.log lam := by nlinarith
  have hBlogpos : 0 < B * Real.log lam := by linarith
  have hlogy : Real.log (lam ^ B) = B * Real.log lam := Real.log_rpow hlam0 B
  -- u
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = lam / (B * Real.log lam) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu_le : u ≤ lam := by rw [hu]; exact div_le_self hlam0.le hBlog
  have huM : M' ≤ u := by
    rw [hu, le_div_iff₀ hBlogpos]
    have hs : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0.le
    have hs0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
    have hs1 : 2 * B * M' ≤ Real.sqrt lam := by
      apply Real.le_sqrt_of_sq_le hsq
    have hlogle : Real.log lam ≤ 2 * Real.sqrt lam := by
      have h1 : Real.log (Real.sqrt lam) = Real.log lam / 2 := Real.log_sqrt hlam0.le
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hlam0)
      linarith
    calc M' * (B * Real.log lam) ≤ M' * (B * (2 * Real.sqrt lam)) := by gcongr
      _ = (2 * B * M') * Real.sqrt lam := by ring
      _ ≤ Real.sqrt lam * Real.sqrt lam := by gcongr
      _ = lam := by nlinarith
  have hulog : u * Real.log u ≤ lam / B := by
    calc u * Real.log u ≤ u * Real.log lam :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hu0 hu_le) hu0.le
      _ = lam / B := by rw [hu]; field_simp
  -- apply Hypothesis U
  have hMY : M ≤ Y := by
    have := Real.add_one_le_exp lam
    rw [← hYexp] at this
    linarith
  have hMy : M ≤ lam ^ B := by
    have h1 : lam ^ (1 : ℝ) ≤ lam ^ B :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at h1
    linarith
  have hMu : M ≤ Real.log Y / Real.log (lam ^ B) := by
    rw [hlam, hlogy, ← hu]; linarith
  have hεy : Real.log Y ^ (1 + (B - 1)) ≤ lam ^ B := by
    rw [hlam, show 1 + (B - 1) = B by ring]
  have hres := (hM Y (lam ^ B) hMY hMy hMu hεy).1
  rw [hlam, hlogy, ← hu] at hres
  -- the lower bound for π
  have hpi := p244b_pi_ge Y hY144
  rw [hlam] at hpi
  have hexpη : 2 * lam ≤ Y ^ η := by
    rw [Real.rpow_def_of_pos hY0, hlam]
    have h1 := p244b_exp_ge (lam * η) (by positivity)
    have h2 : 8 ≤ lam * η ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at h8; linarith
    refine le_trans ?_ h1
    nlinarith [sq_nonneg (lam * η / 2), hlam0, hη0]
  have hY1η : Y ^ (1 - η) ≤ Y / (2 * lam) := by
    rw [Real.rpow_sub hY0, Real.rpow_one]
    exact div_le_div_of_nonneg_left hY0.le (by positivity) hexpη
  have hexp1 : Real.exp (-((1 + B * c' / 4) * lam / B)) ≤
      Real.exp (-((1 + B * c' / 4) * u * Real.log u)) := by
    apply Real.exp_le_exp.2
    have : (1 + B * c' / 4) * u * Real.log u ≤ (1 + B * c' / 4) * (lam / B) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hulog (by positivity)
    have e : (1 + B * c' / 4) * lam / B = (1 + B * c' / 4) * (lam / B) := by ring
    linarith
  have hsplit : Y ^ (1 - 1 / B - c' / 2) =
      Y ^ (1 - η) * Real.exp (-((1 + B * c' / 4) * lam / B)) := by
    rw [Real.rpow_def_of_pos hY0, Real.rpow_def_of_pos hY0, ← Real.exp_add, hlam]
    congr 1
    rw [hη]; field_simp; ring
  rw [hlam] at *
  calc Y ^ (1 - 1 / B - c' / 2)
      = Y ^ (1 - η) * Real.exp (-((1 + B * c' / 4) * lam / B)) := hsplit
    _ ≤ (Nat.primeCounting ⌊Y⌋₊ : ℝ) * Real.exp (-((1 + B * c' / 4) * lam / B)) := by
        gcongr
        exact hY1η.trans hpi
    _ ≤ (Nat.primeCounting ⌊Y⌋₊ : ℝ) * Real.exp (-((1 + B * c' / 4) * u * Real.log u)) := by
        gcongr
    _ ≤ _ := hres

private theorem p244b_vs_main (hU : HypothesisU) (B : ℝ) (hB : 2 < B) : VS B := by
  have hB0 : 0 < B := by linarith
  intro c hc
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 / 2 - 1 / B := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    have : 1 / B < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hB
    linarith
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min c (g / 2) := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; exact lt_min hc (by positivity)
  have hc'c : c' ≤ c := by rw [hc']; exact min_le_left _ _
  have hc'g : c' ≤ g / 2 := by rw [hc']; exact min_le_right _ _
  obtain ⟨Λ, hΛ24, hΛ⟩ := p244b_lower hU B hB c' hc'0
  refine ⟨Real.exp (max Λ (2 / c')), ?_⟩
  intro Y hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY
  have hlam := (Real.le_log_iff_exp_le hY0).2 hY
  obtain ⟨hlamΛ, hlam2⟩ := max_le_iff.1 hlam
  have hΛY : Real.exp Λ ≤ Y := by
    rw [← Real.exp_log hY0]; exact Real.exp_le_exp.2 hlamΛ
  have hlam0 : 0 < Real.log Y := by linarith
  have hY1 : 1 < Y := (Real.log_pos_iff hY0.le).1 hlam0
  have hy1 : 1 ≤ Real.log Y ^ B :=
    Real.one_le_rpow (by linarith) hB0.le
  have hW := hΛ Y hΛY
  -- Lemma 5.1(b)
  have hcard := (lcmUpTo_facts.2.1) _ hy1 Y hY1
  have hcardR : ((supply Y (Real.log Y ^ B)).card : ℝ) =
      (PiStar Y (Real.log Y ^ B) : ℝ) - (PiStar (Real.sqrt Y) (Real.log Y ^ B) : ℝ) := by
    exact_mod_cast hcard
  have hQ : (PiStar (Real.sqrt Y) (Real.log Y ^ B) : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
    refine (p244b_PiStar_le _ _).trans ?_
    rw [← Real.sqrt_eq_rpow]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  -- exponent arithmetic
  have hYc : 2 ≤ Y ^ (c' / 2) := by
    rw [Real.rpow_def_of_pos hY0]
    have := Real.add_one_le_exp (Real.log Y * (c' / 2))
    have h2 : 2 ≤ Real.log Y * c' := by
      have := (div_le_iff₀ hc'0).1 hlam2
      linarith
    nlinarith
  have hW1 : Y ^ (1 - 1 / B - c') * Y ^ (c' / 2) = Y ^ (1 - 1 / B - c' / 2) := by
    rw [← Real.rpow_add hY0]; congr 1; ring
  have hW2 : Y ^ (1 / 2 : ℝ) * Y ^ (g - c' / 2) = Y ^ (1 - 1 / B - c' / 2) := by
    rw [← Real.rpow_add hY0]; congr 1; rw [hg]; ring
  have hgc : Y ^ (c' / 2) ≤ Y ^ (g - c' / 2) :=
    Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
  have hWpos : 0 < Y ^ (1 - 1 / B - c' / 2) := Real.rpow_pos_of_pos hY0 _
  have hhalf : 0 ≤ Y ^ (1 / 2 : ℝ) := by positivity
  have hA : Y ^ (1 - 1 / B - c') ≤ Y ^ (1 - 1 / B - c' / 2) / 2 := by
    have hpos : 0 ≤ Y ^ (1 - 1 / B - c') := by positivity
    nlinarith
  have hQ2 : Y ^ (1 / 2 : ℝ) ≤ Y ^ (1 - 1 / B - c' / 2) / 2 := by
    nlinarith
  have hc : Y ^ (1 - 1 / B - c) ≤ Y ^ (1 - 1 / B - c') :=
    Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
  rw [hcardR]
  linarith

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_hypothesisU_VS (hU : HypothesisU) (B : ℝ) (hB : 2 < B) : VS B := p244b_vs_main hU B hB
