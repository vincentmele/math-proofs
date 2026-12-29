/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.hypothesisU_VS_all`, Prove2Me theorem 96b0d3d1-b736-5094-bc8f-9710f30bf35d
  https://prove2.me/theorems/96b0d3d1-b736-5094-bc8f-9710f30bf35d
Submission ae8c316b-da5f-4288-a8dd-0bf255de5560 by vincentmele,
  submitted 2026-12-27 13:24 UTC, accepted 2026-12-27 13:30 UTC.
Statement by vincentmele, published 2026-12-27 02:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_hypothesisU_VS_all`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_lcmUpTo_facts
import Theorems.Thm_GP2aLowerHalf_p244e_psmooth_upper

namespace GP2aLowerHalf

private theorem p244e_exp_ge (t : ℝ) (ht : 0 ≤ t) : (t / 2) ^ 2 ≤ Real.exp t := by
  have h1 : t / 2 + 1 ≤ Real.exp (t / 2) := Real.add_one_le_exp _
  have h2 : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2]
  have h3 : t / 2 ≤ Real.exp (t / 2) := by linarith
  have h0 : 0 ≤ t / 2 := by linarith
  exact pow_le_pow_left₀ h0 h3 2

private theorem p244e_PiStar_le (x y : ℝ) : (PiStar x y : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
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

private theorem p244e_pi_ge (Y : ℝ) (hY : 144 ≤ Y) :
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
private theorem p244e_lower (hU : HypothesisU) (B : ℝ) (hB : 1 < B) (c' : ℝ) (hc' : 0 < c') :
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
    have := p244e_exp_ge lam hlam0.le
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
  have hpi := p244e_pi_ge Y hY144
  rw [hlam] at hpi
  have hexpη : 2 * lam ≤ Y ^ η := by
    rw [Real.rpow_def_of_pos hY0, hlam]
    have h1 := p244e_exp_ge (lam * η) (by positivity)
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


/-- `Π*(x,y) ≤ Ψ*(x,y)` : `p ↦ p - 1` is an injection. -/
private theorem p244e_PiStar_le_PsiStar (x y : ℝ) : PiStar x y ≤ PsiStar x y := by
  unfold PiStar PsiStar
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun p => p - 1)
  · intro p hp
    obtain ⟨hpp, hpx, hpy⟩ := hp
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
    have h2 := hpp.two_le
    exact ⟨⟨by omega, Nat.le_floor (by
      have : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      linarith)⟩, hpy⟩
  · intro p hp q hq hpq
    have h2 := hp.1.two_le
    have h3 := hq.1.two_le
    simp only at hpq
    omega

private theorem p244e_PsiStar_le_PsiSmooth (x y : ℝ) : PsiStar x y ≤ PsiSmooth x y := by
  unfold PsiStar PsiSmooth
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, fun p hp => ?_⟩
  have hpn : p ∈ n.primeFactors := hp
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn.1).1; omega
  have hfac : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  have h1 : p ≤ p ^ n.factorization p := Nat.le_self_pow hfac.ne' p
  have h2 : p ^ n.factorization p ≤ n.primeFactors.sup (fun p => p ^ n.factorization p) :=
    Finset.le_sup (f := fun p => p ^ n.factorization p) hpn
  have h3 : p ≤ primePowerPart n := by
    unfold primePowerPart
    exact (h1.trans h2).trans (le_max_right _ _)
  exact (Nat.cast_le.2 h3).trans hn.2

/-- `log` grows slower than any multiple of the identity -/
private theorem p244e_log_small (c δ : ℝ) (hδ : 0 < δ) : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ t → Real.log t + c ≤ δ * t := by
  have h := (Real.isLittleO_log_id_atTop).def (show 0 < δ / 2 by positivity)
  obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.1 h
  refine ⟨max (max T1 1) (2 * |c| / δ + 1), by positivity, ?_⟩
  intro t ht
  have h1 : T1 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have h2 : 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have h3 : 2 * |c| / δ + 1 ≤ t := (le_max_right _ _).trans ht
  have h4 := hT1 t h1
  simp only [id, Real.norm_eq_abs] at h4
  have h5 : Real.log t ≤ δ / 2 * t := by
    have h6 := le_abs_self (Real.log t)
    have h7 : |t| = t := abs_of_nonneg (by linarith)
    rw [h7] at h4
    linarith
  have h6 : c ≤ δ / 2 * t := by
    have h7 : 2 * |c| / δ ≤ t := by linarith
    rw [div_le_iff₀ hδ] at h7
    have := le_abs_self c
    nlinarith
  linarith

/-- `u log u ≥ (1 - δ) a λ / B` for `u = a λ / (B log λ)` -/
private theorem p244e_ulogu (a B δ : ℝ) (ha : 0 < a) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ Λ : ℝ, 3 ≤ Λ ∧ ∀ lam : ℝ, Λ ≤ lam →
      (1 - δ) * (a * lam / B) ≤
        (a * lam / (B * Real.log lam)) * Real.log (a * lam / (B * Real.log lam)) := by
  obtain ⟨T₀, hT₀, hT⟩ := p244e_log_small (Real.log B - Real.log a) δ hδ
  refine ⟨max 3 (Real.exp T₀), le_max_left _ _, ?_⟩
  intro lam hlam
  have hl3 : 3 ≤ lam := (le_max_left _ _).trans hlam
  have hlam0 : 0 < lam := by linarith
  have hlog1 : 1 ≤ Real.log lam := by
    rw [Real.le_log_iff_exp_le hlam0]; linarith [Real.exp_one_lt_d9]
  have hlogpos : 0 < Real.log lam := by linarith
  have hT0 : T₀ ≤ Real.log lam := by
    rw [Real.le_log_iff_exp_le hlam0]; exact (le_max_right _ _).trans hlam
  have h1 := hT _ hT0
  have hu0 : 0 < a * lam / (B * Real.log lam) := by positivity
  have hlogu : (1 - δ) * Real.log lam ≤ Real.log (a * lam / (B * Real.log lam)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul ha.ne' hlam0.ne',
      Real.log_mul hB.ne' hlogpos.ne']
    linarith
  calc (1 - δ) * (a * lam / B) = (a * lam / (B * Real.log lam)) * ((1 - δ) * Real.log lam) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlogu hu0.le

/-- the upper bound for `Π*(√Y, y)` from `p244e_psmooth_upper` along `y = (log Y)^B` -/
private theorem p244e_upper (B : ℝ) (hB : 1 < B) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ Λ : ℝ, 24 ≤ Λ ∧ ∀ Y : ℝ, Real.exp Λ ≤ Y →
      (PiStar (Real.sqrt Y) (Real.log Y ^ B) : ℝ) ≤ Y ^ (1 / 2 - 1 / (2 * B) + η / B) := by
  have hB0 : 0 < B := by linarith
  obtain ⟨M, hM⟩ := p244e_psmooth_upper B (B + 1) η hB (by linarith) hη
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = max M 1 := ⟨_, rfl⟩
  have hM'1 : 1 ≤ M' := by rw [hM']; exact le_max_right _ _
  have hMM' : M ≤ M' := by rw [hM']; exact le_max_left _ _
  obtain ⟨Λ1, hΛ1, hΛ1'⟩ := p244e_ulogu (1 / 2) B η (by norm_num) hB0 hη
  refine ⟨max 24 (max Λ1 (max (2 * M' + 1) ((2 : ℝ) ^ (B + 1)))), le_max_left _ _, ?_⟩
  intro Y hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, Real.log Y = lam := ⟨_, rfl⟩
  have hlamΛ := (Real.le_log_iff_exp_le hY0).2 hY
  rw [hlam] at hlamΛ
  obtain ⟨h24, hrest⟩ := max_le_iff.1 hlamΛ
  obtain ⟨hΛ1l, hrest2⟩ := max_le_iff.1 hrest
  obtain ⟨hM2, hpow⟩ := max_le_iff.1 hrest2
  have hlam0 : 0 < lam := by linarith
  have hYexp : Y = Real.exp lam := by rw [← hlam, Real.exp_log hY0]
  have hloglam : 1 ≤ Real.log lam := by
    rw [Real.le_log_iff_exp_le hlam0]; linarith [Real.exp_one_lt_d9]
  have hlogpos : 0 < Real.log lam := by linarith
  have hBlogpos : 0 < B * Real.log lam := by positivity
  have hlogy : Real.log (lam ^ B) = B * Real.log lam := Real.log_rpow hlam0 B
  have hsqrtY : Real.log (Real.sqrt Y) = lam / 2 := by
    rw [Real.log_sqrt hY0.le, hlam]
  have hY1 : 1 < Y := by
    have := Real.add_one_le_exp lam
    rw [← hYexp] at this
    linarith
  -- the data at x = √Y, y = λ^B
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (1 / 2 * lam) / (B * Real.log lam) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hMY : M ≤ Real.sqrt Y := by
    have : lam ≤ Y := by
      have := Real.add_one_le_exp lam
      rw [← hYexp] at this
      linarith
    -- √Y ≥ λ/2 ≥ M'
    have h2 : lam / 2 ≤ Real.sqrt Y := by
      apply Real.le_sqrt_of_sq_le
      have : lam ^ 2 / 4 ≤ Y := by
        have hexp : (lam / 2) ^ 2 ≤ Real.exp lam := by
          have h1 : lam / 2 + 1 ≤ Real.exp (lam / 2) := Real.add_one_le_exp _
          have h2 : Real.exp lam = Real.exp (lam / 2) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [h2]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        rw [hYexp]; nlinarith
      nlinarith
    linarith
  have hεy : Real.log (Real.sqrt Y) ^ B ≤ lam ^ B := by
    rw [hsqrtY]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hB0.le
  have hyu : lam ^ B ≤ Real.log (Real.sqrt Y) ^ (B + 1) := by
    rw [hsqrtY]
    have h1 : (lam / 2) ^ (B + 1) = (lam / 2) ^ B * (lam / 2) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    have h2 : (lam / 2) ^ B = lam ^ B / 2 ^ B := Real.div_rpow hlam0.le (by norm_num) B
    have h3 : (2 : ℝ) ^ (B + 1) = 2 ^ B * 2 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have h4 : (0 : ℝ) < 2 ^ B := Real.rpow_pos_of_pos (by norm_num) B
    have h5 : 0 < lam ^ B := Real.rpow_pos_of_pos hlam0 B
    rw [h1, h2]
    have h6 : 2 ^ B * 2 ≤ lam := by rw [← h3]; exact hpow
    calc lam ^ B = lam ^ B / 2 ^ B * (2 ^ B) := by field_simp
      _ ≤ lam ^ B / 2 ^ B * (lam / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  have hres := hM (Real.sqrt Y) (lam ^ B) hMY hεy hyu
  have hu' : Real.log (Real.sqrt Y) / Real.log (lam ^ B) = u := by
    rw [hsqrtY, hlogy, hu]; ring
  rw [hu'] at hres
  -- u log u ≥ (1 - η)(1/2) λ / B
  have hulog := hΛ1' lam hΛ1l
  rw [← hu] at hulog
  have hPi : (PiStar (Real.sqrt Y) (lam ^ B) : ℝ) ≤ (PsiSmooth (Real.sqrt Y) (lam ^ B) : ℝ) := by
    have h1 : PiStar (Real.sqrt Y) (lam ^ B) ≤ PsiStar (Real.sqrt Y) (lam ^ B) :=
      p244e_PiStar_le_PsiStar _ _
    have h2 : PsiStar (Real.sqrt Y) (lam ^ B) ≤ PsiSmooth (Real.sqrt Y) (lam ^ B) :=
      p244e_PsiStar_le_PsiSmooth _ _
    exact_mod_cast h1.trans h2
  rw [hlam]
  have hexp : Real.exp (-((1 - η) * u * Real.log u)) ≤ Y ^ (-(1 - 2 * η) / (2 * B)) := by
    rw [Real.rpow_def_of_pos hY0, hlam]
    apply Real.exp_le_exp.2
    have h1 : (1 - η) * ((1 - η) * (1 / 2 * lam / B)) ≤ (1 - η) * (u * Real.log u) :=
      mul_le_mul_of_nonneg_left hulog (by linarith)
    have h2 : (1 - 2 * η) * (lam / (2 * B)) ≤ (1 - η) * ((1 - η) * (1 / 2 * lam / B)) := by
      have e : (1 - η) * ((1 - η) * (1 / 2 * lam / B)) = (1 - η) ^ 2 * (lam / (2 * B)) := by
        field_simp
      rw [e]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg η]
    have e2 : lam * (-(1 - 2 * η) / (2 * B)) = -((1 - 2 * η) * (lam / (2 * B))) := by
      field_simp
    rw [e2]
    have : (1 - η) * u * Real.log u = (1 - η) * (u * Real.log u) := by ring
    rw [this]
    linarith
  calc (PiStar (Real.sqrt Y) (lam ^ B) : ℝ) ≤ (PsiSmooth (Real.sqrt Y) (lam ^ B) : ℝ) := hPi
    _ ≤ Real.sqrt Y * Real.exp (-((1 - η) * u * Real.log u)) := hres
    _ ≤ Y ^ (1 / 2 : ℝ) * Y ^ (-(1 - 2 * η) / (2 * B)) := by
        rw [Real.sqrt_eq_rpow]
        gcongr
    _ = Y ^ (1 / 2 - 1 / (2 * B) + η / B) := by
        rw [← Real.rpow_add hY0]; congr 1; field_simp; ring

private theorem p244e_vs_all (hU : HypothesisU) (B : ℝ) (hB : 1 < B) : VS B := by
  have hB0 : 0 < B := by linarith
  intro c hc
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 - 1 / B := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    have : 1 / B < 1 := (div_lt_one hB0).2 hB
    linarith
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min c (g / 4) := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; exact lt_min hc (by positivity)
  have hc'c : c' ≤ c := by rw [hc']; exact min_le_left _ _
  have hc'g : c' ≤ g / 4 := by rw [hc']; exact min_le_right _ _
  obtain ⟨Λ, hΛ24, hΛ⟩ := p244e_lower hU B hB c' hc'0
  -- η with η / B ≤ g / 4  : η = min (1/2) (B g / 4)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 2) (B * g / 4) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := by rw [hη]; exact min_le_left _ _
  have hηg : η / B ≤ g / 4 := by
    rw [div_le_iff₀ hB0]
    have : η ≤ B * g / 4 := by rw [hη]; exact min_le_right _ _
    linarith
  obtain ⟨Λ', hΛ'24, hΛ'⟩ := p244e_upper B hB η hη0 hη1
  refine ⟨Real.exp (max (max Λ Λ') (4 / c')), ?_⟩
  intro Y hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY
  have hlam := (Real.le_log_iff_exp_le hY0).2 hY
  obtain ⟨hlamΛ, hlam2⟩ := max_le_iff.1 hlam
  obtain ⟨hlamΛ1, hlamΛ2⟩ := max_le_iff.1 hlamΛ
  have hΛY : Real.exp Λ ≤ Y := by
    rw [← Real.exp_log hY0]; exact Real.exp_le_exp.2 hlamΛ1
  have hΛ'Y : Real.exp Λ' ≤ Y := by
    rw [← Real.exp_log hY0]; exact Real.exp_le_exp.2 hlamΛ2
  have hlam0 : 0 < Real.log Y := by linarith
  have hY1 : 1 < Y := (Real.log_pos_iff hY0.le).1 hlam0
  have hy1 : 1 ≤ Real.log Y ^ B :=
    Real.one_le_rpow (by linarith) hB0.le
  have hW := hΛ Y hΛY
  have hQ := hΛ' Y hΛ'Y
  -- Lemma 5.1(b)
  have hcard := (lcmUpTo_facts.2.1) _ hy1 Y hY1
  have hcardR : ((supply Y (Real.log Y ^ B)).card : ℝ) =
      (PiStar Y (Real.log Y ^ B) : ℝ) - (PiStar (Real.sqrt Y) (Real.log Y ^ B) : ℝ) := by
    exact_mod_cast hcard
  -- exponent arithmetic: with g = 1 - 1/B
  have e2 : 1 / 2 - 1 / (2 * B) + η / B = g / 2 + η / B := by rw [hg]; field_simp
  have hexp_le : Y ^ (1 / 2 - 1 / (2 * B) + η / B) ≤ Y ^ (3 * g / 4) := by
    apply Real.rpow_le_rpow_of_exponent_le hY1.le
    rw [e2]; linarith
  have hYc : 2 ≤ Y ^ (c' / 2) := by
    rw [Real.rpow_def_of_pos hY0]
    have := Real.add_one_le_exp (Real.log Y * (c' / 2))
    have h2 : 2 ≤ Real.log Y * c' := by
      have := (div_le_iff₀ hc'0).1 (by linarith : 4 / c' ≤ Real.log Y)
      linarith
    nlinarith
  have hYc2 : 2 ≤ Y ^ (g / 8) := by
    -- Y^{g/8} ≥ Y^{c'/2} since c' ≤ g / 4
    have : Y ^ (c' / 2) ≤ Y ^ (g / 8) :=
      Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
    linarith
  have hW1 : Y ^ (1 - 1 / B - c') * Y ^ (c' / 2) = Y ^ (1 - 1 / B - c' / 2) := by
    rw [← Real.rpow_add hY0]; congr 1; ring
  have hW2 : Y ^ (3 * g / 4) * Y ^ (g / 8) ≤ Y ^ (1 - 1 / B - c' / 2) := by
    rw [← Real.rpow_add hY0]
    apply Real.rpow_le_rpow_of_exponent_le hY1.le
    rw [hg]; linarith [hc'g]
  have hWpos : 0 < Y ^ (1 - 1 / B - c' / 2) := Real.rpow_pos_of_pos hY0 _
  have hA : Y ^ (1 - 1 / B - c') ≤ Y ^ (1 - 1 / B - c' / 2) / 2 := by
    have hpos : 0 ≤ Y ^ (1 - 1 / B - c') := by positivity
    nlinarith
  have hQ2 : Y ^ (3 * g / 4) ≤ Y ^ (1 - 1 / B - c' / 2) / 2 := by
    have hpos : 0 ≤ Y ^ (3 * g / 4) := by positivity
    nlinarith
  have hc1 : Y ^ (1 - 1 / B - c) ≤ Y ^ (1 - 1 / B - c') :=
    Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
  rw [hcardR]
  linarith

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_hypothesisU_VS_all (hU : HypothesisU) (B : ℝ) (hB : 1 < B) : VS B := p244e_vs_all hU B hB
