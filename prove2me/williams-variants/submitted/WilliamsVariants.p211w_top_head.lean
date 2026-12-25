-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P20_TopSplit_1
import Theorems.Thm_ShuniaWilliams_prime_in_progression_uniform
import Theorems.Thm_ShuniaWilliams_proposition_4_1_repaired
import Theorems.Thm_WilliamsVariants_p211w_top_i1
import Theorems.Thm_WilliamsVariants_p211w_top_j1

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
set_option maxHeartbeats 4000000 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ m t : ℕ, 1 < m → Odd m → (t ^ 2 + 1) % m = 0 →
      ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∃ (p₀ : ℕ) (pool : Finset ℕ) (corr : List ℕ) (q : ℕ → ℕ)
        (pairs : ℕ → Finset (Finset ℕ × Finset ℕ)) (D : Subgroup (ZMod (p₀ ^ 2 - 1))ˣ),
        (2 ≤ X) ∧
        (pool.card = ⌊X ^ 6⌋₊) ∧
        ((D.index : ℝ) ≤ X ^ (0.6 : ℝ)) ∧
        (∀ f ∈ pool, Real.log f ≤ C * Real.log X) ∧
        (Real.log p₀ + (corr.map (fun p : ℕ => Real.log p)).sum +
          ∑ r ∈ ShuniaWilliams.blockPrimes pairs corr.length, Real.log r ≤ C * X ^ 3 * Real.log X) ∧
        p₀.Prime ∧
        (p₀ % 24 = 23) ∧
        (∀ f ∈ pool, f.Prime ∧ f % 24 = 11 ∧ (f ^ 2 - 1) ∣ (p₀ ^ 2 - 1) ∧
          p₀ ≡ f [MOD (f ^ 2 - 1) / 2]) ∧
        (∀ r ∈ ShuniaWilliams.blockPrimes pairs corr.length, r.Prime ∧ r % 24 = 11 ∧
          (r ^ 2 - 1) ∣ (p₀ ^ 2 - 1) ∧ p₀ ≡ r [MOD (r ^ 2 - 1) / 2]) ∧
        (∀ p ∈ corr, p.Prime ∧ p % 24 = 11 ∧ (q p = 1 ∨ (q p).Prime) ∧ q p ∣ p + 1 ∧
          Nat.Coprime (q p) ((p ^ 2 - 1) / q p) ∧ (p ^ 2 - 1) / q p ∣ p₀ ^ 2 - 1 ∧
          p₀ ≡ p [MOD (p ^ 2 - 1) / q p / 2]) ∧
        corr.Nodup ∧
        (p₀ ∉ pool ∧ p₀ ∉ corr ∧ p₀ ∉ ShuniaWilliams.blockPrimes pairs corr.length) ∧
        Disjoint pool corr.toFinset ∧
        Disjoint pool (ShuniaWilliams.blockPrimes pairs corr.length) ∧
        Disjoint corr.toFinset (ShuniaWilliams.blockPrimes pairs corr.length) ∧
        (∀ j < corr.length, ∀ uv ∈ pairs j, Disjoint uv.1 uv.2) ∧
        (∀ j < corr.length, ∀ j' < corr.length, ∀ uv ∈ pairs j, ∀ uv' ∈ pairs j',
          (j, uv) ≠ (j', uv') → Disjoint (uv.1 ∪ uv.2) (uv'.1 ∪ uv'.2)) ∧
        (∀ r ∈ pool ∪ corr.toFinset ∪ ShuniaWilliams.blockPrimes pairs corr.length,
          Nat.Coprime r (p₀ ^ 2 - 1)) ∧
        (∀ p ∈ corr, ∀ r ∈ insert p₀ (pool ∪ corr.toFinset ∪
          ShuniaWilliams.blockPrimes pairs corr.length), Nat.Coprime r (q p)) ∧
        (∀ g ∈ D, ∃ T ⊆ corr.toFinset,
          ∏ p ∈ T, (p : ZMod (p₀ ^ 2 - 1)) = (g : ZMod (p₀ ^ 2 - 1))) ∧
        (∀ j < corr.length, ∀ uv ∈ pairs j,
          (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r) [MOD (p₀ ^ 2 - 1) * ((corr.take j).map q).prod]) ∧
        (∀ (j : ℕ) (hj : j < corr.length), ∀ E ⊆ pairs j, (E.card : ℝ) ≤ X ^ (0.6 : ℝ) →
          ∀ a : ZMod (q (corr.get ⟨j, hj⟩)), a ≠ 0 → ∃ T ⊆ pairs j \ E,
            ∏ uv ∈ T, ((∏ r ∈ uv.1, (r : ZMod (q (corr.get ⟨j, hj⟩)))) *
              (∏ r ∈ uv.2, (r : ZMod (q (corr.get ⟨j, hj⟩))))⁻¹) = a) := by
  classical
  obtain ⟨C_pp, hCpp_pos, Z0p, hprog⟩ := ShuniaWilliams.prime_in_progression_uniform
  let C : ℝ := CpConst + 2 + C_pp * (CpConst + 2)
  have hCp_pos : 0 < CpConst := CpConst_pos
  have hCpos : 0 < C := by
    dsimp [C]
    have hprod : 0 < C_pp * (CpConst + 2) :=
      mul_pos hCpp_pos (by linarith)
    linarith
  have hC_ge_Cp : CpConst ≤ C := by
    dsimp [C]
    have hprod : 0 ≤ C_pp * (CpConst + 2) :=
      mul_nonneg hCpp_pos.le (by linarith)
    linarith
  have hC_coef_I : 3 * C_pp ≤ C - 1 := by
    dsimp [C]
    have hCp1 : 1 ≤ CpConst := by linarith [four_pow_le_CpConst]
    have hfactor : (3 : ℝ) ≤ CpConst + 2 := by linarith
    have hprod : 3 * C_pp ≤ C_pp * (CpConst + 2) := by
      have h := mul_le_mul_of_nonneg_left hfactor hCpp_pos.le
      linarith
    linarith
  have hC_coef_II : C_pp ≤ C - CpConst - 1 := by
    dsimp [C]
    have hfactor : (1 : ℝ) ≤ CpConst + 2 := by linarith
    have hprod : C_pp ≤ C_pp * (CpConst + 2) := by
      have h := mul_le_mul_of_nonneg_left hfactor hCpp_pos.le
      linarith
    linarith
  have hCp_gt_two : (2 : ℝ) < CpConst := by linarith [four_pow_le_CpConst]
  obtain ⟨X0_prop, hX0_prop_ge, hprop41⟩ :=
    ShuniaWilliams.proposition_4_1_repaired etaIn alphaIn deltaIn betaIn gammaCov
      etaIn_pos aConst_div_eight_pos alphaIn_lt_etaIn alphaIn_lt_deltaIn
      alphaIn_add_two_delta_lt two_alphaIn_lt_betaIn two_deltaIn_lt_betaIn gammaCov_pos
  obtain ⟨K5, X5, hK5bound⟩ :=
    @ShuniaWilliams.G2b4.row_bad_prime_bound.{0} CpConst hCp_gt_two
  let K5' : ℝ := max K5 0
  have hK5'_nonneg : 0 ≤ K5' := le_max_right _ _
  have hK5_le_K5' : K5 ≤ K5' := le_max_left _ _
  have hevZ0p : ∀ᶠ X : ℝ in Filter.atTop, Z0p ≤ X ^ CpConst :=
    (tendsto_rpow_atTop CpConst_pos).eventually (Filter.eventually_ge_atTop Z0p)
  obtain ⟨X0_Z0p, hX0_Z0p⟩ := Filter.eventually_atTop.mp hevZ0p
  refine ⟨C, hCpos, ?_⟩
  intro m t hm hodd ht
  obtain ⟨B, g', X0_24, hBge, hg48, hgm, hgℓ, hgcop, hX0_24_ge, h24⟩ :=
    G2b2.step24 m t hm hodd ht
  obtain ⟨X0_split, hX0_split_ge, hsplit⟩ :=
    G2b3.section_6_2_case_split aConst bConst epsConst gammaIn
      aConst_pos bConst_pos aConst_lt_bConst bConst_lt_half_one_sub_a
      epsConst_pos epsConst_lt_gammaIn gammaIn_lt_quarter aConst_lt_002
  have ha60_pos : 0 < aConst / 60 := by unfold aConst; norm_num
  have hExpHalfPos : 0 < (1 - aConst) / 2 := by unfold aConst; norm_num
  have hev_log : ∀ᶠ X : ℝ in Filter.atTop, Real.log X ≤ X ^ (aConst / 60) := by
    have h := G2b3.eventually_const_mul_log_le_rpow (C := 1) zero_le_one ha60_pos
    simpa using h
  have hev_log2 : ∀ᶠ X : ℝ in Filter.atTop,
      12 * (Real.log X) ^ 2 ≤ X ^ (aConst / 60) := by
    have := G2b3.eventually_const_mul_log_pow_le_rpow 12 (aConst / 60)
      (by norm_num) ha60_pos 2
    simpa using this
  have hev_2small : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ X ^ (aConst / 60) :=
    (tendsto_rpow_atTop ha60_pos).eventually (Filter.eventually_ge_atTop 2)
  let hconstVal : ℝ := CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (m : ℝ)) + 1000
  have hev_const : ∀ᶠ X : ℝ in Filter.atTop, hconstVal ≤ X ^ (aConst / 60) :=
    (tendsto_rpow_atTop ha60_pos).eventually (Filter.eventually_ge_atTop hconstVal)
  have hev_V : ∀ᶠ X : ℝ in Filter.atTop, 3 < X ^ ((1 - aConst) / 2) := by
    have := (tendsto_rpow_atTop hExpHalfPos).eventually (Filter.eventually_ge_atTop (4 : ℝ))
    filter_upwards [this] with X hX
    linarith
  have hev_s : ∀ᶠ X : ℝ in Filter.atTop,
      X ^ (0.01 : ℝ) ≤ (sCaseII X : ℝ) ∧ (sCaseII X : ℝ) ≤ 2 * X ^ (0.01 : ℝ) ∧
      X ^ (0.02 : ℝ) ≤ (LCaseII X : ℝ) ∧ (LCaseII X : ℝ) ≤ 2 * X ^ (0.02 : ℝ) ∧
      RCaseII X ≤ 2 * X ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX1
    have hs := nat_ceil_rpow_bounds hX1 (by norm_num : 0 ≤ (0.01 : ℝ))
    have hl := nat_ceil_rpow_bounds hX1 (by norm_num : 0 ≤ (0.02 : ℝ))
    have hr : RCaseII X ≤ 2 * X ^ 2 := by
      have h := (nat_ceil_rpow_bounds hX1 (by norm_num : 0 ≤ (2 : ℝ))).2
      simpa [RCaseII] using h
    exact ⟨by simpa [sCaseII] using hs.1, by simpa [sCaseII] using hs.2,
      by simpa [LCaseII] using hl.1, by simpa [LCaseII] using hl.2, hr⟩
  have hev_marginI : ∀ᶠ X : ℝ in Filter.atTop,
      X ^ (1 - alphaIn) + X ^ (0.61 : ℝ) ≤ X ^ (1 - gammaIn) := by
    have h1 : ∀ᶠ X : ℝ in Filter.atTop, 2 * X ^ (1 - alphaIn) ≤ X ^ (1 - gammaIn) :=
      G2b3.eventually_mul_rpow_le_rpow (C := 2) (by norm_num)
        (by linarith [gammaIn_lt_alphaIn])
    filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ)] with X h1X hX1
    have h2 : X ^ (0.61 : ℝ) ≤ X ^ (1 - alphaIn) := by
      have hexp : (0.61 : ℝ) ≤ 1 - alphaIn := by
        have := alphaIn_lt_004; linarith
      exact Real.rpow_le_rpow_of_exponent_le hX1 hexp
    linarith
  have hev_marginDiff : ∀ᶠ X : ℝ in Filter.atTop,
      2 * X ^ (1 - alphaIn) ≤ X ^ (1 - gammaIn) :=
    G2b3.eventually_mul_rpow_le_rpow (C := 2) (by norm_num)
      (by linarith [gammaIn_lt_alphaIn])
  have hev_marginII : ∀ᶠ X : ℝ in Filter.atTop,
      6 * X ^ (0.54 : ℝ) ≤ X ^ (1 - gammaIn) := by
    have h := G2b3.eventually_mul_rpow_le_rpow (C := 6) (by norm_num)
      (by have := gammaIn_lt_quarter; linarith : (0.54 : ℝ) < 1 - gammaIn)
    simpa using h
  have hev_Fmargin : ∀ᶠ X : ℝ in Filter.atTop,
      X ^ (0.61 : ℝ) ≤ X ^ 7 / 2 := by
    have h := G2b3.eventually_mul_rpow_le_rpow (C := 2) (by norm_num)
      (by norm_num : (0.61 : ℝ) < 7)
    filter_upwards [h] with X hX
    have h7 : X ^ (7 : ℝ) = X ^ 7 := Real.rpow_natCast X 7
    rw [h7] at hX
    linarith
  have hev : ∀ᶠ X : ℝ in Filter.atTop,
      16 ≤ X ∧ Real.log X ≤ X ^ (aConst / 60) ∧
      12 * (Real.log X) ^ 2 ≤ X ^ (aConst / 60) ∧
      2 ≤ X ^ (aConst / 60) ∧ hconstVal ≤ X ^ (aConst / 60) ∧
      3 < X ^ ((1 - aConst) / 2) ∧
      (X ^ (0.01 : ℝ) ≤ (sCaseII X : ℝ) ∧ (sCaseII X : ℝ) ≤ 2 * X ^ (0.01 : ℝ) ∧
        X ^ (0.02 : ℝ) ≤ (LCaseII X : ℝ) ∧ (LCaseII X : ℝ) ≤ 2 * X ^ (0.02 : ℝ) ∧
        RCaseII X ≤ 2 * X ^ 2) ∧
      X ^ (1 - alphaIn) + X ^ (0.61 : ℝ) ≤ X ^ (1 - gammaIn) ∧
      2 * X ^ (1 - alphaIn) ≤ X ^ (1 - gammaIn) ∧
      6 * X ^ (0.54 : ℝ) ≤ X ^ (1 - gammaIn) ∧
      X ^ (0.61 : ℝ) ≤ X ^ 7 / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ), hev_log, hev_log2,
      hev_2small, hev_const, hev_V, hev_s, hev_marginI, hev_marginDiff,
      hev_marginII, hev_Fmargin]
      with X hX16 hlog hlog2 h2s hconst hV hs hmI hmD hmII hmF
    exact ⟨hX16, hlog, hlog2, h2s, hconst, hV, hs, hmI, hmD, hmII, hmF⟩
  obtain ⟨X0_ev, hX0_ev⟩ := Filter.eventually_atTop.mp hev
  let X0 : ℝ := max (max (max (max X0_24 X0_split) (max X0_prop X5))
    (max X0_Z0p X0_ev)) 2
  refine ⟨X0, ?_⟩
  intro X hX
  have hXall := hX
  dsimp [X0] at hXall
  simp only [max_le_iff] at hXall
  obtain ⟨⟨⟨⟨hX24, hXsplit⟩, ⟨hXprop, hX5⟩⟩, ⟨hXZ0p, hXev⟩⟩, hX2⟩ := hXall
  have h24data := h24 X hX24
  obtain ⟨P1, P2, F, hP1sub, hP2sub, hFsubP2, hP1card, hP2card, hFcard, hFlog, hsignP⟩ := h24data
  have hcond := hX0_ev X hXev
  obtain ⟨hX16, hlog_small, h12log2_small, h2small, hconst_le, hV_gt3, hs,
    hmarginI, hmarginDiff, hmarginII, hFmargin⟩ := hcond
  obtain ⟨hs_low, hs_high, hl_low, hl_high, hR_high⟩ := hs
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hlog_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlog_ge1 : 1 ≤ Real.log X := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog4 : 1 ≤ Real.log 4 := by rw [h4]; linarith [Real.log_two_gt_d9]
    exact le_trans hlog4 (Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith))
  have hZpos : 0 < X ^ CpConst := Real.rpow_pos_of_pos hXpos _
  have hZ2 : 2 ≤ X ^ CpConst := by
    have hCp1 : 1 ≤ CpConst := by linarith [four_pow_le_CpConst]
    calc (2 : ℝ) ≤ X := by linarith
      _ = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ X ^ CpConst := Real.rpow_le_rpow_of_exponent_le hX1 hCp1
  have hXleZ : X ≤ X ^ CpConst := by
    have hCp1 : 1 ≤ CpConst := by linarith [four_pow_le_CpConst]
    calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ X ^ CpConst := Real.rpow_le_rpow_of_exponent_le hX1 hCp1
  have hZhalf_gt_X : X < X ^ CpConst / 2 := by
    have hCp2 : (2 : ℝ) ≤ CpConst := by linarith [four_pow_le_CpConst]
    have hXsq_le : X ^ (2 : ℝ) ≤ X ^ CpConst :=
      Real.rpow_le_rpow_of_exponent_le hX1 hCp2
    have hgt : X < X ^ (2 : ℝ) / 2 := by
      have hsq : X ^ (2 : ℝ) = X ^ 2 := Real.rpow_natCast X 2
      rw [hsq]
      have hmul : 0 < X * (X - 2) := mul_pos hXpos (by linarith)
      nlinarith
    calc X < X ^ (2 : ℝ) / 2 := hgt
      _ ≤ X ^ CpConst / 2 := by linarith [hXsq_le]
  have hlogX_Z : Real.log (X ^ CpConst) = CpConst * Real.log X :=
    Real.log_rpow hXpos CpConst
  -- smoothFilter data on P1 and P2
  have hP1_mem : ∀ p ∈ P1, p.Prime ∧ X / 2 < (p : ℝ) ∧ (p : ℝ) ≤ X ∧
      p % 48 = 35 ∧ p % m = t % m ∧
      (∀ ℓ ∈ (p - 1).primeFactors, (ℓ : ℝ) ≤ X ^ aConst) ∧
      2 ≤ ((p + 1).primeFactors.filter
        (fun ℓ : ℕ => X ^ aConst < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ X ^ bConst)).card := by
    intro p hp
    have hmem := (mem_smoothFilter (m := m) (t := t) (B := B) (k := 2)
      (a := aConst) (Z := X)).mp (hP1sub hp)
    obtain ⟨hrange, hprime, hlower, hp48, hpm, _, hsmooth, hband⟩ := hmem
    have hupper : (p : ℝ) ≤ X := upper_of_mem_range hXpos.le hrange
    have hband' := hband
    rw [← bConst_eq_zpow] at hband'
    exact ⟨hprime, hlower, hupper, hp48, hpm, hsmooth, hband'⟩
  have hP2_mem : ∀ p ∈ P2, p.Prime ∧ X ^ CpConst / 2 < (p : ℝ) ∧
      (p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧
      (∀ ℓ ∈ (p - 1).primeFactors, (ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧
      KConst ≤ ((p + 1).primeFactors.filter
        (fun ℓ : ℕ => X ^ (aConst / 2) < (ℓ : ℝ) ∧
          (ℓ : ℝ) ≤ (X ^ CpConst) ^ (10 : ℝ) ^ (-4 : ℤ))).card := by
    intro p hp
    have hmem := (mem_smoothFilter (m := m) (t := t) (B := B) (k := KConst)
      (a := aConst / (2 * CpConst)) (Z := X ^ CpConst)).mp (hP2sub hp)
    obtain ⟨hrange, hprime, hlower, hp48, hpm, _, hsmooth, hband⟩ := hmem
    have hupper : (p : ℝ) ≤ X ^ CpConst := upper_of_mem_range hZpos.le hrange
    have hreq := rpow_Z_eq X hXpos
    refine ⟨hprime, hlower, hupper, hp48, hpm, ?_, ?_⟩
    · intro ℓ hℓ
      have := hsmooth ℓ hℓ
      rwa [hreq] at this
    · have := hband
      rwa [hreq] at this
  -- split P1
  have hP1_split : ∀ p ∈ P1, p.Prime ∧ X / 2 < (p : ℝ) ∧ (p : ℝ) ≤ X ∧
      (∀ ℓ ∈ (p - 1).primeFactors, (ℓ : ℝ) ≤ X ^ aConst) ∧
      2 ≤ ((p + 1).primeFactors.filter
        (fun ℓ : ℕ => X ^ aConst < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ X ^ bConst)).card := by
    intro p hp
    obtain ⟨hprime, hlow, hhigh, _, _, hsmooth, hband⟩ := hP1_mem p hp
    exact ⟨hprime, hlow, hhigh, hsmooth, hband⟩
  have hsplitRes := hsplit X hXsplit P1 hP1_split hP1card
  rcases hsplitRes with hcaseI | hcaseII
  · exact WilliamsVariants.p211w_top_i1 X C_pp C rfl _ rfl hCpp_pos Z0p hprog hCp_pos hC_ge_Cp hC_coef_I X0_prop hprop41 K5 X5 K5' rfl hK5'_nonneg X0_Z0p hX0_Z0p m t hm hodd ht B g' hconstVal rfl hX2 hXprop hXZ0p P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hsignP hX16 hlog_small h12log2_small h2small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hZ2 hXleZ hZhalf_gt_X hlogX_Z hP1_mem hP2_mem hcaseI
  · exact WilliamsVariants.p211w_top_j1 X C_pp C rfl _ rfl hCpp_pos Z0p hprog hCp_pos hC_ge_Cp hC_coef_II X0_prop hprop41 K5 X5 hK5bound K5' rfl hK5'_nonneg hK5_le_K5' X0_Z0p hX0_Z0p m t hm hodd ht B g' hconstVal rfl hX2 hXprop hX5 hXZ0p P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hsignP hX16 hlog_small h12log2_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hZ2 hXleZ hZhalf_gt_X hlogX_Z hP1_mem hP2_mem hcaseII
