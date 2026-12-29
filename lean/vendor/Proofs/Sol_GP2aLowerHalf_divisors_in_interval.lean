/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.divisors_in_interval`, Prove2Me theorem 13ff3f83-2ad4-5eae-b6c2-db7d0cb80142
  https://prove2.me/theorems/13ff3f83-2ad4-5eae-b6c2-db7d0cb80142
Submission 78ac7d9f-bae6-4cc8-a4bb-923e48f6742d by vincentmele,
  submitted 2026-12-27 13:24 UTC, accepted 2026-12-27 13:27 UTC.
Statement by vincentmele, published 2026-12-27 02:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_divisors_in_interval`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_lcmUpTo_facts
import Theorems.Thm_GP2aLowerHalf_p244e_psmooth_lower
import Theorems.Thm_GP2aLowerHalf_p244e_psmooth_upper

namespace GP2aLowerHalf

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

/-- `u log u ≥ (1 - δ) a λ / b` for `u = a λ / (b log λ)`, uniformly for `0 < b ≤ B₂` -/
private theorem p244e_ulogu (a B₂ δ : ℝ) (ha : 0 < a) (hB : 0 < B₂) (hδ : 0 < δ) :
    ∃ Λ : ℝ, 3 ≤ Λ ∧ ∀ lam : ℝ, Λ ≤ lam → ∀ b : ℝ, 0 < b → b ≤ B₂ →
      (1 - δ) * (a * lam / b) ≤
        (a * lam / (b * Real.log lam)) * Real.log (a * lam / (b * Real.log lam)) := by
  obtain ⟨T₀, hT₀, hT⟩ := p244e_log_small (Real.log B₂ - Real.log a) δ hδ
  refine ⟨max 3 (Real.exp T₀), le_max_left _ _, ?_⟩
  intro lam hlam b hb hbB
  have hl3 : 3 ≤ lam := (le_max_left _ _).trans hlam
  have hlam0 : 0 < lam := by linarith
  have hlog1 : 1 ≤ Real.log lam := by
    rw [Real.le_log_iff_exp_le hlam0]; linarith [Real.exp_one_lt_d9]
  have hlogpos : 0 < Real.log lam := by linarith
  have hT0 : T₀ ≤ Real.log lam := by
    rw [Real.le_log_iff_exp_le hlam0]; exact (le_max_right _ _).trans hlam
  have h1 := hT _ hT0
  have hu0 : 0 < a * lam / (b * Real.log lam) := by positivity
  have hlogb : Real.log b ≤ Real.log B₂ := Real.log_le_log hb hbB
  have hlogu : (1 - δ) * Real.log lam ≤ Real.log (a * lam / (b * Real.log lam)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul ha.ne' hlam0.ne',
      Real.log_mul hb.ne' hlogpos.ne']
    linarith
  calc (1 - δ) * (a * lam / b) = (a * lam / (b * Real.log lam)) * ((1 - δ) * Real.log lam) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlogu hu0.le

/-- the divisors of `L_y` in `(T^{1-ε}, T]` number at least `Ψ*(T,y) - Ψ*(T^{1-ε},y)` -/
private theorem p244e_card_ge (y : ℝ) (hy : 1 ≤ y) (T ε : ℝ) :
    (PsiStar T y : ℝ) - (PsiStar (T ^ (1 - ε)) y : ℝ) ≤ ((divisorsIn (lcmUpTo y) T ε).card : ℝ) := by
  have hsub : (((Finset.Icc 1 ⌊T⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y) \
      ((Finset.Icc 1 ⌊T ^ (1 - ε)⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y)) ⊆
        divisorsIn (lcmUpTo y) T ε := by
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hn
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
    rw [Finset.mem_Icc] at hn1
    have hnd : n ∣ lcmUpTo y := (lcmUpTo_facts.1 y hy n hn1.1).2 hn2
    unfold divisorsIn
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨hnd, ?_⟩, ?_, ?_⟩
    · unfold lcmUpTo; exact Nat.lcmUpto_ne_zero _
    · have h1 : ¬ (n ∈ Finset.Icc 1 ⌊T ^ (1 - ε)⌋₊) := fun h => hn3 ⟨h, hn2⟩
      rw [Finset.mem_Icc] at h1
      have h2 : ⌊T ^ (1 - ε)⌋₊ < n := by
        by_contra hc
        exact h1 ⟨hn1.1, not_lt.1 hc⟩
      exact Nat.lt_of_floor_lt h2
    · exact (Nat.le_floor_iff' (by omega)).1 hn1.2
  have h1 := Finset.le_card_sdiff
    ((Finset.Icc 1 ⌊T ^ (1 - ε)⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y)
    ((Finset.Icc 1 ⌊T⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y)
  have h2 := Finset.card_le_card hsub
  have h3 : (PsiStar T y) - (PsiStar (T ^ (1 - ε)) y) ≤ (divisorsIn (lcmUpTo y) T ε).card := by
    unfold PsiStar; omega
  have h4 : ((PsiStar T y - PsiStar (T ^ (1 - ε)) y : ℕ) : ℝ) ≤ ((divisorsIn (lcmUpTo y) T ε).card : ℝ) :=
    by exact_mod_cast h3
  have h5 : (PsiStar T y : ℝ) - (PsiStar (T ^ (1 - ε)) y : ℝ) ≤
      ((PsiStar T y - PsiStar (T ^ (1 - ε)) y : ℕ) : ℝ) := by
    rcases le_total (PsiStar (T ^ (1 - ε)) y) (PsiStar T y) with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h
  linarith


/-- the arithmetic of the exponents -/
private theorem p244e_expo (lam s ε δ δ₀ κ0 b₁ : ℝ) (hlam : 0 < lam) (hs : 0 < s) (hb₁ : 1 < b₁)
    (hsb : s ≤ 1 / b₁) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ δ / 2)
    (hδ₀2 : δ₀ ≤ κ0 / 6) (hδ₀3 : δ₀ ≤ 1 / 2) (hκ0 : κ0 = ε * (1 - 1 / b₁)) (hδ : 0 < δ) :
    (1 - ε) * lam - (1 - δ₀) * ((1 - δ₀) * ((1 - ε) * lam * s)) ≤
        (lam - (1 + δ₀) * (lam * s)) - κ0 * lam / 2 ∧
      lam * (1 - s - δ) ≤ (lam - (1 + δ₀) * (lam * s)) - δ * lam / 2 := by
  have hb0 : 0 < b₁ := by linarith
  have hsb1 : s < 1 := by
    have : 1 / b₁ < 1 := (div_lt_one hb0).2 hb₁
    linarith
  constructor
  · have hX : (1 - ε) * (1 - δ₀) ^ 2 ≥ 1 - ε - 2 * δ₀ := by
      nlinarith [mul_pos hε₀ hδ₀, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ε) (sq_nonneg δ₀)]
    have h1 : (1 - ε) * lam - (1 - δ₀) * ((1 - δ₀) * ((1 - ε) * lam * s)) =
        lam * (1 - ε - s * ((1 - ε) * (1 - δ₀) ^ 2)) := by ring
    have h2 : (lam - (1 + δ₀) * (lam * s)) - κ0 * lam / 2 =
        lam * (1 - (1 + δ₀) * s - κ0 / 2) := by ring
    rw [h1, h2]
    apply mul_le_mul_of_nonneg_left _ hlam.le
    have h3 : s * ((1 - ε) * (1 - δ₀) ^ 2) ≥ s * (1 - ε - 2 * δ₀) :=
      mul_le_mul_of_nonneg_left hX hs.le
    have h4 : κ0 ≤ ε * (1 - s) := by
      rw [hκ0]; apply mul_le_mul_of_nonneg_left _ hε₀.le; linarith
    have h5 : δ₀ * s ≤ δ₀ := by nlinarith
    nlinarith
  · have h1 : (lam - (1 + δ₀) * (lam * s)) - δ * lam / 2 - lam * (1 - s - δ) =
        lam * (δ / 2 - δ₀ * s) := by ring
    have h2 : δ₀ * s ≤ δ / 2 := by nlinarith
    have : 0 ≤ lam * (δ / 2 - δ₀ * s) := mul_nonneg hlam.le (by linarith)
    linarith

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

private theorem p244e_dv_P1 (lam b s δ₀ T P1 : ℝ) (hlam3 : 3 ≤ lam) (hb1 : 1 < b) (hs : s = 1 / b)
    (hδ₀ : 0 < δ₀) (hT : T = Real.exp lam)
    (hres : T * Real.exp (-((1 + δ₀) * (lam / (b * Real.log lam)) *
      Real.log (lam / (b * Real.log lam)))) ≤ P1) :
    Real.exp (lam - (1 + δ₀) * (lam * s)) ≤ P1 := by
  have hlam0 : 0 < lam := by linarith
  have hloglam : 1 ≤ Real.log lam := by
    rw [Real.le_log_iff_exp_le hlam0]; linarith [Real.exp_one_lt_d9]
  have hb0 : 0 < b := by linarith
  have hbl : 1 ≤ b * Real.log lam := by nlinarith only [hb1, hloglam]
  have hblpos : 0 < b * Real.log lam := by linarith only [hbl]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = lam / (b * Real.log lam) := ⟨_, rfl⟩
  rw [← hu] at hres
  have hu0 : 0 < u := by rw [hu]; positivity
  have hule : u ≤ lam := by rw [hu]; exact div_le_self hlam0.le hbl
  have h1 : u * Real.log u ≤ u * Real.log lam :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hu0 hule) hu0.le
  have h2 : u * Real.log lam = lam * s := by
    rw [hu, hs]; field_simp
  refine le_trans ?_ hres
  rw [hT, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h3 : (1 + δ₀) * (u * Real.log u) ≤ (1 + δ₀) * (lam * s) :=
    mul_le_mul_of_nonneg_left (h1.trans h2.le) (by linarith)
  have e : (1 + δ₀) * u * Real.log u = (1 + δ₀) * (u * Real.log u) := by ring
  rw [e]; linarith

private theorem p244e_dv_P2 (lam b s ε δ₀ x' P2 : ℝ) (hb0 : 0 < b) (hs : s = 1 / b)
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2) (hx' : x' = Real.exp ((1 - ε) * lam))
    (hΛ : (1 - δ₀) * ((1 - ε) * lam / b) ≤ ((1 - ε) * lam / (b * Real.log lam)) *
      Real.log ((1 - ε) * lam / (b * Real.log lam)))
    (hres : P2 ≤ x' * Real.exp (-((1 - δ₀) * ((1 - ε) * lam / (b * Real.log lam)) *
      Real.log ((1 - ε) * lam / (b * Real.log lam))))) :
    P2 ≤ Real.exp ((1 - ε) * lam - (1 - δ₀) * ((1 - δ₀) * ((1 - ε) * lam * s))) := by
  refine hres.trans ?_
  rw [hx', ← Real.exp_add]
  apply Real.exp_le_exp.2
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = ((1 - ε) * lam / (b * Real.log lam)) *
      Real.log ((1 - ε) * lam / (b * Real.log lam)) := ⟨_, rfl⟩
  rw [← hU] at hΛ
  have e0 : (1 - ε) * lam / b = (1 - ε) * lam * s := by rw [hs]; ring
  rw [e0] at hΛ
  have h1 : (1 - δ₀) * ((1 - δ₀) * ((1 - ε) * lam * s)) ≤ (1 - δ₀) * U :=
    mul_le_mul_of_nonneg_left hΛ (by linarith)
  have e : (1 - δ₀) * ((1 - ε) * lam / (b * Real.log lam)) * Real.log ((1 - ε) * lam / (b * Real.log lam)) =
      (1 - δ₀) * U := by rw [hU]; ring
  rw [e]; linarith

private theorem p244e_dv_A (lam s ε δ δ₀ κ0 b₁ P1 P2 : ℝ) (hlam : 0 < lam) (hs : 0 < s) (hb₁ : 1 < b₁)
    (hsb : s ≤ 1 / b₁) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ δ / 2)
    (hδ₀2 : δ₀ ≤ κ0 / 6) (hδ₀3 : δ₀ ≤ 1 / 2) (hκ0def : κ0 = ε * (1 - 1 / b₁)) (hκ0 : 0 < κ0)
    (hδ : 0 < δ) (hlκ : 2 * Real.log 2 / κ0 ≤ lam) (hlδ : 2 * Real.log 2 / δ ≤ lam)
    (hP1 : Real.exp (lam - (1 + δ₀) * (lam * s)) ≤ P1)
    (hP2 : P2 ≤ Real.exp ((1 - ε) * lam - (1 - δ₀) * ((1 - δ₀) * ((1 - ε) * lam * s)))) :
    Real.exp (lam * (1 - s - δ)) ≤ P1 - P2 := by
  obtain ⟨hA, hB⟩ := p244e_expo lam s ε δ δ₀ κ0 b₁ hlam hs hb₁ hsb hε₀ hε₁ hδ₀ hδ₀1 hδ₀2 hδ₀3
    hκ0def hδ
  have hexp1 : (2 : ℝ) ≤ Real.exp (κ0 * lam / 2) := by
    have : Real.log 2 ≤ κ0 * lam / 2 := by
      have := (div_le_iff₀ hκ0).1 hlκ
      linarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 this
  have hexp2 : (2 : ℝ) ≤ Real.exp (δ * lam / 2) := by
    have : Real.log 2 ≤ δ * lam / 2 := by
      have := (div_le_iff₀ hδ).1 hlδ
      linarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 this
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ, E1 = lam - (1 + δ₀) * (lam * s) := ⟨_, rfl⟩
  rw [← hE1] at hA hB hP1
  have hE1pos : 0 < Real.exp E1 := Real.exp_pos _
  have hq2 : Real.exp ((1 - ε) * lam - (1 - δ₀) * ((1 - δ₀) * ((1 - ε) * lam * s))) ≤
      Real.exp E1 / 2 := by
    refine (Real.exp_le_exp.2 hA).trans ?_
    rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    nlinarith
  have hq1 : Real.exp (lam * (1 - s - δ)) ≤ Real.exp E1 / 2 := by
    refine (Real.exp_le_exp.2 hB).trans ?_
    rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    nlinarith
  linarith

private theorem p244e_range_lemma (lam b b₁ b₂ ε y : ℝ) (hlam0 : 0 < lam) (hlam1 : 1 ≤ lam) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hb₁ : 0 < b₁) (hy : y = lam ^ b) (h1 : b₁ ≤ b) (h2 : b ≤ b₂)
    (hlq : 1 / (1 - ε) ^ (b₂ + 1) ≤ lam) :
    lam ^ b₁ ≤ y ∧ y ≤ lam ^ b₂ ∧ ((1 - ε) * lam) ^ b₁ ≤ y ∧ y ≤ ((1 - ε) * lam) ^ (b₂ + 1) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hlam1' : (1 - ε) * lam ≤ lam := by nlinarith
  have hA : lam ^ b₁ ≤ y := by rw [hy]; exact Real.rpow_le_rpow_of_exponent_le hlam1 h1
  have hB : y ≤ lam ^ b₂ := by rw [hy]; exact Real.rpow_le_rpow_of_exponent_le hlam1 h2
  refine ⟨hA, hB, ?_, ?_⟩
  · refine le_trans ?_ hA
    exact Real.rpow_le_rpow (by positivity) hlam1' hb₁.le
  · have h2' : ((1 - ε) * lam) ^ (b₂ + 1) = (1 - ε) ^ (b₂ + 1) * (lam ^ b₂ * lam) := by
      rw [Real.mul_rpow h1ε.le hlam0.le, Real.rpow_add hlam0, Real.rpow_one]
    have h3 : 1 ≤ (1 - ε) ^ (b₂ + 1) * lam := by
      have := (div_le_iff₀ (Real.rpow_pos_of_pos h1ε _)).1 hlq
      linarith
    have h4 : 0 ≤ lam ^ b₂ := Real.rpow_nonneg hlam0.le _
    rw [h2']
    calc y ≤ lam ^ b₂ := hB
      _ = lam ^ b₂ * 1 := (mul_one _).symm
      _ ≤ lam ^ b₂ * ((1 - ε) ^ (b₂ + 1) * lam) := mul_le_mul_of_nonneg_left h3 h4
      _ = (1 - ε) ^ (b₂ + 1) * (lam ^ b₂ * lam) := by ring

private theorem p244e_divint_main (b₁ b₂ ε : ℝ) (hb : 1 < b₁) (hbb : b₁ ≤ b₂) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ y : ℝ, 1 ≤ y →
      b₁ ≤ Real.log y / Real.log (Real.log T) → Real.log y / Real.log (Real.log T) ≤ b₂ →
        T ^ (1 - 1 / (Real.log y / Real.log (Real.log T)) - δ) ≤
          ((divisorsIn (lcmUpTo y) T ε).card : ℝ) := by
  have hb1 : 0 < b₁ := by linarith
  have hb2 : 0 < b₂ := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨κ0, hκ0def⟩ : ∃ κ0 : ℝ, κ0 = ε * (1 - 1 / b₁) := ⟨_, rfl⟩
  have hκ0 : 0 < κ0 := by
    rw [hκ0def]
    have : 1 / b₁ < 1 := (div_lt_one hb1).2 hb
    exact mul_pos hε₀ (by linarith)
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ₀ : ℝ, δ₀ = min (min (δ / 2) (κ0 / 6)) (1 / 2) := ⟨_, rfl⟩
  have hδ₀pos : 0 < δ₀ := by
    rw [hδ₀def]; exact lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hδ₀1 : δ₀ ≤ δ / 2 := by rw [hδ₀def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀2 : δ₀ ≤ κ0 / 6 := by rw [hδ₀def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀3 : δ₀ ≤ 1 / 2 := by rw [hδ₀def]; exact min_le_right _ _
  obtain ⟨M₁, hM₁⟩ := p244e_psmooth_lower b₁ b₂ δ₀ hb hbb hδ₀pos
  obtain ⟨M₂, hM₂⟩ := p244e_psmooth_upper b₁ (b₂ + 1) δ₀ hb (by linarith) hδ₀pos
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max M₁ M₂ := ⟨_, rfl⟩
  have hM₁M : M₁ ≤ M := by rw [hMdef]; exact le_max_left _ _
  have hM₂M : M₂ ≤ M := by rw [hMdef]; exact le_max_right _ _
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = max M 1 := ⟨_, rfl⟩
  have hM'1 : 1 ≤ M' := by rw [hM']; exact le_max_right _ _
  have hMM' : M ≤ M' := by rw [hM']; exact le_max_left _ _
  obtain ⟨Λ2, hΛ2, hΛ2'⟩ := p244e_ulogu (1 - ε) b₂ δ₀ h1ε hb2 hδ₀pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTT : 0 ≤ (2 * b₂ * M' / (1 - ε)) ^ 2 := sq_nonneg _
  have hT2 : 0 ≤ (M' + 1) / (1 - ε) := by positivity
  have hT3 : 0 ≤ 2 * Real.log 2 / κ0 := by positivity
  have hT4 : 0 ≤ 2 * Real.log 2 / δ := by positivity
  have hT5 : 0 ≤ 1 / (1 - ε) ^ (b₂ + 1) := by positivity
  refine ⟨Real.exp (Λ2 + (2 * b₂ * M' / (1 - ε)) ^ 2 + (M' + 1) / (1 - ε) +
    2 * Real.log 2 / κ0 + 2 * Real.log 2 / δ + 1 / (1 - ε) ^ (b₂ + 1)), ?_⟩
  intro T hT y hy hby1 hby2
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, Real.log T = lam := ⟨_, rfl⟩
  have hlamΛ : Λ2 + (2 * b₂ * M' / (1 - ε)) ^ 2 + (M' + 1) / (1 - ε) +
      2 * Real.log 2 / κ0 + 2 * Real.log 2 / δ + 1 / (1 - ε) ^ (b₂ + 1) ≤ lam := by
    rw [← hlamdef]; exact (Real.le_log_iff_exp_le hT0).2 hT
  have hlΛ2 : Λ2 ≤ lam := by linarith
  have hlsq : (2 * b₂ * M' / (1 - ε)) ^ 2 ≤ lam := by linarith
  have hlM : (M' + 1) / (1 - ε) ≤ lam := by linarith
  have hlκ : 2 * Real.log 2 / κ0 ≤ lam := by linarith
  have hlδ : 2 * Real.log 2 / δ ≤ lam := by linarith
  have hlq : 1 / (1 - ε) ^ (b₂ + 1) ≤ lam := by linarith
  have hlam0 : 0 < lam := by linarith
  have hlam3 : 3 ≤ lam := by linarith
  have hTexp : T = Real.exp lam := by rw [← hlamdef, Real.exp_log hT0]
  have hloglam : 1 ≤ Real.log lam := by
    rw [Real.le_log_iff_exp_le hlam0]; linarith [Real.exp_one_lt_d9]
  have hlogpos : 0 < Real.log lam := by linarith
  have hy0 : 0 < y := by linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = Real.log y / Real.log lam := ⟨_, rfl⟩
  rw [hlamdef] at hby1 hby2 ⊢
  rw [← hbdef] at hby1 hby2 ⊢
  have hb₁b : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hlogy : Real.log y = b * Real.log lam := by rw [hbdef]; field_simp
  have hyb : y = lam ^ b := by
    rw [Real.rpow_def_of_pos hlam0, mul_comm, ← hlogy, Real.exp_log hy0]
  have hlamb : lam ≤ y := by
    rw [hyb]
    calc lam = lam ^ (1 : ℝ) := (Real.rpow_one lam).symm
      _ ≤ lam ^ b := Real.rpow_le_rpow_of_exponent_le (by linarith) hb₁b.le
  obtain ⟨hlb1, hyu0, hεy0, hyu'0⟩ := p244e_range_lemma lam b b₁ b₂ ε y hlam0 (by linarith only [hlam3])
    hε₀ hε₁ hb1 hyb hby1 hby2 hlq
  have hbl : 1 ≤ b * Real.log lam := by nlinarith only [hb₁b, hloglam]
  have hblpos : 0 < b * Real.log lam := by linarith only [hbl]
  have hTlam : lam + 1 ≤ T := by rw [hTexp]; exact Real.add_one_le_exp lam
  have hlogT : Real.log T = lam := hlamdef
  have hlam1 : (1 - ε) * lam ≤ lam := by linarith only [mul_pos hε₀ hlam0]
  have hM'lam : M' + 1 ≤ (1 - ε) * lam := by
    have := (div_le_iff₀ h1ε).1 hlM
    linarith only [this]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = lam / (b * Real.log lam) := ⟨_, rfl⟩
  -- apply the lower bound at x = T
  have hMT : M₁ ≤ T := by linarith
  have hres1 := hM₁ T y hMT (by rw [hlogT]; exact hlb1) (by rw [hlogT]; exact hyu0)
  rw [hlogT, hlogy, ← hu] at hres1
  -- at x' = T^(1-ε)
  have hlogx' : Real.log (T ^ (1 - ε)) = (1 - ε) * lam := by
    rw [Real.log_rpow hT0, hlogT]
  have hx'exp : T ^ (1 - ε) = Real.exp ((1 - ε) * lam) := by
    rw [Real.rpow_def_of_pos hT0, hlogT]; ring_nf
  have hMx' : M₂ ≤ T ^ (1 - ε) := by
    rw [hx'exp]
    have := Real.add_one_le_exp ((1 - ε) * lam)
    linarith
  have hεy' : Real.log (T ^ (1 - ε)) ^ b₁ ≤ y := by rw [hlogx']; exact hεy0
  have hyu' : y ≤ Real.log (T ^ (1 - ε)) ^ (b₂ + 1) := by rw [hlogx']; exact hyu'0
  have hres2 := hM₂ (T ^ (1 - ε)) y (by linarith) hεy' hyu'
  rw [hlogx', hlogy] at hres2
  have hcard := p244e_card_ge y hy T ε
  have hPs : (PsiStar (T ^ (1 - ε)) y : ℝ) ≤ (PsiSmooth (T ^ (1 - ε)) y : ℝ) := by
    exact_mod_cast p244e_PsiStar_le_PsiSmooth (T ^ (1 - ε)) y
  have hΛ := hΛ2' lam hlΛ2 b hb0 (by linarith)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 1 / b := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef]; positivity
  have hsb : s ≤ 1 / b₁ := by rw [hsdef]; exact one_div_le_one_div_of_le hb1 hby1
  have hres1' : T * Real.exp (-((1 + δ₀) * (lam / (b * Real.log lam)) *
      Real.log (lam / (b * Real.log lam)))) ≤ (PsiStar T y : ℝ) := by
    rw [← hu]; exact hres1
  have hP1 := p244e_dv_P1 lam b s δ₀ T _ hlam3 hb₁b hsdef hδ₀pos hTexp hres1'
  have hP2 := p244e_dv_P2 lam b s ε δ₀ (T ^ (1 - ε)) _ hb0 hsdef hδ₀pos hδ₀3 hx'exp hΛ
    (hPs.trans hres2)
  have hA := p244e_dv_A lam s ε δ δ₀ κ0 b₁ _ _ hlam0 hs0 hb hsb hε₀ hε₁ hδ₀pos hδ₀1 hδ₀2 hδ₀3
    hκ0def hκ0 hδ hlκ hlδ hP1 hP2
  have hfin : T ^ (1 - 1 / b - δ) = Real.exp (lam * (1 - s - δ)) := by
    rw [Real.rpow_def_of_pos hT0, hlogT, ← hsdef]
  rw [hfin]
  linarith

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_divisors_in_interval (b₁ b₂ ε : ℝ) (hb : 1 < b₁) (hbb : b₁ ≤ b₂) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ y : ℝ, 1 ≤ y →
      b₁ ≤ Real.log y / Real.log (Real.log T) → Real.log y / Real.log (Real.log T) ≤ b₂ →
        T ^ (1 - 1 / (Real.log y / Real.log (Real.log T)) - δ) ≤ ((divisorsIn (lcmUpTo y) T ε).card : ℝ) :=
  p244e_divint_main b₁ b₂ ε hb hbb hε₀ hε₁ δ hδ
