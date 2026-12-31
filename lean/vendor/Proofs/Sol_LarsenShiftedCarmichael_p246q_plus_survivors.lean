/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246q_plus_survivors`, Prove2Me theorem 57887930-0c18-5587-9127-560b8a646918
  https://prove2.me/theorems/57887930-0c18-5587-9127-560b8a646918
Submission ef49aa74-a811-4185-a259-2ee385101b47 by vincentmele,
  submitted 2026-12-30 22:33 UTC, accepted 2026-12-30 22:36 UTC.
Statement by vincentmele, published 2026-12-30 22:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 22:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246q_plus_survivors`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_bombieri_vinogradov
import Theorems.Thm_MathlibNt_SieveTheory_exists_actual_lowerRosser_jr_powerBudget
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_sieve_lower
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_rosser_cert
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_jr_formula
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_dim_one
import Theorems.Thm_LarsenShiftedCarmichael_p246q_plus_sieve

open LarsenShiftedCarmichael

namespace QVP

open Filter

private lemma one_sub_ge (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) := by nlinarith [Real.exp_pos (2 * x)]
  have h4 : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-(2 * x)) = Real.exp (-(2 * x)) * 1 := by ring
    _ ≤ Real.exp (-(2 * x)) * ((1 - x) * Real.exp (2 * x)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = 1 - x := by rw [mul_left_comm, h4, mul_one]

private lemma V_ge (B : BoundingSieve) (M : ℝ)
    (hnu : ∀ p ∈ B.prodPrimes.primeFactors, 0 ≤ B.nu p ∧ B.nu p ≤ 1 / 2)
    (hsum : ∑ p ∈ B.prodPrimes.primeFactors, B.nu p ≤ M) :
    Real.exp (-(2 * M)) ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors B := by
  unfold AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
  calc Real.exp (-(2 * M)) ≤ Real.exp (-(2 * ∑ p ∈ B.prodPrimes.primeFactors, B.nu p)) := by
        apply Real.exp_le_exp.mpr; linarith
    _ = ∏ p ∈ B.prodPrimes.primeFactors, Real.exp (-(2 * B.nu p)) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    _ ≤ _ := Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le)
        (fun p hp => one_sub_ge _ (hnu p hp).1 (hnu p hp).2)

/-- the sifting level `z` and the sieve level `D`. -/
private lemma choose_zD (w Λ : ℝ) (hΛ : 2 ^ 18 ≤ Λ) : ∃ z : ℝ, ∃ D : ℕ, w + 1 ≤ z ∧ z < D ∧ 2 ≤ D ∧ 1 < z ∧
    12 / 5 ≤ Real.log D / Real.log z ∧ Real.log D / Real.log z ≤ 5 / 2 ∧ Λ ≤ Real.log D := by
  set z : ℝ := max (w + 1) (Real.exp Λ) with hz
  have hΛ0 : (2 : ℝ) ^ 18 ≤ Λ := hΛ
  have hzexp : Real.exp Λ ≤ z := le_max_right _ _
  have hlogz : Λ ≤ Real.log z := by
    have := Real.log_le_log (Real.exp_pos _) hzexp
    rwa [Real.log_exp] at this
  have hlogz18 : (2 : ℝ) ^ 18 ≤ Real.log z := hΛ0.trans hlogz
  have hlogzpos : 0 < Real.log z := by
    have : (0 : ℝ) < 2 ^ 18 := by positivity
    linarith
  have hz1 : 1 < z := by
    by_contra h
    push_neg at h
    have := Real.log_nonpos (by linarith [Real.exp_pos Λ]) h
    linarith
  have hzpos : 0 < z := by linarith
  have hz2 : (2 : ℝ) ^ 18 ≤ z := by
    have : (1 : ℝ) + Λ ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
    linarith [hzexp, show (0:ℝ) ≤ Λ by linarith]
  set y : ℝ := z ^ (5 / 2 : ℝ) with hy
  have hypos : 0 < y := by positivity
  have hylog : Real.log y = (5 / 2) * Real.log z := Real.log_rpow hzpos _
  have hy_ge : 3 * z ≤ y := by
    have h1 : z ^ (5 / 2 : ℝ) = z * z ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hzpos.le (by norm_num)]; norm_num
    have h2 : (3 : ℝ) ≤ z ^ (3 / 2 : ℝ) := by
      have : (1 : ℝ) ≤ z ^ (1 / 2 : ℝ) := Real.one_le_rpow hz1.le (by norm_num)
      have h3 : z ^ (3 / 2 : ℝ) = z * z ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' hzpos.le (by norm_num)]; norm_num
      rw [h3]; nlinarith [show (3 : ℝ) ≤ 2 ^ 18 by norm_num]
    rw [hy, h1]; nlinarith
  set D : ℕ := ⌊y⌋₊ with hD
  have hDle : (D : ℝ) ≤ y := Nat.floor_le hypos.le
  have hDgt : y < D + 1 := Nat.lt_floor_add_one _
  have hDhalf : y / 2 < D := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hlogD_hi : Real.log D ≤ (5 / 2) * Real.log z := by
    rw [← hylog]; exact Real.log_le_log hDpos hDle
  have hlogD_lo : (5 / 2) * Real.log z - Real.log 2 ≤ Real.log D := by
    have : Real.log (y / 2) ≤ Real.log D := Real.log_le_log (by positivity) hDhalf.le
    rw [Real.log_div hypos.ne' (by norm_num), hylog] at this
    linarith
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog_lo' : (12 / 5) * Real.log z ≤ Real.log D := by nlinarith
  refine ⟨z, D, le_max_left _ _, ?_, ?_, hz1, ?_, ?_, ?_⟩
  · have : z < y / 2 := by linarith
    linarith
  · have : (2 : ℝ) ≤ D := by linarith
    exact_mod_cast this
  · rw [le_div_iff₀ hlogzpos]; exact hlog_lo'
  · rw [div_le_iff₀ hlogzpos]; exact hlogD_hi
  · linarith


private lemma integral_lower (Z : ℕ) (hZ : 2 ≤ Z) :
    (Z : ℝ) / Real.log (2 * Z) ≤ (∫ t in (2 : ℝ)..((2 * Z : ℕ) : ℝ), 1 / Real.log t) -
      (∫ t in (2 : ℝ)..(Z : ℝ), 1 / Real.log t) := by
  have hZR : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hcont : ∀ a b : ℝ, 2 ≤ a → 2 ≤ b → ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc a b) := by
    intro a b ha hb
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        have : 2 ≤ t := by
          rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1]
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith)
    · intro t ht
      have : 2 ≤ t := by
        rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1]
      exact (Real.log_pos (by linarith)).ne'
  have h2Z : (2 : ℝ) ≤ ((2 * Z : ℕ) : ℝ) := by push_cast; linarith
  have hi1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 ((2 * Z : ℕ) : ℝ) :=
    (hcont _ _ le_rfl h2Z).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 (Z : ℝ) :=
    (hcont _ _ le_rfl hZR).intervalIntegrable
  have hi3 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume (Z : ℝ) ((2 * Z : ℕ) : ℝ) :=
    (hcont _ _ hZR h2Z).intervalIntegrable
  rw [intervalIntegral.integral_interval_sub_left hi1 hi2]
  have hle : (Z : ℝ) ≤ ((2 * Z : ℕ) : ℝ) := by push_cast; linarith
  have hmono : ∫ t in (Z : ℝ)..((2 * Z : ℕ) : ℝ), 1 / Real.log ((2 * Z : ℕ) : ℝ) ≤
      ∫ t in (Z : ℝ)..((2 * Z : ℕ) : ℝ), 1 / Real.log t := by
    apply intervalIntegral.integral_mono_on hle intervalIntegrable_const hi3
    intro t ht
    have : 2 ≤ t := by linarith [ht.1]
    apply one_div_le_one_div_of_le (Real.log_pos (by linarith))
    exact Real.log_le_log (by linarith) ht.2
  rw [intervalIntegral.integral_const] at hmono
  have : (((2 * Z : ℕ) : ℝ) - Z) • (1 / Real.log ((2 * Z : ℕ) : ℝ)) = (Z : ℝ) / Real.log (2 * Z) := by
    simp only [smul_eq_mul]; push_cast; ring
  rw [this] at hmono
  exact hmono

private lemma err_le (B : BoundingSieve) (D N : ℕ) (T : ℕ → ℝ) (hT0 : ∀ e, 0 ≤ T e) (hDN : D ≤ N + 1)
    (hrem : ∀ e ∈ B.prodPrimes.divisors, |B.rem e| ≤ T e) :
    B.errSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight B.prodPrimes D) ≤
      ∑ e ∈ Finset.Icc 1 N, T e := by
  classical
  unfold BoundingSieve.errSum
  calc ∑ e ∈ Nat.divisors B.prodPrimes,
        |MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight B.prodPrimes D e| * |B.rem e|
      ≤ ∑ e ∈ (Nat.divisors B.prodPrimes).filter (fun e => e < D), T e := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro e he
        by_cases hlt : e < D
        · rw [if_pos hlt]
          have h1 : |MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight B.prodPrimes D e| ≤ 1 := by
            unfold MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight
            split_ifs <;> norm_num
          calc _ ≤ 1 * |B.rem e| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact hrem e he
        · rw [if_neg hlt]
          have : MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight B.prodPrimes D e = 0 := by
            unfold MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight
            rw [if_neg]
            rintro ⟨_, h, _⟩
            exact hlt h
          rw [this]; simp
    _ ≤ ∑ e ∈ Finset.Icc 1 N, T e := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          simp only [Finset.mem_filter, Nat.mem_divisors] at he
          obtain ⟨⟨heP, hP0⟩, heD⟩ := he
          have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hP0 (zero_dvd_iff.mp heP))
          exact Finset.mem_Icc.mpr ⟨he0, by omega⟩
        · intro e _ _; exact hT0 e


/-- The two Bombieri--Vinogradov sums at `y = 2Z` and `y = Z`, with `x = 2Z`. -/
private lemma bv_two : ∃ B C : ℝ, 0 < B ∧ ∀ Z : ℕ, 2 ≤ Z →
    ∑ e ∈ Finset.Icc 1 ⌊((2 * Z : ℕ) : ℝ) ^ (1 / 2 : ℝ) * Real.log ((2 * Z : ℕ) : ℝ) ^ (-B)⌋₊,
      (|((((Finset.range (2 * Z + 1)).filter
            (fun p : ℕ => p.Prime ∧ p ≡ (if e = 0 then 1 else e - 1) [MOD e])).card : ℕ) : ℝ) -
          (∫ t in (2 : ℝ)..((2 * Z : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient e : ℝ)| +
        |((((Finset.range (Z + 1)).filter
            (fun p : ℕ => p.Prime ∧ p ≡ (if e = 0 then 1 else e - 1) [MOD e])).card : ℕ) : ℝ) -
          (∫ t in (2 : ℝ)..(Z : ℝ), 1 / Real.log t) / (Nat.totient e : ℝ)|) ≤
      2 * C * ((2 * Z : ℕ) : ℝ) / Real.log ((2 * Z : ℕ) : ℝ) ^ 2 := by
  obtain ⟨B, C, hB, h⟩ := ABCarmichael.bombieri_vinogradov 2 (by norm_num)
  refine ⟨B, C, hB, fun Z hZ => ?_⟩
  have hZR : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hx : (2 : ℝ) ≤ ((2 * Z : ℕ) : ℝ) := by push_cast; linarith
  -- the class `-1 mod q`, as a residue function coprime to every `q` (also `q = 0`)
  have hjc : ∀ q : ℕ, Nat.Coprime (if q = 0 then 1 else q - 1) q := by
    intro q
    rcases Nat.eq_zero_or_pos q with h0 | hq
    · subst h0; simp
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      have hk : (if k + 1 = 0 then 1 else k + 1 - 1) = k := by simp
      rw [hk]
      have h1 : Nat.gcd k (k + 1) ∣ 1 := by
        have := Nat.dvd_sub (Nat.gcd_dvd_right k (k + 1)) (Nat.gcd_dvd_left k (k + 1))
        simpa using this
      exact Nat.dvd_one.mp h1
  have h1 := h ((2 * Z : ℕ) : ℝ) hx (fun _ => ((2 * Z : ℕ) : ℝ)) (fun q => if q = 0 then 1 else q - 1)
    (fun q => ⟨hx, le_rfl⟩) hjc
  have h2 := h ((2 * Z : ℕ) : ℝ) hx (fun _ => (Z : ℝ)) (fun q => if q = 0 then 1 else q - 1)
    (fun q => ⟨hZR, by push_cast; linarith⟩) hjc
  simp only [Nat.floor_natCast, Real.rpow_two] at h1 h2
  rw [Finset.sum_add_distrib]
  have : 2 * C * ((2 * Z : ℕ) : ℝ) / Real.log ((2 * Z : ℕ) : ℝ) ^ 2 =
      C * ((2 * Z : ℕ) : ℝ) / Real.log ((2 * Z : ℕ) : ℝ) ^ 2 +
      C * ((2 * Z : ℕ) : ℝ) / Real.log ((2 * Z : ℕ) : ℝ) ^ 2 := by ring
  rw [this]
  exact add_le_add h1 h2

private lemma eventual (D : ℕ) (B R : ℝ) : ∃ Z₁ : ℕ, ∀ Z : ℕ, Z₁ ≤ Z → 2 ≤ Z ∧
    D ≤ ⌊((2 * Z : ℕ) : ℝ) ^ (1 / 2 : ℝ) * Real.log ((2 * Z : ℕ) : ℝ) ^ (-B)⌋₊ ∧
    R ≤ Real.log ((2 * Z : ℕ) : ℝ) := by
  have h1 : ∀ᶠ x : ℝ in atTop, R ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop R
  have h2 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h3 : ∀ᶠ x : ℝ in atTop, Real.log x ^ B ≤ x ^ (1 / 4 : ℝ) := by
    have := (isLittleO_log_rpow_rpow_atTop B (show (0 : ℝ) < 1 / 4 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [this, eventually_gt_atTop 1] with x hx hx1
    have hxpos : 0 < x := by linarith
    have hl : 0 < Real.log x := Real.log_pos hx1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
    linarith
  have h4 : ∀ᶠ x : ℝ in atTop, (D : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop (D : ℝ)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and (h4.and (eventually_gt_atTop 1)))))
  refine ⟨max 2 ⌈X0⌉₊, fun Z hZ => ?_⟩
  have hZ2 : 2 ≤ Z := (le_max_left _ _).trans hZ
  have hZX : X0 ≤ ((2 * Z : ℕ) : ℝ) := by
    have : X0 ≤ (⌈X0⌉₊ : ℝ) := Nat.le_ceil _
    have h5 : ⌈X0⌉₊ ≤ Z := (le_max_right _ _).trans hZ
    have h6 : (⌈X0⌉₊ : ℝ) ≤ Z := by exact_mod_cast h5
    push_cast; linarith [(by exact_mod_cast hZ2 : (2 : ℝ) ≤ Z)]
  obtain ⟨hR, hl1, hlB, hD, hx1⟩ := hX0 _ hZX
  refine ⟨hZ2, ?_, hR⟩
  set x : ℝ := ((2 * Z : ℕ) : ℝ) with hx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := by linarith
  apply Nat.le_floor
  rw [Real.rpow_neg hlogpos.le]
  have hlB' : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hlogpos _
  rw [← div_eq_mul_inv, le_div_iff₀ hlB']
  have : x ^ (1 / 2 : ℝ) = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hxpos]; norm_num
  rw [this]
  have hD0 : (0 : ℝ) ≤ D := by positivity
  calc (D : ℝ) * Real.log x ^ B ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
        mul_le_mul hD hlB hlB'.le (by positivity)


private lemma jr_part (K : ℝ) (hK2 : 2 ≤ K) (f0 : ℝ) (hf0 : 0 < f0)
    (hf0le : ∀ t : ℝ, 12 / 5 ≤ t → t ≤ 3 →
      f0 ≤ MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f t) :
    ∃ Λ : ℝ, 2 ^ 18 ≤ Λ ∧ ∀ (B : BoundingSieve) (z : ℝ) (D : ℕ), 1 < z → z < D → 2 ≤ D →
      (∀ p ∈ B.prodPrimes.primeFactors, (p : ℝ) < z) →
      MathlibNt.SieveTheory.SwitchingPrinciple.HasDimensionOneLocalProductBound B K →
      12 / 5 ≤ Real.log D / Real.log z → Real.log D / Real.log z ≤ 5 / 2 → Λ ≤ Real.log D →
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors B * (f0 / 2) ≤
        B.mainSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight B.prodPrimes D) := by
  obtain ⟨A, hA, hJR⟩ := MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget
  set Qq : ℝ := 2 * A * Real.exp (Real.sqrt K) / f0 with hQq
  have hQq0 : 0 < Qq := by positivity
  refine ⟨max (2 ^ 18) (Qq ^ 3), le_max_left _ _, fun B z D hz1 hzD hD2 hS1 hdim ht_lo ht_hi hΛD => ?_⟩
  have hΛ18 : (2 : ℝ) ^ 18 ≤ max (2 ^ 18) (Qq ^ 3) := le_max_left _ _
  have hΛQ : Qq ^ 3 ≤ max (2 ^ 18) (Qq ^ 3) := le_max_right _ _
  have hlogzpos : 0 < Real.log z := Real.log_pos hz1
  set t : ℝ := Real.log D / Real.log z with ht
  have ht2 : 2 ≤ t := by linarith
  have ht3 : t ≤ 3 := by linarith
  have ht13 : t ^ 13 ≤ Real.log D := by
    have h1 : t ^ 13 ≤ (5 / 2 : ℝ) ^ 13 := pow_le_pow_left₀ (by linarith) ht_hi 13
    have h2 : (5 / 2 : ℝ) ^ 13 ≤ 2 ^ 18 := by norm_num
    linarith
  have hexp1 : Real.exp 1 ≤ Real.log D := by
    have : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
    have h18 : (3 : ℝ) ≤ 2 ^ 18 := by norm_num
    linarith
  have hJ := hJR B K hK2 hdim D z hD2 hz1 hS1 ht2 ht13 hexp1
  have hft := hf0le t ht_lo ht3
  have herr_small : A * Real.exp (Real.sqrt K) * (Real.log (D : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ f0 / 2 := by
    set u : ℝ := Real.log D with hu
    have hu1 : Qq ^ 3 ≤ u := hΛQ.trans hΛD
    have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
    have h13 : Qq ≤ u ^ (1 / 3 : ℝ) := by
      have : (Qq ^ 3) ^ (1 / 3 : ℝ) = Qq := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQq0.le]; norm_num
      calc Qq = (Qq ^ 3) ^ (1 / 3 : ℝ) := this.symm
        _ ≤ u ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hu1 (by norm_num)
    rw [Real.rpow_neg hu0.le]
    have hAe : 0 < A * Real.exp (Real.sqrt K) := by positivity
    calc A * Real.exp (Real.sqrt K) * (u ^ (1 / 3 : ℝ))⁻¹
        ≤ A * Real.exp (Real.sqrt K) * Qq⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hAe.le
          exact inv_anti₀ hQq0 h13
      _ = f0 / 2 := by rw [hQq]; field_simp
  have h1 : f0 / 2 ≤ MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f t -
      A * Real.exp (Real.sqrt K) * (Real.log (D : ℝ)) ^ (-(1 / 3 : ℝ)) := by linarith
  have hVnn : 0 ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors B := by
    have hpos : ∀ p ∈ B.prodPrimes.primeFactors, 0 ≤ 1 - B.nu p := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have := B.nu_lt_one_of_prime p hpp (Nat.dvd_of_mem_primeFactors hp)
      linarith
    exact Finset.prod_nonneg hpos
  calc AnalyticNumberTheory.Sieve.sieveProductPrimeFactors B * (f0 / 2)
      ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors B *
        (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f t -
          A * Real.exp (Real.sqrt K) * (Real.log (D : ℝ)) ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hVnn
    _ ≤ _ := hJ

private lemma f0_le (f0 : ℝ) (hf0 : f0 = 2 * Real.exp Real.eulerMascheroniConstant * Real.log (7 / 5) / 3) :
    ∀ t : ℝ, 12 / 5 ≤ t → t ≤ 3 →
      f0 ≤ MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f t := by
  intro t ht2 ht3
  rw [p246g_l2_jr_formula t (by linarith) ht3, hf0]
  have hlog75 : 0 < Real.log (7 / 5) := Real.log_pos (by norm_num)
  have h1 : Real.log (7 / 5) ≤ Real.log (t - 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hγc0 : 0 < 2 * Real.exp Real.eulerMascheroniConstant := by positivity
  calc 2 * Real.exp Real.eulerMascheroniConstant * Real.log (7 / 5) / 3
      ≤ 2 * Real.exp Real.eulerMascheroniConstant * Real.log (t - 1) / 3 := by gcongr
    _ ≤ 2 * Real.exp Real.eulerMascheroniConstant * Real.log (t - 1) / t :=
        div_le_div_of_nonneg_left (by have := le_trans hlog75.le h1; positivity) (by linarith) ht3

private lemma sifted_ge (B : BoundingSieve) (D : ℕ)
    (hcert : MathlibNt.SieveTheory.LinearSieve.IsLowerMoebiusOn B.prodPrimes
      (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight B.prodPrimes D))
    (m0 X E : ℝ) (hm0 : 0 < m0) (hX : 0 < X)
    (hmain : m0 ≤ B.mainSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight B.prodPrimes D))
    (hmass : X ≤ B.totalMass)
    (herr : B.errSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight B.prodPrimes D) ≤ E)
    (hE : E ≤ X * m0 / 2) : X * m0 / 2 ≤ B.siftedSum := by
  have hlow := p246g_l2_sieve_lower B (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight B.prodPrimes D) hcert
  have h1 : X * m0 ≤ B.totalMass * B.mainSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight B.prodPrimes D) :=
    mul_le_mul hmass hmain hm0.le (le_trans hX.le hmass)
  linarith

private lemma small_err (Z m0 Cv' L : ℝ) (hL : 0 < L) (hm0 : 0 < m0) (hZ : 0 < Z) (hCv : 0 ≤ Cv')
    (hR : 8 * Cv' / m0 ≤ L) : 4 * Cv' * Z / L ^ 2 ≤ Z / L * m0 / 2 := by
  rw [div_le_iff₀ hm0] at hR
  have e1 : 4 * Cv' * Z / L ^ 2 = (Z / L) * (4 * Cv' / L) := by field_simp
  rw [e1]
  have h2 : 4 * Cv' / L ≤ m0 / 2 := by
    rw [div_le_iff₀ hL]; nlinarith
  calc (Z / L) * (4 * Cv' / L) ≤ (Z / L) * (m0 / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

private lemma log_two_mul_le (Z : ℝ) (hZ : 2 ≤ Z) : Real.log (2 * Z) ≤ 2 * Real.log Z := by
  rw [Real.log_mul (by norm_num) (by linarith)]
  have : Real.log 2 ≤ Real.log Z := Real.log_le_log (by norm_num) hZ
  linarith

end QVP

open QVP in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246q_plus_survivors (M : ℝ) (hM : 0 < M) : ∃ c : ℝ, 0 < c ∧ ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 ≤ q) →
    ∑ q ∈ S, 1 / ((q : ℝ) - 1) ≤ M → ∃ Z₀ : ℕ, ∀ Z : ℕ, Z₀ ≤ Z →
      c * Z / Real.log Z ≤ ((((Finset.Ioc Z (2 * Z)).filter
        (fun p : ℕ => p.Prime ∧ ∀ q ∈ S, ¬ q ∣ p + 1)).card : ℕ) : ℝ) := by
  classical
  obtain ⟨K, hK2, hdimK⟩ := p246g_l2_dim_one
  obtain ⟨Bv, Cv, hBv, hbv⟩ := bv_two
  set Cv' : ℝ := max Cv 0 with hCv'
  have hCv'0 : 0 ≤ Cv' := le_max_right _ _
  have hCvle : Cv ≤ Cv' := le_max_left _ _
  set f0 : ℝ := 2 * Real.exp Real.eulerMascheroniConstant * Real.log (7 / 5) / 3 with hf0
  have hlog75 : 0 < Real.log (7 / 5) := Real.log_pos (by norm_num)
  have hf0pos : 0 < f0 := by positivity
  obtain ⟨Λ, hΛ18, hjr⟩ := jr_part K hK2 f0 hf0pos (f0_le f0 hf0)
  set c : ℝ := Real.exp (-(2 * M)) * f0 / 8 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨c, hcpos, fun S hS hSM => ?_⟩
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => (hS q hq).1
  set w : ℝ := ((S.sup id : ℕ) : ℝ) with hw
  have hwS : ∀ q ∈ S, (q : ℝ) ≤ w := by
    intro q hq
    have : q ≤ S.sup id := Finset.le_sup (f := id) hq
    show (q : ℝ) ≤ ((S.sup id : ℕ) : ℝ)
    exact_mod_cast this
  obtain ⟨z, D, hwz, hzD, hD2, hz1, ht_lo, ht_hi, hΛD⟩ := choose_zD w Λ hΛ18
  set R : ℝ := 16 * Cv' * Real.exp (2 * M) / f0 with hR
  obtain ⟨Z₁, hZ₁⟩ := eventual D Bv R
  refine ⟨Z₁, fun Z hZ => ?_⟩
  obtain ⟨hZ2, hDN, hRZ⟩ := hZ₁ Z hZ
  have hZR : (2 : ℝ) ≤ Z := by exact_mod_cast hZ2
  have hZpos : (0 : ℝ) < Z := by linarith
  obtain ⟨B, hBP, hBnu, hBmass, hBrem, hBsift⟩ := p246q_plus_sieve S Z hS hZ2
  have hpf : B.prodPrimes.primeFactors = S := by
    rw [hBP]
    exact Nat.primeFactors_prod hSp
  have hmemS : ∀ p : ℕ, p.Prime → p ∣ B.prodPrimes → p ∈ S := by
    intro p hp hpP
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr ⟨hp, hpP, B.prodPrimes_ne_zero⟩
  have hnu3 : ∀ p : ℕ, p.Prime → p ∣ B.prodPrimes →
      B.nu p = 1 / ((p : ℝ) - 1) ∧ (3 : ℝ) ≤ p := fun p hp hpP =>
    ⟨hBnu p hp hpP, by exact_mod_cast (hS p (hmemS p hp hpP)).2⟩
  have hS2 : ∀ p : ℕ, p.Prime → p ∣ B.prodPrimes →
      B.nu p ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ∧ B.nu p ≤ 1 / 2 := by
    intro p hp hpP
    obtain ⟨h1, h3⟩ := hnu3 p hp hpP
    rw [h1]
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    constructor
    · rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
      nlinarith
    · rw [div_le_div_iff₀ hp1 (by norm_num)]; linarith
  have hdim := hdimK B hS2
  have hnuV : ∀ p ∈ B.prodPrimes.primeFactors, 0 ≤ B.nu p ∧ B.nu p ≤ 1 / 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨?_, (hS2 p hpp hpd).2⟩
    rw [(hnu3 p hpp hpd).1]
    have := (hnu3 p hpp hpd).2
    apply div_nonneg (by norm_num); linarith
  have hsumnu : ∑ p ∈ B.prodPrimes.primeFactors, B.nu p ≤ M := by
    rw [hpf]
    refine le_trans (le_of_eq ?_) hSM
    apply Finset.sum_congr rfl
    intro p hp
    exact (hnu3 p (hSp p hp) (by rw [hBP]; exact Finset.dvd_prod_of_mem _ hp)).1
  have hV := V_ge B M hnuV hsumnu
  have hS1 : ∀ p ∈ B.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    rw [hpf] at hp
    linarith [hwS p hp]
  have hmain := hjr B z D hz1 hzD hD2 hS1 hdim ht_lo ht_hi hΛD
  have hm0 : Real.exp (-(2 * M)) * (f0 / 2) ≤
      B.mainSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight B.prodPrimes D) :=
    le_trans (mul_le_mul_of_nonneg_right hV (by positivity)) hmain
  have hcert := p246g_l2_rosser_cert B.prodPrimes D B.prodPrimes_squarefree (fun p hp => by
    have h1 := hS1 p hp
    have h2 : (p : ℝ) < D := by linarith
    exact_mod_cast h2)
  -- the error sum
  set N : ℕ := ⌊((2 * Z : ℕ) : ℝ) ^ (1 / 2 : ℝ) * Real.log ((2 * Z : ℕ) : ℝ) ^ (-Bv)⌋₊ with hN
  have hBrem' : ∀ e ∈ B.prodPrimes.divisors, |B.rem e| ≤
      |((((Finset.range (2 * Z + 1)).filter
            (fun p : ℕ => p.Prime ∧ p ≡ (if e = 0 then 1 else e - 1) [MOD e])).card : ℕ) : ℝ) -
          (∫ t in (2 : ℝ)..((2 * Z : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient e : ℝ)| +
        |((((Finset.range (Z + 1)).filter
            (fun p : ℕ => p.Prime ∧ p ≡ (if e = 0 then 1 else e - 1) [MOD e])).card : ℕ) : ℝ) -
          (∫ t in (2 : ℝ)..(Z : ℝ), 1 / Real.log t) / (Nat.totient e : ℝ)| := by
    intro e he
    have he0 : e ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors he)
    rw [if_neg he0]
    exact hBrem e he
  have herr := err_le B D N (fun e =>
      |((((Finset.range (2 * Z + 1)).filter
            (fun p : ℕ => p.Prime ∧ p ≡ (if e = 0 then 1 else e - 1) [MOD e])).card : ℕ) : ℝ) -
          (∫ t in (2 : ℝ)..((2 * Z : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient e : ℝ)| +
        |((((Finset.range (Z + 1)).filter
            (fun p : ℕ => p.Prime ∧ p ≡ (if e = 0 then 1 else e - 1) [MOD e])).card : ℕ) : ℝ) -
          (∫ t in (2 : ℝ)..(Z : ℝ), 1 / Real.log t) / (Nat.totient e : ℝ)|)
    (fun e => by positivity) (by omega) hBrem'
  have hbvZ := hbv Z hZ2
  have hx2 : ((2 * Z : ℕ) : ℝ) = 2 * Z := by push_cast; ring
  rw [hx2] at hRZ
  have hrhs : 2 * Cv * ((2 * Z : ℕ) : ℝ) / Real.log ((2 * Z : ℕ) : ℝ) ^ 2 =
      2 * Cv * (2 * Z) / Real.log (2 * Z) ^ 2 := by rw [hx2]
  rw [hrhs] at hbvZ
  have hlog2Z : 0 < Real.log (2 * Z) := Real.log_pos (by linarith)
  have hX := integral_lower Z hZ2
  rw [← hBmass] at hX
  have hXpos : 0 < (Z : ℝ) / Real.log (2 * Z) := by positivity
  have hm0pos : 0 < Real.exp (-(2 * M)) * (f0 / 2) := by positivity
  have herr2 : B.errSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight B.prodPrimes D) ≤
      4 * Cv' * Z / Real.log (2 * Z) ^ 2 := by
    refine herr.trans (hbvZ.trans ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hsmall := small_err Z (Real.exp (-(2 * M)) * (f0 / 2)) Cv' (Real.log (2 * Z)) hlog2Z hm0pos hZpos hCv'0
    (by
      have : 8 * Cv' / (Real.exp (-(2 * M)) * (f0 / 2)) = R := by
        rw [hR, Real.exp_neg]
        field_simp
        ring
      rw [this]; exact hRZ)
  have hsift := sifted_ge B D hcert _ _ _ hm0pos hXpos hm0 hX herr2 hsmall
  rw [hBsift] at hsift
  refine le_trans ?_ hsift
  have hlogZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hl2 := log_two_mul_le Z hZR
  have hf : c * Z / Real.log Z = (Real.exp (-(2 * M)) * (f0 / 2)) * Z / (4 * Real.log Z) := by
    rw [hc]; field_simp; ring
  rw [hf]
  have : (Real.exp (-(2 * M)) * (f0 / 2)) * Z / (4 * Real.log Z) ≤
      (Real.exp (-(2 * M)) * (f0 / 2)) * Z / (2 * Real.log (2 * Z)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  refine this.trans (le_of_eq ?_)
  field_simp
