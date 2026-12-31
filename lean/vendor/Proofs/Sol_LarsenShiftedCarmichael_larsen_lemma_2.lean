/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.larsen_lemma_2`, Prove2Me theorem 909267c3-4bb1-5dc7-ba16-22231c318821
  https://prove2.me/theorems/909267c3-4bb1-5dc7-ba16-22231c318821
Submission 65e183a9-e2c2-456a-96e3-511868fb516c by vincentmele,
  submitted 2026-12-29 17:55 UTC, accepted 2026-12-29 17:57 UTC.
Statement by vincentmele, published 2026-12-26 21:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:57 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_2`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_MathlibNt_SieveTheory_exists_actual_lowerRosser_jr_powerBudget
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_sieve_lower
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_rosser_cert
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_jr_formula
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_dim_one
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_phi_facts
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_ap_sieve

open LarsenShiftedCarmichael

namespace L2Aux

open Filter

/-- Chebyshev: `π(X) ≥ c X / log X` for large `X`. -/
private lemma pi_lower : ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    c * X / Real.log X ≤ (Nat.primeCounting ⌊X⌋₊ : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.isLittleO_log_id_atTop.bound (c := Real.log 2 / 8) (by positivity)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp h
  refine ⟨Real.log 2 / 4, by positivity, max X₁ 4, le_max_right _ _, ?_⟩
  intro X hX
  have hX4 : 4 ≤ X := (le_max_right _ _).trans hX
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hb := hX₁ X hX1
  simp only [id, Real.norm_eq_abs, abs_of_pos hXpos, abs_of_pos hlogX] at hb
  have hlog2X : Real.log (X + 2) ≤ Real.log 2 + Real.log X := by
    rw [← Real.log_mul (by norm_num) hXpos.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hπ := Chebyshev.pi_ge' (x := X) (by linarith)
  refine le_trans ?_ hπ
  apply div_le_div_of_nonneg_right _ hlogX.le
  nlinarith

/-- The "x large" facts used in the assembly, all as one eventual statement. -/
private lemma facts (ι ε A K f₀ Cr c₃ C_r X₀ : ℝ) (hι : 0 < ι) (hε : 0 < ε) (hA : 0 < A)
    (hf₀ : 0 < f₀) (hCr : 1 ≤ Cr) (hc₃ : 0 < c₃) :
    ∀ᶠ x : ℝ in atTop,
      1 < x ∧ X₀ ≤ 2 * x ∧ 2 ≤ x ^ ε ∧
      (2 + ι / 2) * Real.log (x ^ ε) ≤ Real.log (⌊x ^ ((2 + ι) * ε)⌋₊ : ℝ) ∧
      x ^ ε < (⌊x ^ ((2 + ι) * ε)⌋₊ : ℝ) ∧
      (3 : ℝ) ^ 13 ≤ Real.log (⌊x ^ ((2 + ι) * ε)⌋₊ : ℝ) ∧
      A * Real.exp (Real.sqrt K) * (Real.log (⌊x ^ ((2 + ι) * ε)⌋₊ : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ f₀ / 2 ∧
      C_r * Real.log x ≤ x ^ (ι * ε) ∧
      Cr * Real.log x ≤ c₃ / 4 * Real.log x ^ 3 ∧
      Cr * Real.log x ^ 3 ≤ c₃ / 4 * x := by
  set a : ℝ := (2 + ι) * ε with ha
  have ha0 : 0 < a := by positivity
  set Qq : ℝ := 2 * A * Real.exp (Real.sqrt K) / f₀ with hQq
  have hQq0 : 0 < Qq := by positivity
  set w : ℝ := ι * ε with hw
  have hw0 : 0 < w := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (X₀ / 2),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 / ε),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log 2 / (ι * ε)),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log 2 / ε),
    Real.tendsto_log_atTop.eventually_ge_atTop ((3 ^ 13 + Real.log 2) / a),
    Real.tendsto_log_atTop.eventually_ge_atTop ((Qq ^ 3 + Real.log 2) / a),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * |C_r| / w ^ 2),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * Cr / c₃),
    Real.tendsto_log_atTop.eventually_ge_atTop (256 * Cr / c₃)]
    with x hx1 hxX hL1 hLε hL3 hL4 hL5 hL6 hL7 hL8 hL9
  have hxpos : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have hrpow : ∀ y : ℝ, x ^ y = Real.exp (L * y) := fun y => Real.rpow_def_of_pos hxpos y
  have hxε : x ^ ε = Real.exp (L * ε) := hrpow ε
  have hLε1 : 1 ≤ L * ε := by
    have := (div_le_iff₀ hε).mp hLε
    linarith
  have hexp_ge : ∀ u : ℝ, 1 + u ≤ Real.exp u := fun u => by linarith [Real.add_one_le_exp u]
  have hz2 : 2 ≤ x ^ ε := by rw [hxε]; linarith [hexp_ge (L * ε)]
  -- the floor of x^a
  have hLa : (3 : ℝ) ^ 13 + Real.log 2 ≤ L * a := by
    have := (div_le_iff₀ ha0).mp hL5
    linarith
  have hy : x ^ a = Real.exp (L * a) := hrpow a
  have hy2 : 2 ≤ x ^ a := by
    have h1 : (1 : ℝ) ≤ L * a := by nlinarith [pow_pos (by norm_num : (0:ℝ) < 3) 13]
    rw [hy]; linarith [hexp_ge (L * a)]
  set D : ℕ := ⌊x ^ a⌋₊ with hD
  have hDle : (D : ℝ) ≤ x ^ a := Nat.floor_le (by linarith)
  have hDgt : x ^ a < D + 1 := Nat.lt_floor_add_one _
  have hDhalf : x ^ a / 2 < D := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hlogD : L * a - Real.log 2 ≤ Real.log D := by
    have : Real.log (x ^ a / 2) ≤ Real.log D := Real.log_le_log (by positivity) hDhalf.le
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos] at this
    linarith [this]
  have hlogz : Real.log (x ^ ε) = ε * L := Real.log_rpow hxpos ε
  refine ⟨hx1, by linarith, hz2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlogz]
    have : Real.log 2 ≤ ι / 2 * ε * L := by
      have h := (div_le_iff₀ (by positivity : (0:ℝ) < ι * ε)).mp hL3
      linarith
    have e : L * a = (2 + ι) * ε * L := by rw [ha]; ring
    linarith
  · -- x^ε < D
    have h1 : 2 * Real.exp (L * ε) ≤ Real.exp (L * a) := by
      have h2 : (1 : ℝ) ≤ L * a - L * ε := by
        have : L * a - L * ε = (1 + ι) * ε * L := by rw [ha]; ring
        rw [this]
        have := mul_pos (mul_pos hι hε) hLpos
        linarith
      have h3 : Real.exp (L * a) = Real.exp (L * ε) * Real.exp (L * a - L * ε) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h3]
      have := hexp_ge (L * a - L * ε)
      have := Real.exp_pos (L * ε)
      nlinarith
    rw [hxε]
    rw [hy] at hDhalf
    linarith
  · have : (3 : ℝ) ^ 13 ≤ L * a - Real.log 2 := by linarith
    linarith
  · -- error term
    set u : ℝ := Real.log D with hu
    have hu1 : Qq ^ 3 ≤ u := by
      have : Qq ^ 3 + Real.log 2 ≤ L * a := by
        have := (div_le_iff₀ ha0).mp hL6
        linarith
      linarith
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
      _ = f₀ / 2 := by rw [hQq]; field_simp
  · -- C_r * L ≤ x^w
    rw [hrpow w]
    have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ L * w)
    have h2 : |C_r| ≤ L * w ^ 2 / 2 := by
      have := (div_le_iff₀ (by positivity : (0:ℝ) < w ^ 2)).mp hL7
      linarith
    have h4 : C_r * L ≤ |C_r| * L := mul_le_mul_of_nonneg_right (le_abs_self _) hLpos.le
    have h3 : |C_r| * L ≤ (L * w) ^ 2 / 2 := by
      calc |C_r| * L ≤ (L * w ^ 2 / 2) * L := mul_le_mul_of_nonneg_right h2 hLpos.le
        _ = (L * w) ^ 2 / 2 := by ring
    linarith [h1, h3, h4, sq_nonneg (L * w), (mul_pos hLpos hw0).le]
  · have h := (div_le_iff₀ hc₃).mp hL8
    have h1 : Cr ≤ c₃ / 4 * L := by linarith
    have h2 : Cr ≤ c₃ / 4 * L ^ 2 := by
      have : L ≤ L ^ 2 := by nlinarith
      calc Cr ≤ c₃ / 4 * L := h1
        _ ≤ c₃ / 4 * L ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
    calc Cr * L ≤ (c₃ / 4 * L ^ 2) * L := mul_le_mul_of_nonneg_right h2 hLpos.le
      _ = c₃ / 4 * L ^ 3 := by ring
  · -- x ≥ L^4/64
    have hx_eq : x = Real.exp (L / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (L / 2) = L := by push_cast; ring
      rw [this]; exact (Real.exp_log hxpos).symm
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ L / 2)
    have hq' : L ^ 2 / 8 ≤ Real.exp (L / 2) := by linarith [hq]
    have hx64 : L ^ 4 / 64 ≤ x := by
      rw [hx_eq]
      have h5 : (L ^ 2 / 8) ^ 2 ≤ Real.exp (L / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hq' 2
      calc L ^ 4 / 64 = (L ^ 2 / 8) ^ 2 := by ring
        _ ≤ _ := h5
    have h := (div_le_iff₀ hc₃).mp hL9
    have h6 : Cr ≤ c₃ / 256 * L := by linarith
    calc Cr * L ^ 3 ≤ (c₃ / 256 * L) * L ^ 3 := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = c₃ / 4 * (L ^ 4 / 64) := by ring
      _ ≤ c₃ / 4 * x := mul_le_mul_of_nonneg_left hx64 (by positivity)

private lemma apError_nonneg (X : ℝ) (q : ℕ) : 0 ≤ apError X q :=
  Real.iSup_nonneg (fun _ => abs_nonneg _)

private lemma V_lower (S : BoundingSieve) (K z : ℝ) (hK2 : 2 ≤ K)
    (hdim : MathlibNt.SieveTheory.SwitchingPrinciple.HasDimensionOneLocalProductBound S K)
    (hz2 : 2 ≤ z) (hS1 : ∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z)
    (hS2 : ∀ p : ℕ, p.Prime → p ∣ S.prodPrimes →
        S.nu p ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ∧ S.nu p ≤ 1 / 2) :
    Real.log 2 / (1 + K / Real.log 2) / Real.log z ≤
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ K := by linarith
  have hlogzpos : 0 < Real.log z := Real.log_pos (by linarith)
  set v₀ : ℝ := Real.log 2 / (1 + K / Real.log 2) with hv₀
  have hv₀pos : 0 < v₀ := by positivity
  have h := hdim 2 z le_rfl (by linarith)
  have hfilt : S.prodPrimes.primeFactors.filter
      (fun p : ℕ => 2 ≤ (p : ℝ) ∧ (p : ℝ) < z) = S.prodPrimes.primeFactors :=
    Finset.filter_true_of_mem (fun p hp =>
      ⟨by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le, hS1 p hp⟩)
  rw [hfilt, Finset.prod_inv_distrib] at h
  have hVpos : 0 < AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    unfold AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
    apply Finset.prod_pos
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have := (hS2 p hpp (Nat.dvd_of_mem_primeFactors hp)).2
    linarith
  unfold AnalyticNumberTheory.Sieve.sieveProductPrimeFactors at hVpos ⊢
  set V := ∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p) with hVdef
  rw [div_le_iff₀ hlogzpos]
  have h1 : 1 ≤ V * (Real.log z / Real.log 2 * (1 + K / Real.log 2)) := by
    have := mul_le_mul_of_nonneg_left h hVpos.le
    rwa [mul_inv_cancel₀ hVpos.ne'] at this
  have e : V * (Real.log z / Real.log 2 * (1 + K / Real.log 2)) =
      (V * Real.log z * (1 + K / Real.log 2)) / Real.log 2 := by ring
  rw [e, le_div_iff₀ hl2] at h1
  rw [hv₀, div_le_iff₀ (by positivity)]
  linarith

private lemma err_bound (S : BoundingSieve) (D d r : ℕ) (x δ ι ε a : ℝ) (hd : 0 < d) (hr : 0 < r)
    (hxpos : 0 < x) (ha : a = (2 + ι) * ε)
    (hdx : (d : ℝ) ≤ x ^ δ) (hrx : (r : ℝ) ≤ x ^ (ι * ε)) (hDle : (D : ℝ) ≤ x ^ a)
    (hS4 : ∀ e ∈ S.prodPrimes.divisors, |S.rem e| ≤ apError ((d : ℝ) * x) (d * r * e))
    (hsum : (∑ q ∈ (Finset.Icc 1 ⌊x ^ (δ + 2 * (1 + ι) * ε)⌋₊).filter (fun q => d ∣ q),
          apError (d * x) q) ≤ x / Real.log x ^ 5) :
    S.errSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight S.prodPrimes D) ≤
      x / Real.log x ^ 5 := by
  classical
  unfold BoundingSieve.errSum
  have hdr : 0 < d * r := Nat.mul_pos hd (by omega)
  calc ∑ e ∈ Nat.divisors S.prodPrimes,
        |MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight S.prodPrimes D e| * |S.rem e|
      ≤ ∑ e ∈ (Nat.divisors S.prodPrimes).filter (fun e => e < D),
          apError ((d : ℝ) * x) (d * r * e) := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro e he
        by_cases hlt : e < D
        · rw [if_pos hlt]
          have h1 : |MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight S.prodPrimes D e| ≤ 1 := by
            unfold MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight
            split_ifs <;> norm_num
          calc _ ≤ 1 * |S.rem e| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact hS4 e he
        · rw [if_neg hlt]
          have : MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight S.prodPrimes D e = 0 := by
            unfold MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight
            rw [if_neg]
            rintro ⟨_, h, _⟩
            exact hlt h
          rw [this]; simp
    _ = ∑ m ∈ ((Nat.divisors S.prodPrimes).filter (fun e => e < D)).image (fun e => d * r * e),
          apError ((d : ℝ) * x) m := by
        rw [Finset.sum_image]
        intro e1 _ e2 _ h
        exact Nat.eq_of_mul_eq_mul_left hdr h
    _ ≤ ∑ q ∈ (Finset.Icc 1 ⌊x ^ (δ + 2 * (1 + ι) * ε)⌋₊).filter (fun q => d ∣ q),
          apError ((d : ℝ) * x) q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors] at hm
          obtain ⟨e, ⟨⟨heP, hP0⟩, heD⟩, rfl⟩ := hm
          have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hP0 (zero_dvd_iff.mp heP))
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨Nat.mul_pos hdr he0, Nat.le_floor ?_⟩, ⟨r * e, by ring⟩⟩
          have h1 : (r : ℝ) ≤ x ^ (ι * ε) := hrx
          have h2 : (e : ℝ) ≤ x ^ a := le_trans (by exact_mod_cast heD.le) hDle
          have h3 : ((d * r * e : ℕ) : ℝ) = (d : ℝ) * r * e := by push_cast; ring
          rw [h3]
          calc (d : ℝ) * r * e ≤ x ^ δ * x ^ (ι * ε) * x ^ a := by
                gcongr
            _ = x ^ (δ + 2 * (1 + ι) * ε) := by
                rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ha]; congr 1; ring
        · intro m _ _; exact apError_nonneg _ _
    _ ≤ x / Real.log x ^ 5 := hsum

end L2Aux

open L2Aux Filter
open Filter

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_2 (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 10) (δ : ℝ) (hδ : 0 < δ)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 5) (C_r c_d : ℝ) (hc_d : 0 < c_d) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (d r : ℕ) (b : ℤ),
      0 < d → Even d → (d : ℝ) ≤ x ^ δ → c_d * d ≤ (Nat.totient d : ℝ) →
      1 ≤ r → (r : ℝ) ≤ C_r * Real.log x → Int.gcd (b * d + 1) r = 1 → Int.gcd b r = 1 →
      (∑ q ∈ (Finset.Icc 1 ⌊x ^ (δ + 2 * (1 + ι) * ε)⌋₊).filter (fun q => d ∣ q),
          apError (d * x) q) ≤ x / Real.log x ^ 5 →
      c * x / ((Nat.totient r : ℝ) * Real.log x ^ 2) ≤
        ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (d * k + 1).Prime ∧
          x ^ ε ≤ (k.minFac : ℝ)}.ncard : ℝ) := by
  classical
  obtain ⟨K, hK2, hdimK⟩ := p246g_l2_dim_one
  obtain ⟨A, hA, hJR⟩ := MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget
  obtain ⟨c₂, hc₂, X₀, hX₀4, hπ⟩ := pi_lower
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ K := by linarith
  set γc : ℝ := 2 * Real.exp Real.eulerMascheroniConstant with hγc
  have hγc0 : 0 < γc := by positivity
  set f₀ : ℝ := γc * Real.log (1 + ι / 2) / 3 with hf₀
  have hlog1 : 0 < Real.log (1 + ι / 2) := Real.log_pos (by linarith)
  have hf₀pos : 0 < f₀ := by positivity
  set v₀ : ℝ := Real.log 2 / (1 + K / Real.log 2) with hv₀
  have hv₀pos : 0 < v₀ := by positivity
  set Cr : ℝ := max C_r 1 with hCr
  have hCr1 : 1 ≤ Cr := le_max_right _ _
  have hCrC : C_r ≤ Cr := le_max_left _ _
  set c₃ : ℝ := c₂ * v₀ * f₀ / (2 * (1 + δ) * ε) with hc₃
  have hc₃pos : 0 < c₃ := by positivity
  have key := facts ι ε A K f₀ Cr c₃ C_r X₀ hι hε hA hf₀pos hCr1 hc₃pos
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp key
  refine ⟨c₃ / 2, by positivity, x₀, ?_⟩
  intro x hx d r b hd hdev hdx hcd hr hrC hcop hbr hsum
  obtain ⟨hx1, hX2x, hz2, hG2, hG3, hG4, hG5, hG6, hG8, hG9⟩ := hx₀ x hx
  have hxpos : 0 < x := by linarith
  set L : ℝ := Real.log x with hL
  have hLpos : 0 < L := Real.log_pos hx1
  set z : ℝ := x ^ ε with hz
  set a : ℝ := (2 + ι) * ε with ha
  set D : ℕ := ⌊x ^ a⌋₊ with hD
  have hDle : (D : ℝ) ≤ x ^ a := Nat.floor_le (by positivity)
  have hz1 : 1 < z := by linarith
  have hlogz : Real.log z = ε * L := Real.log_rpow hxpos ε
  have hlogzpos : 0 < Real.log z := by rw [hlogz]; positivity
  have hD2 : 2 ≤ D := by
    have : (2 : ℝ) ≤ D := by linarith
    exact_mod_cast this
  have hDpos : (0 : ℝ) < D := by linarith
  -- the sieve
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨S, hS1, hS2, hS3, hS4, hS5⟩ := p246g_l2_ap_sieve d r b x z hd hdev (by omega) hcop hbr
  have hdim := hdimK S hS2
  have hV : v₀ / Real.log z ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S :=
    V_lower S K z hK2 hdim hz2 hS1 hS2
  have hVpos' : 0 < AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S :=
    lt_of_lt_of_le (by positivity) hV
  -- apply the Jurkat-Richert lower sieve
  have hlogD_hi : Real.log D ≤ (2 + ι) * Real.log z := by
    have h1 : Real.log D ≤ Real.log (x ^ a) := Real.log_le_log hDpos hDle
    rw [Real.log_rpow hxpos, hlogz] at *
    rw [ha] at h1
    linarith
  set t : ℝ := Real.log D / Real.log z with ht
  have ht_lo : 2 + ι / 2 ≤ t := by rw [ht, le_div_iff₀ hlogzpos]; exact hG2
  have ht_hi : t ≤ 2 + ι := by rw [ht, div_le_iff₀ hlogzpos]; exact hlogD_hi
  have ht2 : 2 ≤ t := by linarith
  have ht3 : t ≤ 3 := by linarith
  have h3pow : (3 : ℝ) ≤ 3 ^ 13 := by norm_num
  have ht13 : t ^ 13 ≤ Real.log D :=
    (pow_le_pow_left₀ (by linarith) ht3 13).trans hG4
  have hexp1 : Real.exp 1 ≤ Real.log D := by
    have : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
    linarith
  have hJ := hJR S K hK2 hdim D z hD2 hz1 hS1 ht2 ht13 hexp1
  have hft : f₀ ≤ MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f t := by
    rw [p246g_l2_jr_formula t ht2 ht3]
    have h1 : Real.log (1 + ι / 2) ≤ Real.log (t - 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : 0 ≤ Real.log (t - 1) := le_trans hlog1.le h1
    calc f₀ = γc * Real.log (1 + ι / 2) / 3 := rfl
      _ ≤ γc * Real.log (t - 1) / 3 := by gcongr
      _ ≤ 2 * Real.exp Real.eulerMascheroniConstant * Real.log (t - 1) / t := by
          rw [hγc]
          exact div_le_div_of_nonneg_left (by positivity) (by linarith) ht3
  have hmain : (v₀ / Real.log z) * (f₀ / 2) ≤
      S.mainSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight S.prodPrimes D) := by
    have h1 : f₀ / 2 ≤ MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f t -
        A * Real.exp (Real.sqrt K) * (Real.log (D : ℝ)) ^ (-(1 / 3 : ℝ)) := by linarith
    calc (v₀ / Real.log z) * (f₀ / 2)
        ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S * (f₀ / 2) :=
          mul_le_mul_of_nonneg_right hV (by positivity)
      _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
          (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f t -
            A * Real.exp (Real.sqrt K) * (Real.log (D : ℝ)) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hVpos'.le
      _ ≤ _ := hJ
  -- the lower bound sieve inequality
  have hcert := p246g_l2_rosser_cert S.prodPrimes D S.prodPrimes_squarefree (fun p hp => by
    have h1 := hS1 p hp
    have h2 : (p : ℝ) < D := by linarith
    exact_mod_cast h2)
  have hlow := p246g_l2_sieve_lower S (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight S.prodPrimes D)
    hcert
  have herr := err_bound S D d r x δ ι ε a hd (by omega) hxpos ha hdx (hrC.trans hG6) hDle hS4 hsum
  -- the total mass
  have hd2 : (2 : ℝ) ≤ d := by
    obtain ⟨m, hm⟩ := hdev
    have : 2 ≤ d := by omega
    exact_mod_cast this
  have hdx_ge : 2 * x ≤ (d : ℝ) * x := mul_le_mul_of_nonneg_right hd2 hxpos.le
  have hXX : X₀ ≤ (d : ℝ) * x := hX2x.trans hdx_ge
  have hπX := hπ ((d : ℝ) * x) hXX
  have hdxpos : 0 < (d : ℝ) * x := by positivity
  have hlogXpos : 0 < Real.log ((d : ℝ) * x) := Real.log_pos (by linarith)
  have hlogX : Real.log ((d : ℝ) * x) ≤ (1 + δ) * L := by
    rw [Real.log_mul (by positivity) hxpos.ne']
    have h1 : Real.log (d : ℝ) ≤ δ * L := by
      calc Real.log (d : ℝ) ≤ Real.log (x ^ δ) := Real.log_le_log (by positivity) hdx
        _ = δ * L := Real.log_rpow hxpos δ
    linarith
  have hΦ : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hΦdr : (0 : ℝ) < Nat.totient (d * r) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hd (by omega))
  have hphi : (Nat.totient (d * r) : ℝ) ≤ d * Nat.totient r := by
    have := p246g_l2_phi_facts.1 r d
    rw [mul_comm r d] at this
    exact_mod_cast this
  have hM : c₂ * x / ((1 + δ) * L * Nat.totient r) ≤ S.totalMass := by
    rw [hS3]
    have hπnn : 0 ≤ (Nat.primeCounting ⌊(d : ℝ) * x⌋₊ : ℝ) := Nat.cast_nonneg _
    calc c₂ * x / ((1 + δ) * L * Nat.totient r)
        ≤ c₂ * x / (Real.log ((d : ℝ) * x) * Nat.totient r) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hlogX hΦ.le
      _ = (c₂ * ((d : ℝ) * x) / Real.log ((d : ℝ) * x)) / (d * Nat.totient r) := by
          field_simp
      _ ≤ (Nat.primeCounting ⌊(d : ℝ) * x⌋₊ : ℝ) / (Nat.totient (d * r) : ℝ) := by
          apply div_le_div₀ hπnn hπX hΦdr hphi
  -- combine
  have hMnn : 0 ≤ c₂ * x / ((1 + δ) * L * Nat.totient r) := by positivity
  have hprod : c₃ * x / (Nat.totient r * L ^ 2) ≤
      S.totalMass * S.mainSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight S.prodPrimes D) := by
    have e : c₃ * x / (Nat.totient r * L ^ 2) =
        (c₂ * x / ((1 + δ) * L * Nat.totient r)) * ((v₀ / Real.log z) * (f₀ / 2)) := by
      rw [hc₃, hlogz]; field_simp
    rw [e]
    exact mul_le_mul hM hmain (by positivity) (le_trans hMnn hM)
  have hcount := hS5
  have hΦr : (Nat.totient r : ℝ) ≤ Cr * L := by
    have h1 : (Nat.totient r : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
    have h2 : C_r * L ≤ Cr * L := mul_le_mul_of_nonneg_right hCrC hLpos.le
    linarith
  have hA1 : x / L ^ 5 ≤ c₃ / 4 * x / (Nat.totient r * L ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (Nat.totient r : ℝ) ≤ c₃ / 4 * L ^ 3 := hΦr.trans hG8
    have h2 : (Nat.totient r : ℝ) * L ^ 2 ≤ c₃ / 4 * L ^ 5 := by
      calc (Nat.totient r : ℝ) * L ^ 2 ≤ (c₃ / 4 * L ^ 3) * L ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = c₃ / 4 * L ^ 5 := by ring
    calc x * ((Nat.totient r : ℝ) * L ^ 2) ≤ x * (c₃ / 4 * L ^ 5) :=
          mul_le_mul_of_nonneg_left h2 hxpos.le
      _ = c₃ / 4 * x * L ^ 5 := by ring
  have hA2 : 1 ≤ c₃ / 4 * x / (Nat.totient r * L ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : (Nat.totient r : ℝ) * L ^ 2 ≤ Cr * L ^ 3 := by
      calc (Nat.totient r : ℝ) * L ^ 2 ≤ (Cr * L) * L ^ 2 :=
            mul_le_mul_of_nonneg_right hΦr (by positivity)
        _ = Cr * L ^ 3 := by ring
    linarith
  set Y : ℝ := c₃ / 4 * x / (Nat.totient r * L ^ 2) with hY
  have h4Y : c₃ * x / (Nat.totient r * L ^ 2) = 4 * Y := by rw [hY]; ring
  have h2Y : c₃ / 2 * x / (Nat.totient r * L ^ 2) = 2 * Y := by rw [hY]; ring
  rw [h2Y]
  rw [h4Y] at hprod
  linarith [hlow, herr, hprod, hcount, hA1, hA2]
