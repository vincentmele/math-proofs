/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_hsl`, Prove2Me theorem 3c822cb0-b0cd-524a-81ff-fbd6fe9af9e7
  https://prove2.me/theorems/3c822cb0-b0cd-524a-81ff-fbd6fe9af9e7
Submission 1fe7f3f7-5b6b-4794-997a-7632f10aebd3 by vincentmele,
  submitted 2026-12-30 05:40 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 04:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_hsl`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246i_sandwich
import Theorems.Thm_LarsenShiftedCarmichael_p246i_landau
import Theorems.Thm_KStar_IdealCounting_card_ideals_le_tuples
import Theorems.Thm_KStar_IdealCounting_card_tuples_le

/-!
# The explicit ideal count (H-SLw), from Landau's estimate for the smoothed count

Write `N(y)` for the number of nonzero ideals of norm at most `y`, `D = |Δ_K|`, `L = log D`, `κ` for the residue,
`w(y) = D^{1/(n+1)} y^{(n-1)/(n+1)}`, and `Ξ(y, z)` for the `n`-th difference with step `z` of the Riesz mean
`Ω(y) = (1/n!) ∑_{m ≤ y} τ_m (y - m)^n`. The two children give
* `p246i_sandwich`: `z^n N(y) ≤ Ξ(y, z) ≤ z^n N(y + n z)`;
* `p246i_landau`: `|Ξ(y, w(y)) - κ y w(y)^n| ≤ (n κ + C L^n) w(y)^{n+1}` for `y ≥ 2√D`, `C = (n+1)^{28(n+1)}`.
With `X = √((2n)^{n+1} D)` (so that `w(X) = X/(2n)`):
* `κ ≤ (3 B^n + C/n) L^n`, `B = 2(n+1)^2`, from both children at `y = X` and `N(y) ≤ y (1 + log y)^{n-1}`
  (`KStar.IdealCounting`);
* for `y ≥ X`: the upper bound at `y` and the lower bound at `y - n w(y) ≥ y/2`;
* for `y < X`: the trivial bound and `y ≤ 2n w(y)`.
-/

open NumberField nonZeroDivisors

namespace P246nHSL

variable (K : Type) [Field K] [NumberField K]

/-- The number of nonzero ideals of norm at most `y`. -/
private noncomputable def N (y : ℝ) : ℝ :=
  (Nat.card {I : (Ideal (𝓞 K))⁰ // ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ y} : ℝ)

/-- The `n`-th difference with step `z` of the Riesz mean of order `n`. -/
private noncomputable def Xi (n : ℕ) (x z : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
    ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊,
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (x + (l : ℝ) * z - (m : ℝ)) ^ n /
        (n.factorial : ℝ)

private lemma N_mono {a b : ℝ} (hab : a ≤ b) : N K a ≤ N K b := by
  unfold N
  have hfin : {I : (Ideal (𝓞 K))⁰ | ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ b}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le₀ ⌊b⌋₊).subset (fun I hI => Nat.le_floor hI)
  have h := Nat.card_mono hfin
    (show {I : (Ideal (𝓞 K))⁰ | ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ a} ⊆ _ from
      fun I (hI : _ ≤ a) => le_trans hI hab)
  exact_mod_cast h

private lemma N_eq_zero {y : ℝ} (hy : y < 1) : N K y = 0 := by
  unfold N
  have : IsEmpty {I : (Ideal (𝓞 K))⁰ // ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ y} := by
    refine ⟨fun I => ?_⟩
    have h1 : 1 ≤ Ideal.absNorm (I.1 : Ideal (𝓞 K)) := Ideal.absNorm_pos_of_nonZeroDivisors I.1
    have h2 : (1 : ℝ) ≤ ((Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := I.2
    linarith
  simp

private lemma card_eq_ne_bot (y : ℝ) (hy : 0 ≤ y) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ y} =
      Nat.card {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I ≤ ⌊y⌋₊} := by
  refine Nat.card_congr
    { toFun := fun I => ⟨(I.1 : Ideal (𝓞 K)),
        fun h => Ideal.absNorm_ne_zero_of_nonZeroDivisors I.1 (by rw [h, Ideal.absNorm_bot]),
        Nat.le_floor I.2⟩
      invFun := fun J => ⟨⟨J.1, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
          (fun h => J.2.1 (Ideal.absNorm_eq_zero_iff.mp h))⟩, (Nat.le_floor_iff hy).mp J.2.2⟩
      left_inv := fun I => rfl
      right_inv := fun J => rfl }

/-- `N(y) ≤ y (1 + log y)^{n-1}` for `y ≥ 1` (`KStar.IdealCounting`). -/
private lemma N_le (k : ℕ) (hk : Module.finrank ℚ K = k + 1) (y : ℝ) (hy : 1 ≤ y) :
    N K y ≤ y * (1 + Real.log y) ^ k := by
  unfold N
  rw [card_eq_ne_bot K y (by linarith)]
  have hM1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have hMy : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le (by linarith)
  have h1 := KStar.IdealCounting.card_ideals_le_tuples K ⌊y⌋₊
  rw [hk] at h1
  have h2 := KStar.IdealCounting.card_tuples_le k ⌊y⌋₊ hM1
  have hM1' : (1 : ℝ) ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hM1
  have h3 : (Nat.card {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I ≤ ⌊y⌋₊} : ℝ) ≤
      ((⌊y⌋₊ : ℕ) : ℝ) * (1 + Real.log ((⌊y⌋₊ : ℕ) : ℝ)) ^ k :=
    le_trans (by exact_mod_cast h1) h2
  refine le_trans h3 ?_
  have hlogM : 0 ≤ Real.log ((⌊y⌋₊ : ℕ) : ℝ) := Real.log_nonneg hM1'
  have hlog : Real.log ((⌊y⌋₊ : ℕ) : ℝ) ≤ Real.log y := Real.log_le_log (by linarith) hMy
  have h4 : (1 + Real.log ((⌊y⌋₊ : ℕ) : ℝ)) ^ k ≤ (1 + Real.log y) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  exact mul_le_mul hMy h4 (by positivity) (by linarith)

/-- `w(x)^{n+1} = D x^{n-1}`. -/
private lemma w_pow (D x : ℝ) (n : ℕ) (hn : 1 ≤ n) (hD : 0 ≤ D) (hx : 0 ≤ x) :
    (D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) ^ (n + 1) = D * x ^ (n - 1) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_pow, ← Real.rpow_natCast (D ^ _), ← Real.rpow_mul hD, ← Real.rpow_natCast (x ^ _),
    ← Real.rpow_mul hx]
  have h1 : 1 / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
  have h2 : ((n : ℝ) - 1) / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn]; push_cast; field_simp
  rw [h1, h2, Real.rpow_one, Real.rpow_natCast]

private lemma w_pos (D x : ℝ) (n : ℕ) (hD : 0 < D) (hx : 0 < x) :
    0 < D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by positivity

private lemma w_mono (D x y : ℝ) (n : ℕ) (hn : 1 ≤ n) (hD : 0 ≤ D) (hx : 0 ≤ x) (hxy : x ≤ y) :
    D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) ≤
      D ^ (1 / ((n : ℝ) + 1)) * y ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy he) (by positivity)

/-- `w(x) ≤ c x` once `D ≤ c^{n+1} x^2`. -/
private lemma w_le (D x c : ℝ) (n : ℕ) (hn : 1 ≤ n) (hD : 0 ≤ D) (hx : 0 < x) (hc : 0 < c)
    (h : D ≤ c ^ (n + 1) * x ^ 2) :
    D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) ≤ c * x := by
  have hw0 : 0 ≤ D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by positivity
  refine (pow_le_pow_iff_left₀ hw0 (by positivity) (by omega : n + 1 ≠ 0)).mp ?_
  rw [w_pow D x n hn hD hx.le, mul_pow]
  have hpow : x ^ (n + 1) = x ^ 2 * x ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  rw [hpow]
  have : 0 ≤ x ^ (n - 1) := by positivity
  nlinarith

/-- `x ≤ c w(x)` once `x^2 ≤ c^{n+1} D`. -/
private lemma le_w (D x c : ℝ) (n : ℕ) (hn : 1 ≤ n) (hD : 0 ≤ D) (hx : 0 < x) (hc : 0 < c)
    (h : x ^ 2 ≤ c ^ (n + 1) * D) :
    x ≤ c * (D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) := by
  have hw0 : 0 ≤ D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by positivity
  refine (pow_le_pow_iff_left₀ hx.le (by positivity) (by omega : n + 1 ≠ 0)).mp ?_
  rw [mul_pow, w_pow D x n hn hD hx.le]
  have hpow : x ^ (n + 1) = x ^ 2 * x ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  rw [hpow]
  have : 0 ≤ x ^ (n - 1) := by positivity
  nlinarith

/-- The numerical inequality `8 n B^n + 3 C ≤ (n+1)^{29(n+1)}`, `B = 2(n+1)^2`, `C = (n+1)^{28(n+1)}`. -/
private lemma const_le (n : ℕ) (hn : 2 ≤ n) :
    8 * (n : ℝ) * (2 * ((n : ℝ) + 1) ^ 2) ^ n + 3 * ((n : ℝ) + 1) ^ (28 * ((n : ℝ) + 1)) ≤
      ((n : ℝ) + 1) ^ (29 * ((n : ℝ) + 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hC : ((n : ℝ) + 1) ^ (28 * ((n : ℝ) + 1)) = ((n : ℝ) + 1) ^ (28 * (n + 1)) := by
    rw [← Real.rpow_natCast]; congr 1; norm_cast
  have hC29 : ((n : ℝ) + 1) ^ (29 * ((n : ℝ) + 1)) = ((n : ℝ) + 1) ^ (29 * (n + 1)) := by
    rw [← Real.rpow_natCast]; congr 1; norm_cast
  rw [hC, hC29]
  -- 8 n 2^n (n+1)^{2n} ≤ (n+1)^{3n+3} ≤ (n+1)^{28(n+1)}
  have h8 : 8 * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n - 2) (sq_nonneg (n : ℝ))]
  have h2 : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
  have hB : (2 * ((n : ℝ) + 1) ^ 2) ^ n = 2 ^ n * ((n : ℝ) + 1) ^ (2 * n) := by
    rw [mul_pow, ← pow_mul]
  have hstep : 8 * (n : ℝ) * (2 * ((n : ℝ) + 1) ^ 2) ^ n ≤ ((n : ℝ) + 1) ^ (28 * (n + 1)) := by
    rw [hB]
    calc 8 * (n : ℝ) * (2 ^ n * ((n : ℝ) + 1) ^ (2 * n))
        ≤ ((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ (2 * n)) := by
          apply mul_le_mul h8 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity) (by positivity)
      _ = ((n : ℝ) + 1) ^ (3 * n + 3) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ ((n : ℝ) + 1) ^ (28 * (n + 1)) := pow_le_pow_right₀ hb (by omega)
  have h27 : (27 : ℝ) ≤ ((n : ℝ) + 1) ^ (n + 1) := by
    calc (27 : ℝ) = 3 ^ 3 := by norm_num
      _ ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      _ ≤ ((n : ℝ) + 1) ^ (n + 1) := pow_le_pow_right₀ hb (by omega)
  have hsplit : ((n : ℝ) + 1) ^ (29 * (n + 1)) = ((n : ℝ) + 1) ^ (n + 1) * ((n : ℝ) + 1) ^ (28 * (n + 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit]
  have hCpos : 0 ≤ ((n : ℝ) + 1) ^ (28 * (n + 1)) := by positivity
  nlinarith

end P246nHSL

set_option maxHeartbeats 1000000 in
open P246nHSL in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_hsl (K : Type) [Field K] [NumberField K] (hK : 2 ≤ Module.finrank ℚ K) (x : ℝ) (hx : 0 < x) :
    |(Nat.card {I : (Ideal (𝓞 K))⁰ // ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ x} : ℝ) -
        dedekindZeta_residue K * x| ≤
      ((Module.finrank ℚ K : ℝ) + 1) ^ (29 * ((Module.finrank ℚ K : ℝ) + 1)) *
        |(discr K : ℝ)| ^ (1 / ((Module.finrank ℚ K : ℝ) + 1)) *
        Real.log |(discr K : ℝ)| ^ Module.finrank ℚ K *
        x ^ (1 - 2 / ((Module.finrank ℚ K : ℝ) + 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℚ K = n := ⟨_, rfl⟩
  have hn2 : 2 ≤ n := hn ▸ hK
  have hk : Module.finrank ℚ K = (n - 1) + 1 := by omega
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  -- the discriminant
  have hdisc : (2 : ℤ) < |discr K| := NumberField.abs_discr_gt_two (by omega)
  have hD3 : (3 : ℝ) ≤ |(discr K : ℝ)| := by
    have : (3 : ℤ) ≤ |discr K| := by omega
    rw [← Int.cast_abs]; exact_mod_cast this
  set D : ℝ := |(discr K : ℝ)| with hDdef
  have hD0 : 0 < D := by linarith
  set L : ℝ := Real.log D with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hD0]
    have := Real.exp_one_lt_d9
    linarith
  set κ : ℝ := dedekindZeta_residue K with hκdef
  have hκ : 0 < κ := dedekindZeta_residue_pos K
  set C : ℝ := ((n : ℝ) + 1) ^ (28 * ((n : ℝ) + 1)) with hCdef
  have hC0 : 0 ≤ C := by positivity
  set B : ℝ := 2 * ((n : ℝ) + 1) ^ 2 with hBdef
  have hB1 : 1 ≤ B := by nlinarith
  -- the step function w
  set w : ℝ → ℝ := fun y => D ^ (1 / ((n : ℝ) + 1)) * y ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) with hwdef
  have hwpos : ∀ y, 0 < y → 0 < w y := fun y hy => w_pos D y n hD0 hy
  -- the two children
  have hT : ∀ y, 2 * Real.sqrt D ≤ y →
      |Xi K n y (w y) - κ * y * (w y) ^ n| ≤ ((n : ℝ) * κ + C * L ^ n) * (w y) ^ (n + 1) :=
    fun y hy => LarsenShiftedCarmichael.p246i_landau K n hn hn2 y (w y) hy rfl
  have hS : ∀ y z, 0 ≤ y → 0 < z →
      z ^ n * N K y ≤ Xi K n y z ∧ Xi K n y z ≤ z ^ n * N K (y + (n : ℝ) * z) :=
    fun y z hy hz => LarsenShiftedCarmichael.p246i_sandwich K n hn hn1 y z hy hz
  -- upper and lower bounds for N from the two children
  have hup : ∀ y, 2 * Real.sqrt D ≤ y → N K y ≤ κ * y + ((n : ℝ) * κ + C * L ^ n) * w y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
    have hz := hwpos y hy0
    have h1 := (hS y (w y) hy0.le hz).1
    have h2 := (abs_le.mp (hT y hy)).2
    have hzn : 0 < (w y) ^ n := pow_pos hz n
    have : (w y) ^ n * N K y ≤ (w y) ^ n * (κ * y + ((n : ℝ) * κ + C * L ^ n) * w y) := by
      have e : (w y) ^ n * (κ * y + ((n : ℝ) * κ + C * L ^ n) * w y) =
          κ * y * (w y) ^ n + ((n : ℝ) * κ + C * L ^ n) * (w y) ^ (n + 1) := by ring
      rw [e]; linarith
    exact le_of_mul_le_mul_left this hzn
  have hlow : ∀ y, 2 * Real.sqrt D ≤ y →
      κ * y - ((n : ℝ) * κ + C * L ^ n) * w y ≤ N K (y + (n : ℝ) * w y) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
    have hz := hwpos y hy0
    have h1 := (hS y (w y) hy0.le hz).2
    have h2 := (abs_le.mp (hT y hy)).1
    have hzn : 0 < (w y) ^ n := pow_pos hz n
    have : (w y) ^ n * (κ * y - ((n : ℝ) * κ + C * L ^ n) * w y) ≤ (w y) ^ n * N K (y + (n : ℝ) * w y) := by
      have e : (w y) ^ n * (κ * y - ((n : ℝ) * κ + C * L ^ n) * w y) =
          κ * y * (w y) ^ n - ((n : ℝ) * κ + C * L ^ n) * (w y) ^ (n + 1) := by ring
      rw [e]; linarith
    exact le_of_mul_le_mul_left this hzn
  -- the threshold X = √((2n)^{n+1} D)
  set P : ℝ := (2 * (n : ℝ)) ^ (n + 1) with hPdef
  have hP16 : 16 ≤ P := by
    calc (16 : ℝ) ≤ 4 ^ 2 := by norm_num
      _ ≤ (2 * (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      _ ≤ (2 * (n : ℝ)) ^ (n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  set X : ℝ := Real.sqrt (P * D) with hXdef
  have hX2 : X ^ 2 = P * D := Real.sq_sqrt (by positivity)
  have hX0 : 0 < X := Real.sqrt_pos.mpr (by positivity)
  have hX4 : 4 * Real.sqrt D ≤ X := by
    rw [hXdef, Real.sqrt_mul (by positivity)]
    have : 4 ≤ Real.sqrt P := by
      rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hP16
    nlinarith [Real.sqrt_nonneg D]
  have hsqD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have hsqD1 : 1 ≤ Real.sqrt D := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith)
  -- w(y) ≤ y/(2n) for y ≥ X, and y ≤ 2n w(y) for y ≤ X
  have hwX : ∀ y, X ≤ y → w y ≤ (1 / (2 * (n : ℝ))) * y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hX0 hy
    refine w_le D y _ n hn1 hD0.le hy0 (by positivity) ?_
    have hy2 : X ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hX0.le hy 2
    have e : (1 / (2 * (n : ℝ))) ^ (n + 1) * P = 1 := by
      rw [hPdef, ← mul_pow]; field_simp; simp
    calc D = (1 / (2 * (n : ℝ))) ^ (n + 1) * X ^ 2 := by rw [hX2, ← mul_assoc, e, one_mul]
      _ ≤ (1 / (2 * (n : ℝ))) ^ (n + 1) * y ^ 2 := by gcongr
  have hyw : ∀ y, 0 < y → y ≤ X → y ≤ (2 * (n : ℝ)) * w y := by
    intro y hy0 hy
    refine le_w D y _ n hn1 hD0.le hy0 (by positivity) ?_
    have hy2 : y ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hy0.le hy 2
    rw [hX2] at hy2; exact hy2
  -- 1 + log y ≤ B L for 1 ≤ y ≤ 3X/2
  have hlogX : 1 + Real.log (3 / 2 * X) ≤ B * L := by
    have hlP : Real.log P ≤ ((n : ℝ) + 1) * (2 * (n : ℝ)) := by
      rw [hPdef, Real.log_pow]; push_cast
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * n by positivity)
      have h0 : 0 ≤ (n : ℝ) + 1 := by positivity
      nlinarith
    have hl32 : Real.log (3 / 2) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num); linarith
    have e : Real.log (3 / 2 * X) = Real.log (3 / 2) + (Real.log P + Real.log D) / 2 := by
      rw [Real.log_mul (by norm_num) hX0.ne', hXdef, Real.log_sqrt (by positivity),
        Real.log_mul (by positivity) hD0.ne']
    rw [e, hBdef, ← hLdef]
    nlinarith [mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ 2 + (n : ℝ) * ((n : ℝ) + 1)),
      mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 + 3 * n) (by linarith : (0 : ℝ) ≤ L)]
  have hlogle : ∀ y, 1 ≤ y → y ≤ 3 / 2 * X → (1 + Real.log y) ^ (n - 1) ≤ B ^ n * L ^ n := by
    intro y hy1 hy
    have h1 : 1 + Real.log y ≤ B * L := le_trans (by linarith [Real.log_le_log (by linarith) hy]) hlogX
    have h0 : 0 ≤ 1 + Real.log y := by linarith [Real.log_nonneg hy1]
    have hBL : 1 ≤ B * L := by nlinarith
    calc (1 + Real.log y) ^ (n - 1) ≤ (B * L) ^ (n - 1) := pow_le_pow_left₀ h0 h1 _
      _ ≤ (B * L) ^ n := pow_le_pow_right₀ hBL (by omega)
      _ = B ^ n * L ^ n := mul_pow _ _ _
  -- the residue bound
  have hκb : κ ≤ (3 * B ^ n + C / n) * L ^ n := by
    have hz := hwpos X hX0
    have hzX := hwX X le_rfl
    have hX2D : 2 * Real.sqrt D ≤ X := by linarith
    have hu := hup X hX2D
    have hN1 : N K X ≤ N K (3 / 2 * X) := N_mono K (by linarith)
    have hX1 : 1 ≤ 3 / 2 * X := by linarith
    have hN2 := N_le K (n - 1) hk (3 / 2 * X) hX1
    have hN3 := hlogle (3 / 2 * X) hX1 le_rfl
    -- κ X ≤ N(X) + n κ w + C L^n w  is too weak: use the lower bound instead
    have hl := hlow X hX2D
    have hN4 : N K (X + (n : ℝ) * w X) ≤ N K (3 / 2 * X) := by
      apply N_mono; have : (n : ℝ) * w X ≤ X / 2 := by
        have := mul_le_mul_of_nonneg_left hzX hnpos.le
        calc (n : ℝ) * w X ≤ (n : ℝ) * ((1 / (2 * (n : ℝ))) * X) := this
          _ = X / 2 := by field_simp
      linarith
    have hLn : 0 ≤ L ^ n := by positivity
    have hnw : (n : ℝ) * κ * w X ≤ κ * X / 2 := by
      have := mul_le_mul_of_nonneg_left hzX (by positivity : (0 : ℝ) ≤ (n : ℝ) * κ)
      calc (n : ℝ) * κ * w X ≤ (n : ℝ) * κ * ((1 / (2 * (n : ℝ))) * X) := this
        _ = κ * X / 2 := by field_simp
    have hCw : C * L ^ n * w X ≤ C * L ^ n * ((1 / (2 * (n : ℝ))) * X) :=
      mul_le_mul_of_nonneg_left hzX (by positivity)
    -- κ X / 2 ≤ (3X/2)(1 + log(3X/2))^{n-1} + C L^n X / (2n)
    have key : κ * X / 2 ≤ 3 / 2 * X * (B ^ n * L ^ n) + C * L ^ n * ((1 / (2 * (n : ℝ))) * X) := by
      have : κ * X - ((n : ℝ) * κ + C * L ^ n) * w X ≤ 3 / 2 * X * (B ^ n * L ^ n) := by
        calc _ ≤ N K (X + (n : ℝ) * w X) := hl
          _ ≤ N K (3 / 2 * X) := hN4
          _ ≤ 3 / 2 * X * (1 + Real.log (3 / 2 * X)) ^ (n - 1) := hN2
          _ ≤ 3 / 2 * X * (B ^ n * L ^ n) := by gcongr
      linarith
    have e : C * L ^ n * ((1 / (2 * (n : ℝ))) * X) = X / 2 * (C / n * L ^ n) := by
      field_simp
    rw [e] at key
    have h' : X / 2 * κ ≤ X / 2 * ((3 * B ^ n + C / n) * L ^ n) := by linarith
    have hX2' : 0 < X / 2 := by positivity
    exact le_of_mul_le_mul_left h' hX2'
  -- the main estimate in terms of w(x)
  have hmain : |N K x - κ * x| ≤ (8 * (n : ℝ) * B ^ n + 3 * C) * L ^ n * w x := by
    have hwx := hwpos x hx
    have hLn : 0 ≤ L ^ n := by positivity
    have hBn : 0 ≤ B ^ n := by positivity
    by_cases hxX : X ≤ x
    · -- Case II
      have hx2D : 2 * Real.sqrt D ≤ x := by linarith
      have hzx := hwX x hxX
      have hu := hup x hx2D
      -- the lower bound at x' = x - n w(x)
      set x' := x - (n : ℝ) * w x with hx'def
      have hnw : (n : ℝ) * w x ≤ x / 2 := by
        calc (n : ℝ) * w x ≤ (n : ℝ) * ((1 / (2 * (n : ℝ))) * x) := mul_le_mul_of_nonneg_left hzx hnpos.le
          _ = x / 2 := by field_simp
      have hx'0 : x / 2 ≤ x' := by linarith
      have hx'2D : 2 * Real.sqrt D ≤ x' := by linarith
      have hx'pos : 0 < x' := by linarith
      have hnw0 : 0 ≤ (n : ℝ) * w x := by positivity
      have hww : w x' ≤ w x := w_mono D x' x n hn1 hD0.le hx'pos.le (by linarith)
      have hl := hlow x' hx'2D
      have hN : N K (x' + (n : ℝ) * w x') ≤ N K x := by
        apply N_mono
        have : (n : ℝ) * w x' ≤ (n : ℝ) * w x := mul_le_mul_of_nonneg_left hww hnpos.le
        linarith
      have hlow' : κ * x - ((2 * (n : ℝ)) * κ + C * L ^ n) * w x ≤ N K x := by
        have h1 : ((n : ℝ) * κ + C * L ^ n) * w x' ≤ ((n : ℝ) * κ + C * L ^ n) * w x :=
          mul_le_mul_of_nonneg_left hww (by positivity)
        have h2 : κ * x' = κ * x - (n : ℝ) * κ * w x := by rw [hx'def]; ring
        nlinarith
      have hE : |N K x - κ * x| ≤ ((2 * (n : ℝ)) * κ + C * L ^ n) * w x := by
        rw [abs_le]; constructor
        · linarith
        · have : ((n : ℝ) * κ + C * L ^ n) * w x ≤ ((2 * (n : ℝ)) * κ + C * L ^ n) * w x := by
            apply mul_le_mul_of_nonneg_right _ hwx.le; nlinarith
          linarith
      refine le_trans hE (mul_le_mul_of_nonneg_right ?_ hwx.le)
      -- 2n κ + C L^n ≤ (8 n B^n + 3 C) L^n
      have : (2 * (n : ℝ)) * κ ≤ (2 * (n : ℝ)) * ((3 * B ^ n + C / n) * L ^ n) :=
        mul_le_mul_of_nonneg_left hκb (by positivity)
      have e : (2 * (n : ℝ)) * ((3 * B ^ n + C / n) * L ^ n) = (6 * (n : ℝ) * B ^ n + 2 * C) * L ^ n := by
        field_simp; ring
      rw [e] at this
      have h0 : 0 ≤ (n : ℝ) * B ^ n * L ^ n := by positivity
      nlinarith
    · -- Case I
      push Not at hxX
      have hxw := hyw x hx hxX.le
      have hNx : N K x ≤ x * (B ^ n * L ^ n) := by
        by_cases hx1 : 1 ≤ x
        · calc N K x ≤ x * (1 + Real.log x) ^ (n - 1) := N_le K (n - 1) hk x hx1
            _ ≤ x * (B ^ n * L ^ n) := by
                gcongr; exact hlogle x hx1 (by linarith)
        · push Not at hx1
          rw [N_eq_zero K hx1]; positivity
      have hN0 : 0 ≤ N K x := by unfold N; positivity
      have hκx : x * κ ≤ x * ((3 * B ^ n + C / n) * L ^ n) := mul_le_mul_of_nonneg_left hκb hx.le
      have h5 : 0 ≤ x * ((3 * B ^ n + C / n) * L ^ n) := by positivity
      have h6 : 0 ≤ x * (B ^ n * L ^ n) := by positivity
      have h7 : 0 ≤ κ * x := by positivity
      have hE : |N K x - κ * x| ≤ x * ((4 * B ^ n + C / n) * L ^ n) := by
        have e4 : x * ((4 * B ^ n + C / n) * L ^ n) = x * (B ^ n * L ^ n) + x * ((3 * B ^ n + C / n) * L ^ n) := by
          ring
        rw [abs_le, e4]; constructor
        · linarith
        · linarith
      have hpos : 0 ≤ (4 * B ^ n + C / n) * L ^ n := by positivity
      calc |N K x - κ * x| ≤ x * ((4 * B ^ n + C / n) * L ^ n) := hE
        _ ≤ (2 * (n : ℝ)) * w x * ((4 * B ^ n + C / n) * L ^ n) := mul_le_mul_of_nonneg_right hxw hpos
        _ = (8 * (n : ℝ) * B ^ n + 2 * C) * L ^ n * w x := by field_simp; ring
        _ ≤ (8 * (n : ℝ) * B ^ n + 3 * C) * L ^ n * w x := by
            apply mul_le_mul_of_nonneg_right _ hwx.le
            apply mul_le_mul_of_nonneg_right _ hLn; linarith
  -- conclude
  have hexp : (1 : ℝ) - 2 / ((n : ℝ) + 1) = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    field_simp; ring
  have hconst := const_le n hn2
  rw [hn]
  show |N K x - κ * x| ≤ ((n : ℝ) + 1) ^ (29 * ((n : ℝ) + 1)) * D ^ (1 / ((n : ℝ) + 1)) * L ^ n *
    x ^ (1 - 2 / ((n : ℝ) + 1))
  rw [hexp]
  have hwx : w x = D ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) := rfl
  have hwx0 := hwpos x hx
  have hLn : 0 ≤ L ^ n := by positivity
  calc |N K x - κ * x| ≤ (8 * (n : ℝ) * B ^ n + 3 * C) * L ^ n * w x := hmain
    _ ≤ ((n : ℝ) + 1) ^ (29 * ((n : ℝ) + 1)) * L ^ n * w x := by
        apply mul_le_mul_of_nonneg_right _ hwx0.le
        apply mul_le_mul_of_nonneg_right _ hLn
        exact hconst
    _ = _ := by rw [hwx]; ring
