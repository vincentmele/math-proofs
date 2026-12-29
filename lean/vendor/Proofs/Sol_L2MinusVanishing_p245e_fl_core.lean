/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_fl_core`, Prove2Me theorem 691cccfb-e2a7-52b3-b813-d88c7fd5e2c3
  https://prove2.me/theorems/691cccfb-e2a7-52b3-b813-d88c7fd5e2c3
Submission b312a871-e992-4a2d-b697-5bada479740d by vincentmele,
  submitted 2026-12-27 02:12 UTC, accepted 2026-12-27 02:17 UTC.
Statement by vincentmele, published 2026-12-27 01:30 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_core`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245e_fl_w
import Theorems.Thm_L2MinusVanishing_p245e_fl_comb
import Theorems.Thm_L2MinusVanishing_p245e_fl_main
import Theorems.Thm_L2MinusVanishing_p245e_fl_blocks
import Theorems.Thm_L2MinusVanishing_p245e_fl_param

/-!
# The fundamental lemma for large `u` (`p245e_fl_core`)

Route (a block-product Brun sieve in the manner of Hooley and Ford–Halberstam, in place of Halberstam–Richert's
Theorem 2.1′; the conclusion is that of their Theorem 2.5′). For `u = log X / log z ≥ u₀`:

* the sifting primes `p < z` of `𝔓` are cut into blocks of `k` dyadic levels (`p245e_fl_blocks`), with
  Bonferroni truncations `m 2^j` on block `j` (`p245e_fl_comb`), all weights supported on squarefree
  `d ≤ ∏_j exp(log z / 2^{kj})^{m 2^j} ≤ z^{m(1 + 4/2^k)}`;
* the main terms are within `e·E_r·W(z)` of `W(z)` (`p245e_fl_main`), and the choice of `k`, `m`
  (`p245e_fl_param`) makes `e·E_r ≤ exp{-αu(log u - log log 3u - log(κ/α) - 2)}` and the level at most
  `X^α log^{-C₀} X` (here `X` is large because `u ≥ u₀` and `z ≥ 2`);
* the remainder, at most `(2J + 1)` times the sum of `|R_d|` over that range, is bounded by `(R₁)` at
  `U' = U + κ₁ + 1`, with `J ≤ 3 log z + 1` and `W(z) ≥ c_W log^{-κ₁} z` (`p245e_fl_w`).

`(R₀)` is not needed: the weights never reach beyond the level of `(R₁)`.
-/

open Finset L2MinusVanishing

namespace P245eCore

private lemma geom_le (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (J : ℕ) :
    ∑ j ∈ Finset.range J, q ^ j ≤ 1 + 2 * q := by
  have e : ∀ n : ℕ, (1 - q) * ∑ j ∈ Finset.range n, q ^ j = 1 - q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have h : (1 - q) * ∑ j ∈ Finset.range J, q ^ j ≤ (1 - q) * (1 + 2 * q) := by
    rw [e J]
    have := pow_nonneg hq0 J
    nlinarith
  exact le_of_mul_le_mul_left h (by linarith)

private lemma D_bound (z : ℝ) (hz : 2 ≤ z) (k m J : ℕ) (hk : 2 ≤ k) :
    ∏ j ∈ Finset.range J, Real.exp (Real.log z / 2 ^ (k * j)) ^ (m * 2 ^ j) ≤
      Real.exp (m * (1 + 4 / 2 ^ k) * Real.log z) := by
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have h4 : (4 : ℝ) ≤ 2 ^ k := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at this; linarith
  set q : ℝ := 2 / 2 ^ k with hq
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ≤ 1 / 2 := by rw [hq, div_le_iff₀ (by positivity)]; linarith
  have e1 : ∏ j ∈ Finset.range J, Real.exp (Real.log z / 2 ^ (k * j)) ^ (m * 2 ^ j) =
      Real.exp (∑ j ∈ Finset.range J, (m : ℝ) * Real.log z * q ^ j) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hq, div_pow, pow_mul]
    push_cast
    field_simp
  rw [e1]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  have := geom_le q hq0 hq2 J
  have hm0 : (0 : ℝ) ≤ m * Real.log z := by positivity
  have e2 : (m : ℝ) * (1 + 4 / 2 ^ k) * Real.log z = (m * Real.log z) * (1 + 2 * q) := by
    rw [hq]; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left this hm0

private lemma rem_term (X z J Rs K' κ U' U κ₁ cW W L : ℝ) (hX0 : 0 < X) (hX : 1 ≤ Real.log X)
    (hzX : Real.log z ≤ Real.log X) (hlz : 0 < Real.log z) (hJ : J ≤ 3 * Real.log z + 1)
    (hJ0 : 0 ≤ J) (hRs0 : 0 ≤ Rs) (hRs : Rs ≤ K' * X / Real.log X ^ (κ + U'))
    (hU' : U' = U + κ₁ + 1) (hκ : 0 < κ) (hκ₁ : 0 ≤ κ₁) (hcW : 0 < cW)
    (hW : cW * Real.log z ^ (-κ₁) ≤ W) (hL : 1 ≤ L) :
    (2 * J + 1) * Rs ≤ (9 * |K'| / cW) * (X * W) * (L * Real.log X ^ (-U)) := by
  set y := Real.log X with hy
  have hy0 : 0 < y := by linarith
  have h1 : 2 * J + 1 ≤ 9 * y := by linarith
  have h2 : Rs ≤ |K'| * X / y ^ (κ + U') := by
    refine hRs.trans ?_
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hy0.le _)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hX0.le
  have h3 : (2 * J + 1) * Rs ≤ 9 * y * (|K'| * X / y ^ (κ + U')) := by
    apply mul_le_mul h1 h2 hRs0 (by positivity)
  have h4 : y / y ^ (κ + U') ≤ y ^ (-U) * y ^ (-κ₁) := by
    rw [← Real.rpow_add hy0]
    have e : y / y ^ (κ + U') = y ^ (1 - (κ + U')) := by
      rw [Real.rpow_sub hy0, Real.rpow_one]
    rw [e]
    apply Real.rpow_le_rpow_of_exponent_le hX
    rw [hU']; linarith
  have h5 : y ^ (-κ₁) ≤ Real.log z ^ (-κ₁) :=
    Real.rpow_le_rpow_of_nonpos hlz hzX (by linarith)
  have h6 : Real.log z ^ (-κ₁) ≤ W / cW := by
    rw [le_div_iff₀ hcW]; linarith
  have hW0 : 0 ≤ W := le_trans (mul_nonneg hcW.le (Real.rpow_nonneg hlz.le _)) hW
  have h7 : y / y ^ (κ + U') ≤ y ^ (-U) * (W / cW) := by
    refine h4.trans ?_
    exact mul_le_mul_of_nonneg_left (h5.trans h6) (Real.rpow_nonneg hy0.le _)
  have e8 : 9 * y * (|K'| * X / y ^ (κ + U')) = 9 * |K'| * X * (y / y ^ (κ + U')) := by ring
  rw [e8] at h3
  have hK0 : 0 ≤ 9 * |K'| * X := by positivity
  have h9 := mul_le_mul_of_nonneg_left h7 hK0
  have h10 : 9 * |K'| * X * (y ^ (-U) * (W / cW)) = (9 * |K'| / cW) * (X * W) * y ^ (-U) := by
    field_simp
  have h11 : (9 * |K'| / cW) * (X * W) * y ^ (-U) ≤ (9 * |K'| / cW) * (X * W) * (L * y ^ (-U)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := Real.rpow_nonneg hy0.le (-U)
    nlinarith
  linarith


private lemma big_y (C₀a α y : ℝ) (hC₀a : 0 < C₀a) (hα : 0 < α) (hYb : (64 * C₀a / α) ^ 2 + 1 ≤ y)
    (hyE : Real.exp 1 ≤ y) :
    2 * C₀a * Real.log y * (Real.log y + 1) < α * y := by
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyE
  have hly1 : 1 ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos 1) hyE; rwa [Real.log_exp] at this
  set ly := Real.log y with hly
  have hlyb : ly ≤ 4 * y ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hy0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [hly]; linarith
  have hq : y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) = Real.sqrt y := by
    rw [← Real.rpow_add hy0, Real.sqrt_eq_rpow]; norm_num
  have hs0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
  have hsY : 64 * C₀a / α < Real.sqrt y := by
    have h9 : (64 * C₀a / α) ^ 2 < y := by linarith
    have h10 := Real.sqrt_lt_sqrt (sq_nonneg _) h9
    rwa [Real.sqrt_sq (by positivity)] at h10
  have hl1 : ly * (ly + 1) ≤ 2 * (ly * ly) := by nlinarith
  have hl4 : ly * ly ≤ 16 * Real.sqrt y := by
    have h0 : 0 ≤ y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hy0.le _
    have := mul_le_mul hlyb hlyb (by linarith) (by positivity)
    nlinarith
  have hfin : 64 * C₀a * Real.sqrt y < α * y := by
    have h11 := mul_lt_mul_of_pos_left hsY hα
    have h12 : α * (64 * C₀a / α) = 64 * C₀a := by field_simp
    rw [h12] at h11
    have := mul_lt_mul_of_pos_right h11 hs0
    nlinarith
  have hc : 0 < 2 * C₀a := by positivity
  calc 2 * C₀a * ly * (ly + 1) = 2 * C₀a * (ly * (ly + 1)) := by ring
    _ ≤ 2 * C₀a * (2 * (ly * ly)) := mul_le_mul_of_nonneg_left hl1 hc.le
    _ ≤ 2 * C₀a * (2 * (16 * Real.sqrt y)) := by
        apply mul_le_mul_of_nonneg_left _ hc.le; linarith
    _ = 64 * C₀a * Real.sqrt y := by ring
    _ < α * y := hfin

private lemma level_exp (X z u α C₀' C₀a : ℝ) (m k : ℕ) (hlz : 0 < Real.log z)
    (hlz2 : Real.log 2 ≤ Real.log z) (hX0 : 0 < X) (hlX : 0 < Real.log X) (hu0 : 0 < u)
    (hu3 : 3 ≤ u) (hudef : u = Real.log X / Real.log z)
    (hlev : (m : ℝ) * (1 + 4 / 2 ^ k) ≤ α * u - α * u / (2 * Real.log u)) (hC0 : C₀' ≤ C₀a)
    (hbig : 2 * C₀a * Real.log (Real.log X) * (Real.log (Real.log X) + 1) < α * Real.log X)
    (hlly : 1 ≤ Real.log (Real.log X)) (hα : 0 < α) (hC₀a : 0 < C₀a) :
    (m : ℝ) * (1 + 4 / 2 ^ k) * Real.log z < Real.log (X ^ α * Real.log X ^ (-C₀')) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX_eq : Real.log X = u * Real.log z := by rw [hudef]; field_simp
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have h2 : (m : ℝ) * (1 + 4 / 2 ^ k) * Real.log z ≤
      α * Real.log X - α * Real.log X / (2 * Real.log u) := by
    have := mul_le_mul_of_nonneg_right hlev hlz.le
    have e : (α * u - α * u / (2 * Real.log u)) * Real.log z =
        α * Real.log X - α * Real.log X / (2 * Real.log u) := by
      rw [hlogX_eq]; field_simp
    linarith
  have hlu2 : Real.log u ≤ Real.log (Real.log X) + 1 := by
    have h3 : u ≤ Real.log X / Real.log 2 := by
      rw [hudef]; exact div_le_div_of_nonneg_left hlX.le hl2 hlz2
    have h4 := Real.log_le_log hu0 h3
    rw [Real.log_div hlX.ne' hl2.ne'] at h4
    have h5 : -1 ≤ Real.log (Real.log 2) := by
      have h6 : Real.exp (-1) ≤ Real.log 2 := by
        have h7 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
        rw [h7, inv_le_comm₀ (Real.exp_pos 1) hl2]
        have := Real.exp_one_gt_d9
        have := Real.log_two_gt_d9
        have h8 : (Real.log 2)⁻¹ < 1.45 := by
          rw [inv_lt_comm₀ hl2 (by norm_num)]; norm_num; linarith
        linarith
      have := Real.log_le_log (Real.exp_pos _) h6
      rwa [Real.log_exp] at this
    linarith
  have h3 : C₀' * Real.log (Real.log X) < α * Real.log X / (2 * Real.log u) := by
    rw [lt_div_iff₀ (by positivity)]
    have h4 : C₀' * Real.log (Real.log X) * (2 * Real.log u) ≤
        C₀a * Real.log (Real.log X) * (2 * (Real.log (Real.log X) + 1)) := by
      apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hC0 (by linarith)
    nlinarith
  have hlogD : Real.log (X ^ α * Real.log X ^ (-C₀')) =
      α * Real.log X - C₀' * Real.log (Real.log X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hX0, Real.log_rpow hlX]; ring
  rw [hlogD]; linarith

open Classical in
private lemma sieve_two_sided (κ A₁ A₂ c₁ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
    (hc₁ : c₁ = 2 * κ + A₂ / Real.log 2) (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X z : ℝ)
    (hX0 : 0 < X) (hz2 : 2 ≤ z) (hV : VanishesOff P ω) (hΩ1 : Omega1 ω A₁) (hΩ2 : Omega2 ω κ A₂)
    (k m : ℕ) (hk2 : 2 ≤ k) (hmeven : Even m) (hmpos : 0 < m)
    (hr : Real.exp 1 * (k * c₁) / m ≤ 1 / 2)
    (hEr1 : 4 * Real.exp (A₁ * (k * c₁)) * (Real.exp 1 * (k * c₁) / m) ^ m ≤ 1) :
    ∃ (J : ℕ) (D : ℝ), (J : ℝ) ≤ 3 * Real.log z + 1 ∧ 0 ≤ D ∧
      D ≤ Real.exp (m * (1 + 4 / 2 ^ k) * Real.log z) ∧
      |(siftedCount A P z : ℝ) - X * sieveW ω z| ≤
        Real.exp 1 * (4 * Real.exp (A₁ * (k * c₁)) * (Real.exp 1 * (k * c₁) / m) ^ m) *
            (X * sieveW ω z) +
          (2 * (J : ℝ) + 1) * ∑ d ∈ (Finset.range (⌊D⌋₊ + 1)).filter
            (fun d => Squarefree d ∧ SupportedOn P d), |sieveRem A ω X d| := by
  have hk0 : 0 < k := by omega
  obtain ⟨hb1, hb2, hb3, hb4⟩ :=
    L2MinusVanishing.p245e_fl_blocks κ A₁ A₂ hκ hA₁ hA₂ ω hΩ1 hΩ2 z hz2 k hk0
  set J : ℕ := ⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ / k + 1 with hJdef
  set T : Finset ℕ := (Finset.range ⌈z⌉₊).filter (fun p => p.Prime ∧ p ∈ P ∧ (p : ℝ) < z)
    with hTdef
  have hT : ∀ p : ℕ, p ∈ T ↔ p.Prime ∧ p ∈ P ∧ (p : ℝ) < z := by
    intro p
    rw [hTdef, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨Nat.lt_ceil.mpr h.2.2, h⟩
  have hJ : ∀ p ∈ T, ⌊Real.logb 2 (Real.log z / Real.log p)⌋₊ / k < J := fun p hp =>
    hb1 p ((hT p).mp hp).1 ((hT p).mp hp).2.2
  have hmm' : ∀ j, Even (m * 2 ^ j) ∧ 0 < m * 2 ^ j := fun j =>
    ⟨hmeven.mul_right _, Nat.mul_pos hmpos (pow_pos (by norm_num) j)⟩
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hBd1 : ∀ j : ℕ, 1 ≤ Real.exp (Real.log z / 2 ^ (k * j)) := fun j =>
    Real.one_le_exp (by positivity)
  have hpB : ∀ p ∈ T, (p : ℝ) ≤
      Real.exp (Real.log z / 2 ^ (k * (⌊Real.logb 2 (Real.log z / Real.log p)⌋₊ / k))) :=
    fun p hp => hb2 p ((hT p).mp hp).1 ((hT p).mp hp).2.2
  obtain ⟨hc1, hc2⟩ := L2MinusVanishing.p245e_fl_comb A P ω X z T
    (fun p => ⌊Real.logb 2 (Real.log z / Real.log p)⌋₊ / k) J (fun j => m * 2 ^ j)
    (fun j => Real.exp (Real.log z / 2 ^ (k * j))) hT hJ hmm' hBd1 hpB
  have hx : ∀ p : ℕ, p ∈ T → 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) ≤ 1 - 1 / A₁ :=
    fun p hp => hΩ1 p ((hT p).mp hp).1
  have hg : ∀ j, ∑ p ∈ T.filter (fun p : ℕ => ⌊Real.logb 2 (Real.log z / Real.log p)⌋₊ / k = j),
      ω p / p ≤ k * c₁ := by
    intro j
    rw [hc₁]
    apply hb3 j
    intro p hp
    rw [Finset.mem_filter] at hp
    exact ⟨((hT p).mp hp.1).1, ((hT p).mp hp.1).2.2, hp.2⟩
  have hkc : 0 ≤ (k : ℝ) * c₁ := by
    rw [hc₁]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  obtain ⟨hm1, hm2⟩ := L2MinusVanishing.p245e_fl_main T
    (fun p => ⌊Real.logb 2 (Real.log z / Real.log p)⌋₊ / k) J (fun p => ω p / p) A₁ (k * c₁) m
    hA₁ hx hJ hg ⟨hmeven, hmpos⟩ hkc hr hEr1
  have hWT : ∏ p ∈ T, (1 - ω p / p) = sieveW ω z := by
    unfold sieveW
    apply Finset.prod_subset
    · intro p hp
      have := (hT p).mp hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_ceil.mpr this.2.2, this.1, this.2.2⟩
    · intro p hp hpT
      rw [Finset.mem_filter] at hp
      have hpP : p ∉ P := fun h => hpT ((hT p).mpr ⟨hp.2.1, h, hp.2.2⟩)
      rw [hV p hp.2.1 hpP]; simp
  rw [hWT] at hm1 hm2
  refine ⟨J, ∏ j ∈ Finset.range J, Real.exp (Real.log z / 2 ^ (k * j)) ^ (m * 2 ^ j), hb4,
    Finset.prod_nonneg (fun j _ => pow_nonneg (Real.exp_pos _).le _), D_bound z hz2 k m J hk2, ?_⟩
  have hW0 : 0 ≤ sieveW ω z := by
    rw [← hWT]
    apply Finset.prod_nonneg; intro p hp
    have := hx p hp
    have : 0 ≤ 1 / A₁ := by positivity
    linarith
  set W : ℝ := sieveW ω z with hWdef
  have hXW : 0 ≤ X * W := mul_nonneg hX0.le hW0
  have hm1' := abs_le.mp hm1
  have hm2' := abs_le.mp hm2
  have k1 := mul_le_mul_of_nonneg_left hm1'.2 hX0.le
  have k1' := mul_le_mul_of_nonneg_left hm1'.1 hX0.le
  have k2 := mul_le_mul_of_nonneg_left hm2'.1 hX0.le
  set Rs := ∑ d ∈ (Finset.range (⌊∏ j ∈ Finset.range J,
      Real.exp (Real.log z / 2 ^ (k * j)) ^ (m * 2 ^ j)⌋₊ + 1)).filter
      (fun d => Squarefree d ∧ SupportedOn P d), |sieveRem A ω X d| with hRs
  have hRs0 : 0 ≤ Rs := Finset.sum_nonneg (fun d _ => abs_nonneg _)
  have hJ1 : Rs ≤ (2 * (J : ℝ) + 1) * Rs := by
    have : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    nlinarith
  rw [abs_le]; constructor <;> nlinarith

end P245eCore

open P245eCore in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_core (κ α A₁ A₂ A₀' U : ℝ) (C₀ K : ℝ → ℝ)
    (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA₀' : 1 ≤ A₀')
    (hU : 1 ≤ U) :
    ∃ u₀ C : ℝ, ∀ (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L : ℝ),
      1 < X → 1 ≤ L → VanishesOff P ω → Omega1 ω A₁ → Omega2 ω κ A₂ → CondR0 A P ω X L A₀' →
      (∀ U' : ℝ, 1 ≤ U' → 0 < C₀ U' ∧ CondR1 A P ω X κ α U' (C₀ U') (K U')) →
      ∀ z : ℝ, 2 ≤ z → z ≤ X → u₀ ≤ Real.log X / Real.log z →
        |(siftedCount A P z : ℝ) - X * sieveW ω z| ≤
          C * (X * sieveW ω z) *
            (Real.exp (-α * (Real.log X / Real.log z) *
                (Real.log (Real.log X / Real.log z) -
                  Real.log (Real.log (3 * (Real.log X / Real.log z))) - Real.log (κ / α) - 2)) +
              L * Real.log X ^ (-U)) := by
  classical
  obtain ⟨Kw, κ₁, cW, hκ₁, hcW, hWall⟩ := L2MinusVanishing.p245e_fl_w κ A₁ A₂ hκ hA₁ hA₂
  set U' : ℝ := U + κ₁ + 1 with hU'
  have hU'1 : 1 ≤ U' := by rw [hU']; linarith
  set C₀a : ℝ := |C₀ U'| + 1 with hC₀adef
  have hC₀a0 : 0 < C₀a := by rw [hC₀adef]; positivity
  set c₁ : ℝ := 2 * κ + A₂ / Real.log 2 with hc₁
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hc₁1 : 1 ≤ c₁ := by
    rw [hc₁]
    have : 1 ≤ A₂ / Real.log 2 := by rw [le_div_iff₀ hl2]; nlinarith
    linarith
  obtain ⟨u₁, hu₁3, hpar⟩ := L2MinusVanishing.p245e_fl_param κ α A₁ c₁ hκ hα hα1 hA₁ hc₁1
  set Y₀ : ℝ := max (Real.exp 1) ((64 * C₀a / α) ^ 2 + 1) with hY₀
  refine ⟨max u₁ (Y₀ / Real.log 2 + 1), 1 + 9 * |K U'| / cW, ?_⟩
  intro A P ω X L hX hL hV hΩ1 hΩ2 _ hR1 z hz2 hzX hu
  set u : ℝ := Real.log X / Real.log z with hudef
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos hX
  have hlzX : Real.log z ≤ Real.log X := Real.log_le_log (by linarith) hzX
  have hlz2 : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz2
  have huu₁ : u₁ ≤ u := le_trans (le_max_left _ _) hu
  have huY : Y₀ / Real.log 2 + 1 ≤ u := le_trans (le_max_right _ _) hu
  have hu3 : 3 ≤ u := le_trans hu₁3 huu₁
  have hu0 : 0 < u := by linarith
  have hlogX_eq : Real.log X = u * Real.log z := by rw [hudef]; field_simp
  -- X is large
  have hyY : Y₀ ≤ Real.log X := by
    rw [hlogX_eq]
    have h1 : Y₀ ≤ u * Real.log 2 := by
      have := (div_le_iff₀ hl2).mp (by linarith : Y₀ / Real.log 2 ≤ u); linarith
    have h2 : u * Real.log 2 ≤ u * Real.log z := mul_le_mul_of_nonneg_left hlz2 hu0.le
    linarith
  have hyE : Real.exp 1 ≤ Real.log X := le_trans (le_max_left _ _) hyY
  have hy1 : 1 ≤ Real.log X := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hlly : 1 ≤ Real.log (Real.log X) := by
    have := Real.log_le_log (Real.exp_pos 1) hyE; rwa [Real.log_exp] at this
  -- the parameters
  obtain ⟨k, m, hk2, hmeven, hmpos, hlev, hr, hE, hE1⟩ := hpar u huu₁
  have hEr1 : 4 * Real.exp (A₁ * (k * c₁)) * (Real.exp 1 * (k * c₁) / m) ^ m ≤ 1 := by
    have h1 := hE.trans hE1
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have h0 : 0 ≤ 4 * Real.exp (A₁ * (k * c₁)) * (Real.exp 1 * (k * c₁) / m) ^ m := by positivity
    nlinarith
  obtain ⟨J, D, hJb, hD0, hDb, hmainb⟩ := sieve_two_sided κ A₁ A₂ c₁ hκ hA₁ hA₂ hc₁ A P ω X z hX0 hz2 hV
    hΩ1 hΩ2 k m hk2 hmeven hmpos hr hEr1
  -- the level
  obtain ⟨hC₀pos, hR1'⟩ := hR1 U' hU'1
  have hC0 : C₀ U' ≤ C₀a := by rw [hC₀adef]; have := le_abs_self (C₀ U'); linarith
  have hYb : (64 * C₀a / α) ^ 2 + 1 ≤ Real.log X := le_trans (le_max_right _ _) hyY
  have hbig := big_y C₀a α (Real.log X) hC₀a0 hα hYb hyE
  have hlev' := level_exp X z u α (C₀ U') C₀a m k hlz hlz2 hX0 hlX hu0 hu3 hudef hlev hC0 hbig hlly
    hα hC₀a0
  have hDlev0 : 0 < X ^ α * Real.log X ^ (-C₀ U') := by positivity
  have hD : D < X ^ α * Real.log X ^ (-C₀ U') := by
    calc D ≤ Real.exp (m * (1 + 4 / 2 ^ k) * Real.log z) := hDb
      _ < Real.exp (Real.log (X ^ α * Real.log X ^ (-C₀ U'))) := Real.exp_lt_exp.mpr hlev'
      _ = X ^ α * Real.log X ^ (-C₀ U') := Real.exp_log hDlev0
  -- the remainder
  set Rs : ℝ := ∑ d ∈ (Finset.range (⌊D⌋₊ + 1)).filter (fun d => Squarefree d ∧ SupportedOn P d),
    |sieveRem A ω X d| with hRsdef
  have hRs0 : 0 ≤ Rs := Finset.sum_nonneg (fun d _ => abs_nonneg _)
  have hRs : Rs ≤ K U' * X / Real.log X ^ (κ + U') := by
    refine le_trans ?_ hR1'
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd ⊢
      have hdD : (d : ℝ) ≤ D := by
        have h1 : d ≤ ⌊D⌋₊ := by omega
        exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le hD0)
      have hdl : (d : ℝ) < X ^ α * Real.log X ^ (-C₀ U') := lt_of_le_of_lt hdD hD
      exact ⟨Nat.lt_ceil.mpr hdl, hdl, hd.2⟩
    · intro d _ _; exact abs_nonneg _
  have hrem := rem_term X z (J : ℝ) Rs (K U') κ U' U κ₁ cW (sieveW ω z) L hX0 hy1 hlzX hlz hJb
    (Nat.cast_nonneg _) hRs0 hRs hU' hκ hκ₁ hcW ((hWall ω hΩ1 hΩ2).2 z hz2) hL
  -- assembling
  set W : ℝ := sieveW ω z with hWdef
  set E : ℝ := Real.exp (-α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2))
    with hEdef
  set Er : ℝ := 4 * Real.exp (A₁ * (k * c₁)) * (Real.exp 1 * (k * c₁) / m) ^ m with hErdef
  set ℓU : ℝ := Real.log X ^ (-U) with hℓU
  have hW0 : 0 ≤ W :=
    le_trans (mul_nonneg hcW.le (Real.rpow_nonneg hlz.le _)) ((hWall ω hΩ1 hΩ2).2 z hz2)
  have hXW : 0 ≤ X * W := mul_nonneg hX0.le hW0
  have k3 : Real.exp 1 * Er * (X * W) ≤ E * (X * W) := mul_le_mul_of_nonneg_right hE hXW
  have hℓ0 : 0 ≤ ℓU := Real.rpow_nonneg hlX.le _
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have p1 : 0 ≤ (X * W) * (L * ℓU) := mul_nonneg hXW (mul_nonneg (by linarith) hℓ0)
  have p2 : 0 ≤ (9 * |K U'| / cW) * (X * W) * E := by positivity
  have e : (1 + 9 * |K U'| / cW) * (X * W) * (E + L * ℓU) =
      E * (X * W) + (9 * |K U'| / cW) * (X * W) * (L * ℓU) + (X * W) * (L * ℓU) +
        (9 * |K U'| / cW) * (X * W) * E := by ring
  rw [e]
  linarith
