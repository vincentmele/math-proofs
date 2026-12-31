/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246v_prop_6_1`, Prove2Me theorem bcd320bb-e74e-5f02-99b3-82c080cce52b
  https://prove2.me/theorems/bcd320bb-e74e-5f02-99b3-82c080cce52b
Submission 2366cc05-37f3-4945-8a43-f1538fea9b54 by vincentmele,
  submitted 2026-12-29 21:39 UTC, accepted 2026-12-29 21:41 UTC.
Statement by vincentmele, published 2026-12-29 21:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:41 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_prop_6_1`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246v_core

/-!
Proposition 6.1 of the source (Larsen's Proposition 2 at the scale of the primes) from its abstract form
`p246v_core`, with `γ = 8`, `T = t = y^w` and `D₀ = (y/(2^ℓ log^{10} y))^w`.

For `y` large: every `d ∈ 𝒟` is a product of `w` primes in `[y/(2^ℓ log^{10} y), y]`, so `D₀ ≤ d ≤ t`, and
`φ(d) ≥ d/2` because `w ≤ y^{1/6}` is small against the primes; `t = x^{δ-4ι} ≤ √x`; the prime factors are at most
`y ≤ w^8 ≤ (log x)^8`; and `x^{6δ} ≤ D₀ x` because `2^ℓ log^{10} y ≤ y^ι` and `6δ - 1 ≤ (δ - 4ι)(1 - ι)`, which is
where `δ ≤ 1/5 - ι` enters.
-/

open LarsenShiftedCarmichael Finset Filter Real

namespace PaProp

private lemma prod_bounds (d : ℕ) (hd : Squarefree d) (a b : ℝ) (ha : 0 ≤ a)
    (hp : ∀ p ∈ d.primeFactors, a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b) :
    a ^ d.primeFactors.card ≤ d ∧ (d : ℝ) ≤ b ^ d.primeFactors.card := by
  have h : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  rw [h]
  constructor
  · rw [← Finset.prod_const]; exact Finset.prod_le_prod (fun _ _ => ha) (fun p hp' => (hp p hp').1)
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) (fun p hp' => (hp p hp').2)

private lemma two_totient (d : ℕ) (hd : Squarefree d) (m : ℝ) (hm : 1 ≤ m) (hp : ∀ p ∈ d.primeFactors, m ≤ (p : ℝ))
    (hw : 2 * (d.primeFactors.card : ℝ) ≤ m) : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
  have h1 := Nat.totient_mul_prod_primeFactors d
  rw [hprod] at h1
  have hφ : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) ((Nat.mul_comm d (Nat.totient d)).trans h1)
  have hφr : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    rw [hφ, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp' => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp').one_lt.le, Nat.cast_one]
  have hdr : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod, hprod]
  have hm0 : 0 < m := by linarith
  have hlow : (1 - 1 / m) ^ d.primeFactors.card * (d : ℝ) ≤ (Nat.totient d : ℝ) := by
    rw [hφr, hdr, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p hp' => ?_) (fun p hp' => ?_)
    · have := hp p hp'
      have h1m : 0 ≤ 1 - 1 / m := by rw [sub_nonneg, div_le_one hm0]; exact hm
      positivity
    · have := hp p hp'
      have hp0 : (0 : ℝ) < p := by linarith
      rw [sub_mul, one_mul, one_div_mul_eq_div, sub_le_sub_iff_left, le_div_iff₀ hm0, one_mul]
      exact this
  have hbern : 1 - (d.primeFactors.card : ℝ) / m ≤ (1 - 1 / m) ^ d.primeFactors.card := by
    have h2 : (0 : ℝ) ≤ 2 + (-(1 / m)) := by
      have : 1 / m ≤ 1 := by rw [div_le_one hm0]; exact hm
      linarith
    have := one_add_le_pow_of_two_add_nonneg h2 d.primeFactors.card
    rw [← sub_eq_add_neg] at this
    calc 1 - (d.primeFactors.card : ℝ) / m = 1 + (d.primeFactors.card : ℝ) * (-(1 / m)) := by ring
      _ ≤ (1 + -(1 / m)) ^ d.primeFactors.card := one_add_le_pow_of_two_add_nonneg h2 _
      _ = (1 - 1 / m) ^ d.primeFactors.card := by ring
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (d.primeFactors.card : ℝ) / m := by
    have : (d.primeFactors.card : ℝ) / m ≤ 1 / 2 := by rw [div_le_iff₀ hm0]; linarith
    linarith
  have hd0r : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

end PaProp

set_option maxHeartbeats 1000000 in
open PaProp in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_prop_6_1 (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (δ : ℝ) (hδ : 4 * ι < δ)
    (hδ' : δ ≤ 1 / 5 - ι) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (A : ℕ) (hA : 7 ≤ A)
    (c : ℝ) (hc : 0 < c) (s : ℕ → ℕ)
    (hs : ∀ X : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log X))) (Real.sqrt X) X (s X)
        (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log X)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (ℓ N w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ → t = y ^ w → x = t ^ (1 / (δ - 4 * ι)) →
      ℓ ≤ 6 → Squarefree N →
      (∀ p ∈ N.primeFactors, y / (2 ^ ℓ * Real.log y ^ 10) ≤ (p : ℝ) ∧ (p : ℝ) ≤ y) →
      2 * w < N.primeFactors.card →
      (Nat.gcd (s ⌊t * x⌋₊) N : ℝ) < (s ⌊t * x⌋₊ : ℝ) / Real.log x ^ (2 * A) →
      ((((Nat.divisors N).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
          ¬ (∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q <
            x / Real.log x ^ A)).card : ℝ) ≤
        ε * (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) := by
  have hδ0 : 0 < δ := by linarith
  have hκ : 0 < δ - 4 * ι := by linarith
  have hκ5 : δ - 4 * ι ≤ 1 / 5 := by linarith
  obtain ⟨x₀, hx₀⟩ := LarsenShiftedCarmichael.p246v_core A hA 8 (by norm_num) δ hδ0 (by linarith) c hc s hs ε hε
  -- the large-`y` conditions
  have ev_log (k : ℕ) (C r : ℝ) (hr : 0 < r) : ∀ᶠ y in atTop, C * Real.log y ^ k ≤ y ^ r := by
    have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).bound (show (0 : ℝ) < 1 / (|C| + 1) by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with y hy hy1
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hy1) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hy
    have h1 : C * Real.log y ^ k ≤ (|C| + 1) * Real.log y ^ k :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (pow_nonneg (Real.log_nonneg hy1) k)
    have h2 := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ |C| + 1)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h2
    linarith
  have ev1 := ev_log 10 192 1 one_pos
  have ev2 := ev_log 10 64 ι hι
  have ev3 := ev_log 10 128 (5 / 6) (by norm_num)
  have ev4 : ∀ᶠ y in atTop, (2 : ℝ) ≤ y ^ ((1 : ℝ) / 50) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 50)).eventually (eventually_ge_atTop 2)
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (ev1.and (ev2.and (ev3.and (ev4.and
    ((eventually_ge_atTop x₀).and (eventually_ge_atTop (Real.exp 1)))))))
  refine ⟨max y₀ 3, fun y hy ℓ N w t x hwdef htdef hxdef hℓ hN hp hω hgcd => ?_⟩
  obtain ⟨h1, h2, h3, h4, hyx₀, hye⟩ := hy₀ y (le_of_max_le_left hy)
  have hy3 : 3 ≤ y := le_of_max_le_right hy
  have hy0 : 0 < y := by linarith
  have hly : 1 ≤ Real.log y := by rw [Real.le_log_iff_exp_le hy0]; exact hye
  set e := 1 / 6 - 2 * ι + ι * ρ with he
  have he1 : 1 / 8 + 1 / 50 ≤ e := by
    have : 0 ≤ ι * ρ := mul_nonneg hι.le hρ
    rw [he]; linarith
  have he2 : e ≤ 1 / 6 := by
    have : ι * ρ ≤ ι := by nlinarith
    rw [he]; linarith
  -- `w`
  have hye1 : 1 ≤ y ^ e := Real.one_le_rpow (by linarith) (by linarith)
  have hw1 : 1 ≤ w := by rw [hwdef]; exact Nat.le_floor (by exact_mod_cast hye1)
  have hwle : (w : ℝ) ≤ y ^ ((1 : ℝ) / 6) := by
    rw [hwdef]
    exact (Nat.floor_le (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) he2)
  have hwge : y ^ ((1 : ℝ) / 8) ≤ w := by
    have hlt : y ^ e < (w : ℝ) + 1 := by rw [hwdef]; exact Nat.lt_floor_add_one _
    have hsplit : y ^ ((1 : ℝ) / 8) * y ^ ((1 : ℝ) / 50) ≤ y ^ e := by
      rw [← Real.rpow_add hy0]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) he1
    have h8 : 1 ≤ y ^ ((1 : ℝ) / 8) := Real.one_le_rpow (by linarith) (by norm_num)
    have h9 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hy0.le ((1 : ℝ) / 8))
    linarith only [h9, hsplit, hlt, h8]
  -- `t` and `x`
  have ht1 : y ≤ t := by
    rw [htdef]
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ w := pow_le_pow_right₀ (by linarith) hw1
  have ht0 : 0 < t := by linarith
  have hinvκ : 5 ≤ 1 / (δ - 4 * ι) := by rw [le_div_iff₀ hκ]; linarith
  have htx : t ≤ x := by
    rw [hxdef]
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ (1 / (δ - 4 * ι)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxt : x ^ (δ - 4 * ι) = t := by
    rw [hxdef, ← Real.rpow_mul ht0.le, div_mul_cancel₀ (1 : ℝ) hκ.ne', Real.rpow_one]
  have hlogx : Real.log x = (1 / (δ - 4 * ι)) * (w * Real.log y) := by
    rw [hxdef, Real.log_rpow ht0, htdef, Real.log_pow]
  have hlogxw : (w : ℝ) ≤ Real.log x := by
    rw [hlogx]
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have h1' : (w : ℝ) ≤ w * Real.log y := le_mul_of_one_le_right hw0 hly
    have h2' := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 / (δ - 4 * ι))
      (by positivity : (0 : ℝ) ≤ w * Real.log y)
    linarith only [h1', h2']
  -- `T = t ≤ √x`
  have hT : t ≤ Real.sqrt x := by
    rw [← hxt, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  -- the prime factors
  set b := (2 : ℝ) ^ ℓ * Real.log y ^ 10 with hb
  have hb1 : 1 ≤ b := by
    rw [hb]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hly)
  have hb64 : b ≤ 64 * Real.log y ^ 10 := by
    have h26 : (2 : ℝ) ^ ℓ ≤ 64 := (pow_le_pow_right₀ (by norm_num) hℓ).trans (by norm_num)
    rw [hb]; exact mul_le_mul_of_nonneg_right h26 (by positivity)
  have hb0 : 0 < b := by linarith
  have hyb3 : 3 ≤ y / b := by
    rw [le_div_iff₀ hb0]
    rw [Real.rpow_one] at h1
    linarith
  have hyb_w : 2 * (w : ℝ) ≤ y / b := by
    rw [le_div_iff₀ hb0]
    have h5 : 128 * Real.log y ^ 10 * y ^ ((1 : ℝ) / 6) ≤ y := by
      have := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hy0.le ((1 : ℝ) / 6))
      rwa [← Real.rpow_add hy0, show (5 / 6 : ℝ) + 1 / 6 = 1 by norm_num, Real.rpow_one] at this
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have h6' : 2 * (w : ℝ) * b ≤ 2 * y ^ ((1 : ℝ) / 6) * (64 * Real.log y ^ 10) :=
      mul_le_mul (by linarith) hb64 hb0.le (by positivity)
    linarith only [h6', h5]
  have hpN : ∀ p ∈ N.primeFactors, 3 ≤ p ∧ (p : ℝ) ≤ Real.log x ^ (8 : ℝ) := by
    intro p hp'
    obtain ⟨hlo, hhi⟩ := hp p hp'
    refine ⟨by exact_mod_cast (hyb3.trans hlo), ?_⟩
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hy8 : y ≤ (w : ℝ) ^ 8 := by
      have := pow_le_pow_left₀ (Real.rpow_nonneg hy0.le _) hwge 8
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, show (1 : ℝ) / 8 * ((8 : ℕ) : ℝ) = 1 by norm_num,
        Real.rpow_one] at this
    exact hhi.trans (hy8.trans (pow_le_pow_left₀ (Nat.cast_nonneg w) hlogxw 8))
  -- `D₀`
  set D₀ := (y / b) ^ w with hD₀def
  have hD₀1 : 1 ≤ D₀ := one_le_pow₀ (by linarith)
  have hdprop : ∀ d ∈ (Nat.divisors N).filter (fun d => d.primeFactors.card = w),
      D₀ ≤ (d : ℝ) ∧ (d : ℝ) ≤ t ∧ (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    have hdsq : Squarefree d := hN.squarefree_of_dvd hd.1.1
    have hpd : ∀ p ∈ d.primeFactors, y / b ≤ (p : ℝ) ∧ (p : ℝ) ≤ y := fun p hp' =>
      hp p (Nat.primeFactors_mono hd.1.1 hN.ne_zero hp')
    obtain ⟨hlo, hhi⟩ := prod_bounds d hdsq (y / b) y (by linarith) hpd
    rw [hd.2] at hlo hhi
    refine ⟨hlo, by rw [htdef]; exact hhi, ?_⟩
    refine two_totient d hdsq (y / b) (by linarith) (fun p hp' => (hpd p hp').1) ?_
    rw [hd.2]; exact hyb_w
  -- `x^{6δ} ≤ D₀ x`
  have hQD : x ^ (6 * δ) ≤ D₀ * x := by
    have hD₀0 : 0 < D₀ := by linarith
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hx0, Real.log_mul hD₀0.ne' hx0.ne',
      hD₀def, Real.log_pow, Real.log_div hy0.ne' hb0.ne']
    have hlb : Real.log b ≤ ι * Real.log y := by
      have := Real.log_le_log hb0 (hb64.trans h2)
      rwa [Real.log_rpow hy0] at this
    have hwly : 0 ≤ (w : ℝ) * Real.log y := by positivity
    have hkey : (6 * δ - 1) * (1 / (δ - 4 * ι)) ≤ 1 - ι := by
      rw [mul_one_div, div_le_iff₀ hκ]
      have e : (1 - ι) * (δ - 4 * ι) = δ - 4 * ι - ι * δ + 4 * ι ^ 2 := by ring
      rw [e]
      have h1' : ι * δ ≤ ι := mul_le_of_le_one_right hι.le (by linarith)
      have h2' : 0 ≤ ι ^ 2 := sq_nonneg ι
      linarith only [h1', h2', hδ']
    rw [hlogx]
    have h6 : (6 * δ - 1) * (1 / (δ - 4 * ι) * (w * Real.log y)) ≤ (1 - ι) * (w * Real.log y) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hkey hwly
    have h7 : (1 - ι) * (w * Real.log y) ≤ (w : ℝ) * (Real.log y - Real.log b) := by
      have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
      have h8 := mul_le_mul_of_nonneg_left hlb hw0
      have e1 : (1 - ι) * (w * Real.log y) = w * Real.log y - w * (ι * Real.log y) := by ring
      have e2 : (w : ℝ) * (Real.log y - Real.log b) = w * Real.log y - w * Real.log b := by ring
      rw [e1, e2]; linarith only [h8]
    linarith only [h6, h7]
  exact hx₀ x (hyx₀.trans (ht1.trans htx)) t D₀ N w hN hpN hω hD₀1 hT hQD hdprop hgcd
