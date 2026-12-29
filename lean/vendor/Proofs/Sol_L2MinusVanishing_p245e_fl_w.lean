/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_fl_w`, Prove2Me theorem 247c7867-7d33-59be-955c-cd574b75e91f
  https://prove2.me/theorems/247c7867-7d33-59be-955c-cd574b75e91f
Submission 4b6b18e4-7dfb-4b9e-bcab-9929bc1d7ac6 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC.
Statement by vincentmele, published 2026-12-27 01:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_w`;
  15 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245EW

/-- local factor -/
private noncomputable def F (ω : ℕ → ℝ) (p : ℕ) : ℝ := if p.Prime then 1 - ω p / p else 1

private lemma W_eq (ω : ℕ → ℝ) (z : ℝ) : sieveW ω z = ∏ p ∈ Finset.range ⌈z⌉₊, F ω p := by
  classical
  unfold sieveW F
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2, Nat.lt_ceil.1 h1⟩

/-- the sum of `ω p / p` over primes in `[a, b)` -/
private noncomputable def bsum (ω : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ p ∈ Finset.Ico a b, if p.Prime then ω p / p else 0

private lemma one_sub_ge {x A₁ : ℝ} (hA₁ : 1 ≤ A₁) (h0 : 0 ≤ x) (h1 : x ≤ 1 - 1 / A₁) :
    Real.exp (-(A₁ * x)) ≤ 1 - x := by
  have hA0 : 0 < A₁ := by linarith
  have hx1 : 1 / A₁ ≤ 1 - x := by linarith
  have hpos : 0 < 1 - x := lt_of_lt_of_le (by positivity) hx1
  have hinv : 1 / (1 - x) ≤ A₁ := by
    rw [div_le_iff₀ hpos]
    have := (div_le_iff₀ hA0).1 hx1
    nlinarith
  have hexp : 1 + x / (1 - x) ≤ Real.exp (x / (1 - x)) := Real.add_one_le_exp _ |>.trans' (by linarith)
  have e1 : 1 + x / (1 - x) = 1 / (1 - x) := by field_simp; ring
  have h2 : x / (1 - x) ≤ A₁ * x := by
    rw [div_le_iff₀ hpos]
    have : 1 ≤ A₁ * (1 - x) := by rw [div_le_iff₀ hpos] at hinv; linarith
    nlinarith
  have h3 : Real.exp (-(A₁ * x)) ≤ Real.exp (-(x / (1 - x))) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
    rw [Real.exp_neg]
    have : 1 / (1 - x) ≤ Real.exp (x / (1 - x)) := by rw [← e1]; exact hexp
    calc (Real.exp (x / (1 - x)))⁻¹ ≤ (1 / (1 - x))⁻¹ := inv_anti₀ (by positivity) this
      _ = 1 - x := by rw [one_div, inv_inv]
  linarith

private lemma prod_ge_exp (ω : ℕ → ℝ) (A₁ : ℝ) (hA₁ : 1 ≤ A₁) (hΩ : Omega1 ω A₁) (a b : ℕ) :
    Real.exp (-(A₁ * bsum ω a b)) ≤ ∏ p ∈ Finset.Ico a b, F ω p := by
  unfold bsum
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro p _
  unfold F
  split_ifs with hp
  · exact one_sub_ge hA₁ (hΩ p hp).1 (hΩ p hp).2
  · simp

private lemma bsum_nonneg (ω : ℕ → ℝ) (A₁ : ℝ) (hΩ : Omega1 ω A₁) (a b : ℕ) : 0 ≤ bsum ω a b := by
  unfold bsum
  apply Finset.sum_nonneg
  intro p _
  split_ifs with hp
  · exact (hΩ p hp).1
  · exact le_rfl

private lemma bsum_mono (ω : ℕ → ℝ) (A₁ : ℝ) (hΩ : Omega1 ω A₁) (a : ℕ) {b b' : ℕ} (h : b ≤ b') :
    bsum ω a b ≤ bsum ω a b' := by
  unfold bsum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_Ico] at hp ⊢
    exact ⟨hp.1, by omega⟩
  · intro p _ _
    split_ifs with hp
    · exact (hΩ p hp).1
    · exact le_rfl

private lemma bsum_add (ω : ℕ → ℝ) {a m b : ℕ} (h1 : a ≤ m) (h2 : m ≤ b) :
    bsum ω a b = bsum ω a m + bsum ω m b := by
  unfold bsum
  rw [Finset.sum_Ico_consecutive _ h1 h2]

private lemma prod_split (ω : ℕ → ℝ) {a m b : ℕ} (h1 : a ≤ m) (h2 : m ≤ b) :
    ∏ p ∈ Finset.range b, F ω p = (∏ p ∈ Finset.range m, F ω p) * ∏ p ∈ Finset.Ico m b, F ω p := by
  rw [Finset.prod_range_mul_prod_Ico _ h2]

private lemma block_sum (ω : ℕ → ℝ) (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₂ : 1 ≤ A₂) (hΩ1 : Omega1 ω A₁)
    (hΩ2 : Omega2 ω κ A₂) (a : ℕ) (ha : 2 ≤ a) :
    bsum ω a (a ^ 2) ≤ κ + A₂ / Real.log 2 := by
  classical
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz : (a : ℝ) ≤ ((a ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
  have h := hΩ2 (a : ℝ) ((a ^ 2 : ℕ) : ℝ) ha' hz
  have hset : (Finset.range ⌈((a ^ 2 : ℕ) : ℝ)⌉₊).filter
      (fun p : ℕ => p.Prime ∧ (a : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < ((a ^ 2 : ℕ) : ℝ)) =
      (Finset.Ico a (a ^ 2)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.ceil_natCast]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨by exact_mod_cast h3, h1⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, h3, by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [hset] at h
  have hlog : Real.log (((a ^ 2 : ℕ) : ℝ) / a) = Real.log a := by
    push_cast
    congr 1
    field_simp
  rw [hlog] at h
  have hbs : bsum ω a (a ^ 2) = ∑ p ∈ (Finset.Ico a (a ^ 2)).filter Nat.Prime, ω p / p := by
    unfold bsum
    rw [Finset.sum_filter]
  rw [hbs]
  have hterm : ∀ p ∈ (Finset.Ico a (a ^ 2)).filter Nat.Prime,
      ω p / p ≤ (ω p * Real.log p / p) / Real.log a := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp
    have hω := (hΩ1 p hp.2).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hlp : Real.log a ≤ Real.log p := Real.log_le_log (by linarith) (by exact_mod_cast hp.1.1)
    rw [le_div_iff₀ hla]
    have : ω p * Real.log p / p = (ω p / p) * Real.log p := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hlp hω
  calc ∑ p ∈ (Finset.Ico a (a ^ 2)).filter Nat.Prime, ω p / p
      ≤ ∑ p ∈ (Finset.Ico a (a ^ 2)).filter Nat.Prime, (ω p * Real.log p / p) / Real.log a :=
        Finset.sum_le_sum hterm
    _ = (∑ p ∈ (Finset.Ico a (a ^ 2)).filter Nat.Prime, ω p * Real.log p / p) / Real.log a := by
        rw [Finset.sum_div]
    _ ≤ (κ * Real.log a + A₂) / Real.log a := div_le_div_of_nonneg_right h hla.le
    _ = κ + A₂ / Real.log a := by field_simp
    _ ≤ κ + A₂ / Real.log 2 := by
        have : A₂ / Real.log a ≤ A₂ / Real.log 2 :=
          div_le_div_of_nonneg_left (by linarith) hl2 (Real.log_le_log (by norm_num) ha')
        linarith

private lemma bsum_iter (ω : ℕ → ℝ) (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₂ : 1 ≤ A₂) (hΩ1 : Omega1 ω A₁)
    (hΩ2 : Omega2 ω κ A₂) (a : ℕ) (ha : 2 ≤ a) (n : ℕ) :
    bsum ω a (a ^ (2 ^ n)) ≤ n * (κ + A₂ / Real.log 2) := by
  induction n with
  | zero => simp [bsum]
  | succ n ih =>
    have h1 : a ≤ a ^ (2 ^ n) := by
      calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ (2 ^ n) := Nat.pow_le_pow_right (by omega) (Nat.one_le_two_pow)
    have h2 : a ^ (2 ^ n) ≤ a ^ (2 ^ (n + 1)) := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [bsum_add ω h1 h2]
    have hb := block_sum ω κ A₁ A₂ hκ hA₂ hΩ1 hΩ2 (a ^ (2 ^ n)) (le_trans ha h1)
    have e : (a ^ (2 ^ n)) ^ 2 = a ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]
    rw [e] at hb
    push_cast
    linarith

private lemma F_pos (ω : ℕ → ℝ) (A₁ : ℝ) (hA₁ : 1 ≤ A₁) (hΩ : Omega1 ω A₁) (p : ℕ) : 0 < F ω p := by
  unfold F
  split_ifs with hp
  · have := (hΩ p hp).2
    have : 0 < 1 / A₁ := by positivity
    linarith
  · exact one_pos

private lemma W_pos (ω : ℕ → ℝ) (A₁ : ℝ) (hA₁ : 1 ≤ A₁) (hΩ : Omega1 ω A₁) (z : ℝ) : 0 < sieveW ω z := by
  rw [W_eq]
  exact Finset.prod_pos fun p _ => F_pos ω A₁ hA₁ hΩ p

private lemma W_ratio (ω : ℕ → ℝ) (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
    (hΩ1 : Omega1 ω A₁) (hΩ2 : Omega2 ω κ A₂) (b : ℕ) (z' z : ℝ) (hz' : 2 ≤ z') (hzz : z' ≤ z)
    (hzb : z ≤ z' ^ b) :
    sieveW ω z' ≤ Real.exp (A₁ * (b * (κ + A₂ / Real.log 2))) * sieveW ω z := by
  set a := ⌈z'⌉₊ with ha
  have ha2 : 2 ≤ a := by
    have := Nat.le_ceil z'
    exact_mod_cast hz'.trans this
  have haz : z' ≤ (a : ℝ) := Nat.le_ceil z'
  set N := ⌈z⌉₊ with hN
  have haN : a ≤ N := Nat.ceil_mono hzz
  have hNa : N ≤ a ^ (2 ^ b) := by
    have h1 : z ≤ ((a ^ b : ℕ) : ℝ) := by
      push_cast
      calc z ≤ z' ^ b := hzb
        _ ≤ (a : ℝ) ^ b := pow_le_pow_left₀ (by linarith) haz b
    have h2 : N ≤ a ^ b := Nat.ceil_le.2 h1
    exact h2.trans (Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self).le)
  have hbs : bsum ω a N ≤ b * (κ + A₂ / Real.log 2) := by
    calc bsum ω a N ≤ bsum ω a (a ^ (2 ^ b)) := bsum_mono ω A₁ hΩ1 a hNa
      _ ≤ b * (κ + A₂ / Real.log 2) := bsum_iter ω κ A₁ A₂ hκ hA₂ hΩ1 hΩ2 a ha2 b
  have hprod := prod_ge_exp ω A₁ hA₁ hΩ1 a N
  have hsplit := prod_split ω (Nat.zero_le a) haN
  rw [W_eq, W_eq, hsplit]
  have hWpos : 0 ≤ ∏ p ∈ Finset.range a, F ω p :=
    (Finset.prod_pos fun p _ => F_pos ω A₁ hA₁ hΩ1 p).le
  have hexp : Real.exp (-(A₁ * (b * (κ + A₂ / Real.log 2)))) ≤ ∏ p ∈ Finset.Ico a N, F ω p := by
    refine le_trans ?_ hprod
    apply Real.exp_le_exp.2
    have : A₁ * bsum ω a N ≤ A₁ * (b * (κ + A₂ / Real.log 2)) := mul_le_mul_of_nonneg_left hbs (by linarith)
    linarith
  have hE : 0 < Real.exp (A₁ * (b * (κ + A₂ / Real.log 2))) := Real.exp_pos _
  calc ∏ p ∈ Finset.range a, F ω p = Real.exp (A₁ * (b * (κ + A₂ / Real.log 2))) *
        (Real.exp (-(A₁ * (b * (κ + A₂ / Real.log 2)))) * ∏ p ∈ Finset.range a, F ω p) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (A₁ * (b * (κ + A₂ / Real.log 2))) *
        ((∏ p ∈ Finset.Ico a N, F ω p) * ∏ p ∈ Finset.range a, F ω p) := by
        apply mul_le_mul_of_nonneg_left _ hE.le
        exact mul_le_mul_of_nonneg_right hexp hWpos
    _ = Real.exp (A₁ * (b * (κ + A₂ / Real.log 2))) *
        ((∏ p ∈ Finset.range a, F ω p) * ∏ p ∈ Finset.Ico a N, F ω p) := by ring

private lemma W_lower (ω : ℕ → ℝ) (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
    (hΩ1 : Omega1 ω A₁) (hΩ2 : Omega2 ω κ A₂) (z : ℝ) (hz : 2 ≤ z) :
    Real.exp (-(A₁ * (κ + A₂ / Real.log 2))) *
        Real.log 2 ^ (A₁ * (κ + A₂ / Real.log 2) / Real.log 2) *
        Real.log z ^ (-(A₁ * (κ + A₂ / Real.log 2) / Real.log 2)) ≤ sieveW ω z := by
  set B₀ := κ + A₂ / Real.log 2 with hB₀
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hB0 : 0 < B₀ := by positivity
  set N := ⌈z⌉₊ with hN
  have h2N : 2 ≤ N := by
    have := Nat.le_ceil z
    exact_mod_cast hz.trans this
  set l2 := Real.logb 2 z with hl2def
  have hl2one : 1 ≤ l2 := by
    rw [hl2def, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hz
  set l := Real.logb 2 l2 with hldef
  have hl0 : 0 ≤ l := Real.logb_nonneg (by norm_num) hl2one
  set n := ⌈l⌉₊ with hn
  have hnl : (n : ℝ) < l + 1 := Nat.ceil_lt_add_one hl0
  have h2n : l2 ≤ (2 : ℝ) ^ n := by
    have h1 : l ≤ n := Nat.le_ceil l
    calc l2 = (2 : ℝ) ^ l := by rw [hldef, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = (2 : ℝ) ^ n := Real.rpow_natCast 2 n
  have hNn : N ≤ 2 ^ (2 ^ n) := by
    have : z ≤ (((2 ^ (2 ^ n) : ℕ)) : ℝ) := by
      calc z = (2 : ℝ) ^ l2 := by rw [hl2def, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
        _ ≤ (2 : ℝ) ^ (((2 ^ n : ℕ)) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact h2n)
        _ = (((2 ^ (2 ^ n) : ℕ)) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    exact Nat.ceil_le.2 this
  have hbs : bsum ω 2 N ≤ n * B₀ :=
    (bsum_mono ω A₁ hΩ1 2 hNn).trans (bsum_iter ω κ A₁ A₂ hκ hA₂ hΩ1 hΩ2 2 le_rfl n)
  have hprod := prod_ge_exp ω A₁ hA₁ hΩ1 2 N
  have hsplit := prod_split ω (Nat.zero_le 2) h2N
  have h2prod : ∏ p ∈ Finset.range 2, F ω p = 1 := by
    simp [Finset.prod_range_succ, F, Nat.not_prime_zero, Nat.not_prime_one]
  rw [W_eq, hsplit, h2prod, one_mul]
  have hlogl2 : Real.log l2 = Real.log (Real.log z) - Real.log (Real.log 2) := by
    rw [hl2def, Real.logb, Real.log_div hlz.ne' hl2.ne']
  have hlexp : l = (Real.log (Real.log z) - Real.log (Real.log 2)) / Real.log 2 := by
    rw [hldef, Real.logb, hlogl2]
  have hid : Real.exp (-(A₁ * B₀)) * Real.log 2 ^ (A₁ * B₀ / Real.log 2) *
      Real.log z ^ (-(A₁ * B₀ / Real.log 2)) = Real.exp (-(A₁ * (B₀ * (l + 1)))) := by
    rw [Real.rpow_def_of_pos hl2, Real.rpow_def_of_pos hlz, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hlexp]
    field_simp
    ring
  calc Real.exp (-(A₁ * B₀)) * Real.log 2 ^ (A₁ * B₀ / Real.log 2) *
        Real.log z ^ (-(A₁ * B₀ / Real.log 2)) = Real.exp (-(A₁ * (B₀ * (l + 1)))) := hid
    _ ≤ Real.exp (-(A₁ * bsum ω 2 N)) := by
        apply Real.exp_le_exp.2
        have h1 : bsum ω 2 N ≤ B₀ * (l + 1) := by
          calc bsum ω 2 N ≤ n * B₀ := hbs
            _ ≤ (l + 1) * B₀ := mul_le_mul_of_nonneg_right hnl.le hB0.le
            _ = B₀ * (l + 1) := by ring
        have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ A₁)
        linarith
    _ ≤ ∏ p ∈ Finset.Ico 2 N, F ω p := hprod

end P245EW

open P245EW in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_w (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) :
    ∃ (K : ℕ → ℝ) (κ₁ cW : ℝ), 0 ≤ κ₁ ∧ 0 < cW ∧ ∀ ω : ℕ → ℝ, Omega1 ω A₁ → Omega2 ω κ A₂ →
      (∀ (b : ℕ) (z' z : ℝ), 2 ≤ z' → z' ≤ z → z ≤ z' ^ b → sieveW ω z' ≤ K b * sieveW ω z) ∧
      (∀ z : ℝ, 2 ≤ z → cW * Real.log z ^ (-κ₁) ≤ sieveW ω z) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun b => Real.exp (A₁ * (b * (κ + A₂ / Real.log 2))),
    A₁ * (κ + A₂ / Real.log 2) / Real.log 2,
    Real.exp (-(A₁ * (κ + A₂ / Real.log 2))) * Real.log 2 ^ (A₁ * (κ + A₂ / Real.log 2) / Real.log 2),
    by positivity, by positivity, ?_⟩
  intro ω hΩ1 hΩ2
  refine ⟨fun b z' z hz' hzz hzb => W_ratio ω κ A₁ A₂ hκ hA₁ hA₂ hΩ1 hΩ2 b z' z hz' hzz hzb, ?_⟩
  intro z hz
  rw [mul_assoc]
  have := W_lower ω κ A₁ A₂ hκ hA₁ hA₂ hΩ1 hΩ2 z hz
  rw [mul_assoc] at this
  exact this
