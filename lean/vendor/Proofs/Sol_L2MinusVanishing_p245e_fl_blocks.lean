/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_fl_blocks`, Prove2Me theorem efe6035b-f37a-5612-9133-6a350a53a878
  https://prove2.me/theorems/efe6035b-f37a-5612-9133-6a350a53a878
Submission 1296a104-ba48-4eb4-8ac6-4202d02fdaba by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC.
Statement by vincentmele, published 2026-12-27 01:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_blocks`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

/-!
# Dyadic blocks of sifting primes (child `p245e_fl_blocks`)

For a prime `p < z` let `ℓ(p) = ⌊log₂ (log z / log p)⌋`, so that `log z / 2^{ℓ+1} < log p ≤ log z / 2^ℓ`,
and put `p` into block `ℓ(p) / k`. Then: the block index is below `J = ⌊log₂(log z / log 2)⌋ / k + 1`; a prime
of block `j` is at most `exp(log z / 2^{kj})`; each dyadic level carries `∑ ω(p)/p ≤ 2κ + A₂/log 2` by `(Ω₂)`
(on `[w, v)` with `w = max(2, e^a)`, `v = e^{2a} + 1`, `a = log z / 2^{ℓ+1}`, using `log(v/w) ≤ 2 log w`), so a
block, made of `k` levels, carries at most `k(2κ + A₂/log 2)`; and `J ≤ 3 log z + 1`.
-/

open Finset L2MinusVanishing

namespace P245eBlocks

private lemma lvl_bounds (y : ℝ) (hy : 1 ≤ y) :
    (2 : ℝ) ^ (⌊Real.logb 2 y⌋₊) ≤ y ∧ y < (2 : ℝ) ^ (⌊Real.logb 2 y⌋₊ + 1) := by
  have hy0 : 0 < y := by linarith
  have hl0 : 0 ≤ Real.logb 2 y := Real.logb_nonneg (by norm_num) hy
  have h1 : (⌊Real.logb 2 y⌋₊ : ℝ) ≤ Real.logb 2 y := Nat.floor_le hl0
  have h2 : Real.logb 2 y < (⌊Real.logb 2 y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have e : (2 : ℝ) ^ (Real.logb 2 y) = y := Real.rpow_logb (by norm_num) (by norm_num) hy0
  constructor
  · rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ ((⌊Real.logb 2 y⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 y) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = y := e
  · rw [← Real.rpow_natCast]
    calc y = (2 : ℝ) ^ (Real.logb 2 y) := e.symm
      _ < (2 : ℝ) ^ (((⌊Real.logb 2 y⌋₊ + 1 : ℕ)) : ℝ) := by
          apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
          push_cast; exact h2

/-- For a prime `p < z`, its dyadic level `n` satisfies `log z / 2^{n+1} < log p ≤ log z / 2^n`. -/
private lemma prime_lvl (z : ℝ) (p : ℕ) (hp : p.Prime) (hpz : (p : ℝ) < z) :
    Real.log z / 2 ^ (⌊Real.logb 2 (Real.log z / Real.log p)⌋₊ + 1) < Real.log p ∧
      Real.log p ≤ Real.log z / 2 ^ (⌊Real.logb 2 (Real.log z / Real.log p)⌋₊) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlp : 0 < Real.log p := Real.log_pos (by linarith)
  have hlpz : Real.log p < Real.log z := Real.log_lt_log (by linarith) hpz
  have hy : 1 ≤ Real.log z / Real.log p := by rw [le_div_iff₀ hlp]; linarith
  obtain ⟨h1, h2⟩ := lvl_bounds _ hy
  set n := ⌊Real.logb 2 (Real.log z / Real.log p)⌋₊
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hlp] at h2; linarith
  · rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hlp] at h1; linarith

private lemma level_sum (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₂ : 1 ≤ A₂) (ω : ℕ → ℝ) (hΩ1 : Omega1 ω A₁)
    (hΩ2 : Omega2 ω κ A₂) (z : ℝ) (hz : 2 ≤ z) (n : ℕ) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ (p : ℝ) < z ∧ ⌊Real.logb 2 (Real.log z / Real.log p)⌋₊ = n) :
    ∑ p ∈ Q, ω p / p ≤ 2 * κ + A₂ / Real.log 2 := by
  classical
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  set a : ℝ := Real.log z / 2 ^ (n + 1) with ha
  have ha0 : 0 < a := by positivity
  set w : ℝ := max 2 (Real.exp a) with hw
  set v : ℝ := Real.exp (2 * a) + 1 with hv
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw2 : 2 ≤ w := le_max_left _ _
  have hwe : Real.exp a ≤ w := le_max_right _ _
  have hlw2 : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw2
  have hlwa : a ≤ Real.log w := by
    have := Real.log_le_log (Real.exp_pos a) hwe; rwa [Real.log_exp] at this
  have hlw0 : 0 < Real.log w := lt_of_lt_of_le hl2 hlw2
  have he2a : 1 ≤ Real.exp (2 * a) := Real.one_le_exp (by linarith)
  have hwv : w ≤ v := by
    apply max_le
    · linarith
    · have : Real.exp a ≤ Real.exp (2 * a) := Real.exp_le_exp.mpr (by linarith)
      linarith
  have hlv : Real.log v ≤ Real.log 2 + 2 * a := by
    have h1 : v ≤ 2 * Real.exp (2 * a) := by rw [hv]; linarith
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
  have hΩ := hΩ2 w v hw2 hwv
  set Big := (Finset.range ⌈v⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < v)
  have hω0 : ∀ p : ℕ, p.Prime → 0 ≤ ω p := by
    intro p hp
    have h := (hΩ1 p hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rwa [le_div_iff₀ hp0, zero_mul] at h
  -- every prime of Q lies in [w, v)
  have hsub : Q ⊆ Big := by
    intro p hp
    obtain ⟨hpr, hpz, hpn⟩ := hQ p hp
    have hl := prime_lvl z p hpr hpz
    rw [hpn] at hl
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hpe : Real.exp (Real.log p) = p := Real.exp_log hp0
    have hlo : a < Real.log p := hl.1
    have hhi : Real.log p ≤ 2 * a := by
      have : Real.log z / 2 ^ n = 2 * a := by rw [ha, pow_succ]; field_simp
      linarith [hl.2]
    have hwp : w ≤ p := by
      apply max_le
      · exact_mod_cast hpr.two_le
      · rw [← hpe]; exact Real.exp_le_exp.mpr hlo.le
    have hpv : (p : ℝ) < v := by
      rw [← hpe]
      have := Real.exp_le_exp.mpr hhi
      linarith
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_ceil.mpr hpv, hpr, hwp, hpv⟩
  have hstep : ∑ p ∈ Q, ω p / p ≤ (∑ p ∈ Big, ω p * Real.log p / p) / Real.log w := by
    rw [le_div_iff₀ hlw0, Finset.sum_mul]
    calc ∑ p ∈ Q, ω p / p * Real.log w ≤ ∑ p ∈ Q, ω p * Real.log p / p := by
          apply Finset.sum_le_sum; intro p hp
          obtain ⟨hpr, _, _⟩ := hQ p hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
          have hlp : Real.log w ≤ Real.log p := by
            have := (Finset.mem_filter.mp (hsub hp)).2.2.1
            exact Real.log_le_log (by linarith) this
          have : 0 ≤ ω p / p := div_nonneg (hω0 p hpr) hp0.le
          calc ω p / p * Real.log w ≤ ω p / p * Real.log p := mul_le_mul_of_nonneg_left hlp this
            _ = ω p * Real.log p / p := by ring
      _ ≤ ∑ p ∈ Big, ω p * Real.log p / p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p hp _
          have hpr := (Finset.mem_filter.mp hp).2.1
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
          have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
          exact div_nonneg (mul_nonneg (hω0 p hpr) hlp) hp0.le
  have hvw : Real.log (v / w) ≤ 2 * Real.log w := by
    rw [Real.log_div (by linarith) (by linarith)]
    linarith
  refine hstep.trans ?_
  rw [div_le_iff₀ hlw0]
  have h1 : κ * Real.log (v / w) ≤ 2 * κ * Real.log w := by nlinarith
  have h2 : A₂ ≤ A₂ / Real.log 2 * Real.log w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    nlinarith
  nlinarith [hΩ]

end P245eBlocks

open P245eBlocks in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_blocks (κ A₁ A₂ : ℝ) (hκ : 0 < κ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (ω : ℕ → ℝ)
    (hΩ1 : Omega1 ω A₁) (hΩ2 : Omega2 ω κ A₂) (z : ℝ) (hz : 2 ≤ z) (k : ℕ) (hk : 0 < k) :
    let ℓ : ℕ → ℕ := fun p => ⌊Real.logb 2 (Real.log z / Real.log p)⌋₊
    (∀ p : ℕ, p.Prime → (p : ℝ) < z →
      ℓ p / k < ⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ / k + 1) ∧
    (∀ p : ℕ, p.Prime → (p : ℝ) < z → (p : ℝ) ≤ Real.exp (Real.log z / 2 ^ (k * (ℓ p / k)))) ∧
    (∀ (j : ℕ) (Q : Finset ℕ), (∀ p ∈ Q, p.Prime ∧ (p : ℝ) < z ∧ ℓ p / k = j) →
      ∑ p ∈ Q, ω p / p ≤ k * (2 * κ + A₂ / Real.log 2)) ∧
    (((⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ / k + 1 : ℕ) : ℝ) ≤ 3 * Real.log z + 1) := by
  intro ℓ
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hpz
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hlp : 0 < Real.log p := Real.log_pos (by linarith)
    have hle : ℓ p ≤ ⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ := by
      apply Nat.floor_mono
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact div_le_div_of_nonneg_left hlz.le hl2 (Real.log_le_log (by norm_num) hp2)
    have := Nat.div_le_div_right (c := k) hle
    omega
  · intro p hp hpz
    have hl := (prime_lvl z p hp hpz).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hkl : k * (ℓ p / k) ≤ ℓ p := Nat.mul_div_le (ℓ p) k
    have h2 : Real.log z / 2 ^ (ℓ p) ≤ Real.log z / 2 ^ (k * (ℓ p / k)) := by
      apply div_le_div_of_nonneg_left hlz.le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) hkl
    have h3 : Real.log p ≤ Real.log z / 2 ^ (k * (ℓ p / k)) := le_trans hl h2
    calc (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp0).symm
      _ ≤ Real.exp (Real.log z / 2 ^ (k * (ℓ p / k))) := Real.exp_le_exp.mpr h3
  · intro j Q hQ
    classical
    have hmaps : ∀ p ∈ Q, ℓ p - j * k ∈ Finset.range k := by
      intro p hp
      obtain ⟨_, _, hj⟩ := hQ p hp
      rw [Finset.mem_range]
      have h1 : ℓ p / k * k ≤ ℓ p := Nat.div_mul_le_self _ _
      have h2 : ℓ p < (ℓ p / k + 1) * k := by
        have := Nat.lt_mul_div_succ (ℓ p) hk
        linarith [mul_comm k (ℓ p / k + 1)]
      rw [hj] at h1 h2
      have : (j + 1) * k = j * k + k := by ring
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ i ∈ Finset.range k, ∑ p ∈ Q with ℓ p - j * k = i, ω p / p
        ≤ ∑ i ∈ Finset.range k, (2 * κ + A₂ / Real.log 2) := by
          apply Finset.sum_le_sum; intro i _
          apply level_sum κ A₁ A₂ hκ hA₂ ω hΩ1 hΩ2 z hz (j * k + i)
          intro p hp
          rw [Finset.mem_filter] at hp
          obtain ⟨hpr, hpz, hj⟩ := hQ p hp.1
          refine ⟨hpr, hpz, ?_⟩
          have h1 : ℓ p / k * k ≤ ℓ p := Nat.div_mul_le_self _ _
          rw [hj] at h1
          have := hp.2
          show ℓ p = j * k + i
          omega
      _ = k * (2 * κ + A₂ / Real.log 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have hy : 1 ≤ Real.log z / Real.log 2 := by
      rw [le_div_iff₀ hl2, one_mul]; exact Real.log_le_log (by norm_num) hz
    have hl0 : 0 ≤ Real.logb 2 (Real.log z / Real.log 2) := Real.logb_nonneg (by norm_num) hy
    have h1 : (((⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ / k + 1 : ℕ)) : ℝ) ≤
        (⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ : ℝ) + 1 := by
      push_cast
      have : ⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ / k ≤ ⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ :=
        Nat.div_le_self _ _
      have := (Nat.cast_le (α := ℝ)).mpr this
      linarith
    have h2 : (⌊Real.logb 2 (Real.log z / Real.log 2)⌋₊ : ℝ) ≤ Real.logb 2 (Real.log z / Real.log 2) :=
      Nat.floor_le hl0
    have h3 : Real.logb 2 (Real.log z / Real.log 2) ≤ 3 * Real.log z := by
      rw [Real.logb, div_le_iff₀ hl2]
      have h4 : Real.log (Real.log z / Real.log 2) ≤ Real.log z / Real.log 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h5 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have h6 : Real.log z / Real.log 2 ≤ 3 * Real.log z * Real.log 2 := by
        rw [div_le_iff₀ hl2]
        have h7 : 1 / 3 ≤ Real.log 2 * Real.log 2 := by nlinarith
        have h8 := mul_le_mul_of_nonneg_left h7 hlz.le
        nlinarith
      linarith
    linarith
