/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.divisor_bound`, Prove2Me theorem 78a33fcd-7e8b-577a-8460-592a03fbc2be
  https://prove2.me/theorems/78a33fcd-7e8b-577a-8460-592a03fbc2be
Submission 80de4827-a298-4e23-97e3-6df31a263dfa by vincentmele,
  submitted 2026-12-22 21:33 UTC, accepted 2026-12-22 21:34 UTC.
Statement by vincentmele, published 2026-12-22 20:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 21:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_divisor_bound`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186_div_key (n : ℕ) (hn : 3 ≤ n) (y : ℝ) (hy : 1 < y) :
    Real.log (n.divisors.card : ℝ) ≤
      Real.log (3 * Real.log n) * y + Real.log 2 / Real.log y * Real.log n := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  have hly : 0 < Real.log y := Real.log_pos hy
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0]; push_cast; rfl
  have hlogsum : Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization n]
    rfl
  have hpos : ∀ p ∈ n.primeFactors, (0 : ℝ) < (n.factorization p : ℝ) + 1 := by
    intro p _; positivity
  rw [hcard, Real.log_prod (fun p hp => (hpos p hp).ne')]
  -- termwise bound
  have hterm : ∀ p ∈ n.primeFactors,
      Real.log ((n.factorization p : ℝ) + 1) ≤
        (if (p : ℝ) ≤ y then Real.log (3 * Real.log n) else 0) +
          Real.log 2 / Real.log y * ((n.factorization p : ℝ) * Real.log p) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    set e := n.factorization p with he
    have hpe : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hpe' : p ^ e ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpe
    have h2e : (2 : ℝ) ^ e ≤ n := by
      calc (2 : ℝ) ^ e ≤ (p : ℝ) ^ e := pow_le_pow_left₀ (by norm_num) hp2 e
        _ ≤ n := by exact_mod_cast hpe'
    have helog : (e : ℝ) * Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2e
    have hcl : 0 ≤ Real.log 2 / Real.log y * ((e : ℝ) * Real.log p) := by
      have : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      positivity
    split_ifs with hpy
    · have he2 : (e : ℝ) + 1 ≤ 3 * Real.log n := by nlinarith
      have : Real.log ((e : ℝ) + 1) ≤ Real.log (3 * Real.log n) :=
        Real.log_le_log (by positivity) he2
      linarith
    · push Not at hpy
      have hlp : Real.log y ≤ Real.log p := Real.log_le_log (by linarith) hpy.le
      have h1 : (e : ℝ) + 1 ≤ 2 ^ e := by
        have := Nat.lt_two_pow_self (n := e)
        have h : e + 1 ≤ 2 ^ e := this
        exact_mod_cast h
      have h2 : Real.log ((e : ℝ) + 1) ≤ e * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) h1
      have h3 : (e : ℝ) * Real.log 2 ≤
          Real.log 2 / Real.log y * ((e : ℝ) * Real.log p) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hly]
        have : 0 ≤ (e : ℝ) * Real.log 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hlp this]
      linarith
  calc _ ≤ ∑ p ∈ n.primeFactors, ((if (p : ℝ) ≤ y then Real.log (3 * Real.log n) else 0) +
          Real.log 2 / Real.log y * ((n.factorization p : ℝ) * Real.log p)) :=
        Finset.sum_le_sum hterm
    _ = Real.log (3 * Real.log n) * ((n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) +
          Real.log 2 / Real.log y * Real.log n := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hlogsum, Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
        have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y) ⊆ Finset.Icc 1 ⌊y⌋₊ := by
          intro p hp
          rw [Finset.mem_filter] at hp
          have := (Nat.prime_of_mem_primeFactors hp.1).one_lt
          rw [Finset.mem_Icc]
          exact ⟨this.le, Nat.le_floor hp.2⟩
        have hc : ((n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) ≤ y := by
          calc ((n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ)
              ≤ ((Finset.Icc 1 ⌊y⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
            _ = (⌊y⌋₊ : ℝ) := by simp
            _ ≤ y := Nat.floor_le (by linarith)
        have h3 : 0 ≤ Real.log (3 * Real.log n) :=
          Real.log_nonneg (by linarith)
        have := mul_le_mul_of_nonneg_left hc h3
        linarith

private theorem p186_divisor_bound_main :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      (n.divisors.card : ℝ) ≤ Real.exp (C * Real.log n / Real.log (Real.log n)) := by
  refine ⟨26, fun n hn => ?_⟩
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  set L := Real.log n with hLdef
  set u := Real.sqrt (Real.sqrt L) with hu
  have hs : 1 < Real.sqrt L := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hL
  have hu1 : 1 < u := by
    rw [hu, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hs
  have hu2 : u ^ 2 = Real.sqrt L := Real.sq_sqrt (by linarith)
  have hu4 : u ^ 4 = L := by
    have : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [this, hu2, Real.sq_sqrt (by linarith)]
  have hv : 0 < Real.log u := Real.log_pos hu1
  have hvu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogL : Real.log L = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]; norm_num
  have hlogy : Real.log (u ^ 2) = 2 * Real.log u := by
    rw [Real.log_pow]; norm_num
  have hy : 1 < u ^ 2 := by nlinarith
  have key := p186_div_key n hn (u ^ 2) hy
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hl3 : Real.log 3 ≤ 2 := by
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have h3L : Real.log (3 * L) ≤ 6 * u := by
    rw [Real.log_mul (by norm_num) (by linarith), hlogL]
    nlinarith
  have h3L0 : 0 ≤ Real.log (3 * L) := Real.log_nonneg (by linarith)
  have hmain : Real.log (n.divisors.card : ℝ) ≤ 26 * L / Real.log L := by
    refine key.trans ?_
    rw [hlogy, hlogL]
    have hLu : L = u ^ 4 := hu4.symm
    have e1 : Real.log (3 * L) * u ^ 2 ≤ 6 * u ^ 3 := by
      calc Real.log (3 * L) * u ^ 2 ≤ (6 * u) * u ^ 2 :=
            mul_le_mul_of_nonneg_right h3L (by positivity)
        _ = 6 * u ^ 3 := by ring
    have e2 : 6 * u ^ 3 ≤ 6 * u ^ 4 / Real.log u := by
      rw [le_div_iff₀ hv]
      nlinarith [pow_pos (show (0 : ℝ) < u by linarith) 3]
    have e3 : Real.log 2 / (2 * Real.log u) * L ≤ u ^ 4 / (2 * Real.log u) := by
      rw [div_mul_eq_mul_div, ← hLu]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [pow_pos (show (0 : ℝ) < u by linarith) 4]
    have e4 : 26 * L / (4 * Real.log u) = 6 * u ^ 4 / Real.log u + u ^ 4 / (2 * Real.log u) := by
      rw [hLu]; field_simp; ring
    calc _ ≤ 6 * u ^ 3 + u ^ 4 / (2 * Real.log u) := by linarith
      _ ≤ _ := by rw [e4]; linarith
  have hpos : (0 : ℝ) < (n.divisors.card : ℝ) := by
    have : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, by simp; omega⟩
    exact_mod_cast this
  calc (n.divisors.card : ℝ) = Real.exp (Real.log (n.divisors.card : ℝ)) :=
        (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr hmain

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_divisor_bound : ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      (n.divisors.card : ℝ) ≤ Real.exp (C * Real.log n / Real.log (Real.log n)) :=
  ABCarmichael.p186_divisor_bound_main
