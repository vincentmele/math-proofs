/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244j_theta_upper`, Prove2Me theorem 63497858-5d96-5a1e-a9f3-ff8e6d37b57b
  https://prove2.me/theorems/63497858-5d96-5a1e-a9f3-ff8e6d37b57b
Submission 92166bc0-34cb-4a94-933c-6652eb338942 by vincentmele,
  submitted 2026-12-27 13:28 UTC, accepted 2026-12-27 13:31 UTC.
Statement by vincentmele, published 2026-12-27 13:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:31 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244j_theta_upper`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

open Real Finset

/-- One dyadic block `(y/2^(J+1), y/2^J]` of the weighted prime sum. -/
private lemma p244jtu_block (y lam : ℝ) (hy : 2 ≤ y) (hl : 0 ≤ lam) (J : ℕ) :
    ∑ p ∈ Ioc ⌊y / 2 ^ (J + 1)⌋₊ ⌊y / 2 ^ J⌋₊,
        (if p.Prime then Real.log p / p * Real.exp (lam * Real.log p / Real.log y) else 0) ≤
      2 * Real.log 4 * Real.exp lam * Real.exp (-(lam * Real.log 2 / Real.log y)) ^ J := by
  set a : ℝ := y / 2 ^ (J + 1) with ha
  set b : ℝ := y / 2 ^ J with hb
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  have h2J : (0 : ℝ) < 2 ^ J := by positivity
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hab : b = 2 * a := by rw [ha, hb, pow_succ]; field_simp
  have hlogb : Real.log b = Real.log y - J * Real.log 2 := by
    rw [hb, Real.log_div (by linarith) h2J.ne', Real.log_pow]
  have hexpb : Real.exp (lam * Real.log b / Real.log y) =
      Real.exp lam * Real.exp (-(lam * Real.log 2 / Real.log y)) ^ J := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, hlogb]
    congr 1
    field_simp
    ring
  -- pointwise bound
  have hpt : ∀ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
      (if p.Prime then Real.log p / p * Real.exp (lam * Real.log p / Real.log y) else 0) ≤
        (if p.Prime then Real.log p else 0) * (Real.exp lam *
          Real.exp (-(lam * Real.log 2 / Real.log y)) ^ J / a) := by
    intro p hp
    rw [mem_Ioc] at hp
    have hpa : a < (p : ℝ) := (Nat.floor_lt ha0.le).1 hp.1
    have hpb : (p : ℝ) ≤ b := (Nat.le_floor_iff hb0.le).1 hp.2
    have hp0 : (0 : ℝ) < p := lt_trans ha0 hpa
    split_ifs with hpr
    · have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have h1 : Real.exp (lam * Real.log p / Real.log y) ≤ Real.exp (lam * Real.log b / Real.log y) := by
        apply Real.exp_le_exp.2
        apply div_le_div_of_nonneg_right _ hL.le
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hpb) hl
      rw [← hexpb]
      have h2 : Real.log p / p ≤ Real.log p / a := div_le_div_of_nonneg_left hlogp ha0 hpa.le
      calc Real.log p / p * Real.exp (lam * Real.log p / Real.log y)
          ≤ Real.log p / a * Real.exp (lam * Real.log b / Real.log y) :=
            mul_le_mul h2 h1 (Real.exp_pos _).le (div_nonneg hlogp ha0.le)
        _ = Real.log p * (Real.exp (lam * Real.log b / Real.log y) / a) := by ring
    · simp
  calc ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,
        (if p.Prime then Real.log p / p * Real.exp (lam * Real.log p / Real.log y) else 0)
      ≤ ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (if p.Prime then Real.log p else 0) * (Real.exp lam *
          Real.exp (-(lam * Real.log 2 / Real.log y)) ^ J / a) := sum_le_sum hpt
    _ = (∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (if p.Prime then Real.log p else 0)) * (Real.exp lam *
          Real.exp (-(lam * Real.log 2 / Real.log y)) ^ J / a) := by rw [sum_mul]
    _ ≤ (Real.log 4 * b) * (Real.exp lam *
          Real.exp (-(lam * Real.log 2 / Real.log y)) ^ J / a) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (if p.Prime then Real.log p else 0))
            ≤ ∑ p ∈ Ioc 0 ⌊b⌋₊, (if p.Prime then Real.log p else 0) := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro p hp
                rw [mem_Ioc] at hp ⊢
                exact ⟨lt_of_le_of_lt (Nat.zero_le _) hp.1, hp.2⟩
              · intro p _ _
                split_ifs with hpr
                · exact Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
                · exact le_rfl
          _ = Chebyshev.theta b := by
              rw [Chebyshev.theta, sum_filter]
          _ ≤ Real.log 4 * b := Chebyshev.theta_le_log4_mul_x hb0.le
    _ = 2 * Real.log 4 * Real.exp lam * Real.exp (-(lam * Real.log 2 / Real.log y)) ^ J := by
        rw [hab]; field_simp

/-- The sum over `(y/2^J, y]` is at most the first `J` block bounds. -/
private lemma p244jtu_tele (y lam : ℝ) (hy : 2 ≤ y) (hl : 0 ≤ lam) (J : ℕ) :
    ∑ p ∈ Ioc ⌊y / 2 ^ J⌋₊ ⌊y⌋₊,
        (if p.Prime then Real.log p / p * Real.exp (lam * Real.log p / Real.log y) else 0) ≤
      2 * Real.log 4 * Real.exp lam *
        ∑ j ∈ range J, Real.exp (-(lam * Real.log 2 / Real.log y)) ^ j := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : ⌊y / 2 ^ (J + 1)⌋₊ ≤ ⌊y / 2 ^ J⌋₊ := by
      apply Nat.floor_le_floor
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ J)
    have h2 : ⌊y / 2 ^ J⌋₊ ≤ ⌊y⌋₊ := by
      apply Nat.floor_le_floor
      exact div_le_self (by linarith) (one_le_pow₀ (by norm_num))
    rw [← sum_Ioc_consecutive _ h1 h2, sum_range_succ]
    have := p244jtu_block y lam hy hl J
    nlinarith [ih, this]

private lemma p244jtu_main (y lam : ℝ) (hy : 2 ≤ y) (hl1 : 1 ≤ lam) (hl2 : lam ≤ Real.log y) :
    ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime,
        Real.log p / p * Real.exp (lam * Real.log p / Real.log y) ≤
      8 * Real.exp lam * Real.log y / lam := by
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  set r : ℝ := Real.exp (-(lam * Real.log 2 / Real.log y)) with hr
  set c : ℝ := lam * Real.log 2 / Real.log y with hc
  have hc0 : 0 < c := by rw [hc]; have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one hL]
    have : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    nlinarith
  -- choose J with y / 2^J < 1
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, y < 2 ^ J := pow_unbounded_of_one_lt y (by norm_num)
  have hfl : ⌊y / 2 ^ J⌋₊ = 0 := by
    apply Nat.floor_eq_zero.2
    rw [div_lt_one (by positivity)]; exact hJ
  have hsum := p244jtu_tele y lam hy (by linarith) J
  rw [hfl] at hsum
  have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hgeom : ∑ j ∈ range J, r ^ j ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 J]) (by linarith)
  have hexpc : 1 + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
  have hr_le : r ≤ 1 / (1 + c) := by
    rw [hr, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) hexpc
  have h1r : c / 2 ≤ 1 - r := by
    have : 1 / (1 + c) ≤ 1 - c / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hinv : 1 / (1 - r) ≤ 2 / c := by
    rw [div_le_div_iff₀ (by linarith) hc0]; linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [sum_filter]
  calc ∑ p ∈ Ioc 0 ⌊y⌋₊,
        (if p.Prime then Real.log p / p * Real.exp (lam * Real.log p / Real.log y) else 0)
      ≤ 2 * Real.log 4 * Real.exp lam * ∑ j ∈ range J, r ^ j := hsum
    _ ≤ 2 * Real.log 4 * Real.exp lam * (2 / c) := by
        apply mul_le_mul_of_nonneg_left (hgeom.trans hinv); positivity
    _ = 8 * Real.exp lam * Real.log y / lam := by
        rw [hc, hlog4]; field_simp; ring

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244j_theta_upper (y lam : ℝ) (hy : 2 ≤ y) (hl1 : 1 ≤ lam) (hl2 : lam ≤ Real.log y) :
    ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime,
        Real.log p / p * Real.exp (lam * Real.log p / Real.log y) ≤
      8 * Real.exp lam * Real.log y / lam :=
  p244jtu_main y lam hy hl1 hl2
