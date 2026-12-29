/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_fl_main`, Prove2Me theorem 1918fba7-a150-50f7-987a-090fce3aa619
  https://prove2.me/theorems/1918fba7-a150-50f7-987a-090fce3aa619
Submission e581e4a6-acce-4d32-9b56-89c3ce9f8abb by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:09 UTC.
Statement by vincentmele, published 2026-12-27 02:00 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_main`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245e_fl_bonf

/-!
# The main terms of the block-product sieve (child `p245e_fl_main`)

Blocks `T_j`, truncations `m_j = m 2^j` (`m` even), `x_p ∈ [0, 1 - 1/A₁]`, block sums `g_j = ∑_{T_j} x_p ≤ G`,
`r = eG/m ≤ 1/2`. By Bonferroni (`p245e_fl_bonf`), `W_j ≤ B_j`, `B'_j ≤ W_j` and
`B_j - B'_j ≤ 2 g_j^{m_j}/m_j! ≤ 2 (eG/m_j)^{m_j} ≤ 2 r^m 2^{-j}`, while `W_j ≥ e^{-A₁ g_j} ≥ e^{-A₁ G}`. With
`ε_j = (B_j - B'_j)/W_j` we get `∑ ε_j ≤ Er = 4 e^{A₁ G} r^m`, and then both main terms are within
`e · Er · W` of `W = ∏_{p ∈ T} (1 - x_p)`.
-/

open Finset

namespace P245eMain

private lemma one_sub_ge_exp {A₁ x : ℝ} (hA₁ : 1 ≤ A₁) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - 1 / A₁) :
    Real.exp (-(A₁ * x)) ≤ 1 - x := by
  have hA0 : 0 < A₁ := by linarith
  have h1x : 1 / A₁ ≤ 1 - x := by linarith
  have hpos : 0 < 1 - x := lt_of_lt_of_le (by positivity) h1x
  -- log (1/(1-x)) ≤ 1/(1-x) - 1 = x/(1-x) ≤ A₁ x
  have hlog : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hq : 1 / (1 - x) - 1 ≤ A₁ * x := by
    have : 1 / (1 - x) ≤ A₁ := by
      rw [div_le_iff₀ hpos]
      have := mul_le_mul_of_nonneg_left h1x hA0.le
      rw [mul_one_div_cancel hA0.ne'] at this
      linarith
    have e : 1 / (1 - x) - 1 = x * (1 / (1 - x)) := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left this hx0
    linarith
  have h2 : -(A₁ * x) ≤ Real.log (1 - x) := by
    have : Real.log (1 / (1 - x)) = - Real.log (1 - x) := by
      rw [one_div, Real.log_inv]
    linarith
  calc Real.exp (-(A₁ * x)) ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.mpr h2
    _ = 1 - x := Real.exp_log hpos

private lemma pow_div_fact_le (g : ℝ) (hg : 0 ≤ g) (n : ℕ) (hn : g ≤ n + 1) :
    g ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ g ^ n / (n.factorial : ℝ) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hf1 : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf1, pow_succ, div_le_div_iff₀ (by positivity) hf]
  have : g ^ n * g * n.factorial ≤ g ^ n * ((n + 1) * n.factorial) := by
    have h0 : 0 ≤ g ^ n := pow_nonneg hg n
    nlinarith [mul_le_mul_of_nonneg_left hn (mul_nonneg h0 hf.le)]
  linarith

private lemma pow_div_fact_le_e (G : ℝ) (hG : 0 ≤ G) (n : ℕ) (hn : 0 < n) :
    G ^ n / (n.factorial : ℝ) ≤ (Real.exp 1 * G / n) ^ n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp (n : ℝ) hnr.le n
  -- n^n / n! ≤ e^n
  have hexp : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at h
  rw [div_pow, mul_pow]
  rw [div_le_div_iff₀ hf (by positivity)]
  rw [div_le_iff₀ hf] at h
  have hG' : 0 ≤ G ^ n := pow_nonneg hG n
  nlinarith [mul_le_mul_of_nonneg_left h hG']

end P245eMain

open P245eMain in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_main (T : Finset ℕ) (blk : ℕ → ℕ) (J : ℕ) (x : ℕ → ℝ) (A₁ G : ℝ) (m : ℕ)
    (hA₁ : 1 ≤ A₁) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1 - 1 / A₁) (hJ : ∀ p ∈ T, blk p < J)
    (hg : ∀ j, ∑ p ∈ T.filter (fun p => blk p = j), x p ≤ G)
    (hm : Even m ∧ 0 < m) (hG : 0 ≤ G) (hr : Real.exp 1 * G / m ≤ 1 / 2)
    (hE : 4 * Real.exp (A₁ * G) * (Real.exp 1 * G / m) ^ m ≤ 1) :
    let B : ℕ → ℝ := fun j => ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ m * 2 ^ j,
      (-1 : ℝ) ^ S.card * ∏ p ∈ S, x p
    let B' : ℕ → ℝ := fun j =>
      ∑ S ∈ (T.filter (fun p => blk p = j)).powerset with S.card ≤ m * 2 ^ j - 1,
        (-1 : ℝ) ^ S.card * ∏ p ∈ S, x p
    let W : ℝ := ∏ p ∈ T, (1 - x p)
    let Er : ℝ := 4 * Real.exp (A₁ * G) * (Real.exp 1 * G / m) ^ m
    |∏ j ∈ Finset.range J, B j - W| ≤ Real.exp 1 * Er * W ∧
      |∏ j ∈ Finset.range J, B j -
          ∑ j ∈ Finset.range J, (B j - B' j) * ∏ i ∈ (Finset.range J).erase j, B i - W| ≤
        Real.exp 1 * Er * W := by
  intro B B' W Er
  have hx01 : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1 := by
    intro p hp
    have h1 := hx p hp
    have : 0 ≤ 1 / A₁ := by positivity
    exact ⟨h1.1, by linarith [h1.2]⟩
  set Tb : ℕ → Finset ℕ := fun j => T.filter (fun p => blk p = j) with hTb
  set Wj : ℕ → ℝ := fun j => ∏ p ∈ Tb j, (1 - x p) with hWj
  set gj : ℕ → ℝ := fun j => ∑ p ∈ Tb j, x p with hgj
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm.2
  set r : ℝ := Real.exp 1 * G / m with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hWfib : W = ∏ j ∈ Finset.range J, Wj j :=
    (Finset.prod_fiberwise_of_maps_to (fun p hp => Finset.mem_range.mpr (hJ p hp)) _).symm
  have hgj0 : ∀ j, 0 ≤ gj j := fun j =>
    Finset.sum_nonneg (fun p hp => (hx p (Finset.mem_filter.mp hp).1).1)
  have hTbx : ∀ j, ∀ p ∈ Tb j, 0 ≤ x p ∧ x p ≤ 1 := fun j p hp =>
    hx01 p (Finset.mem_filter.mp hp).1
  -- lower bound for W_j
  have hWjlow : ∀ j, Real.exp (-(A₁ * G)) ≤ Wj j := by
    intro j
    have h1 : Real.exp (-(A₁ * gj j)) ≤ Wj j := by
      simp only [hWj, hgj]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      apply Finset.prod_le_prod
      · intro p _; exact (Real.exp_pos _).le
      · intro p hp
        have := hx p (Finset.mem_filter.mp hp).1
        exact one_sub_ge_exp hA₁ this.1 this.2
    have h2 : Real.exp (-(A₁ * G)) ≤ Real.exp (-(A₁ * gj j)) := by
      apply Real.exp_le_exp.mpr
      have := hg j
      have hA0 : 0 ≤ A₁ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this hA0]
    linarith
  have hWjpos : ∀ j, 0 < Wj j := fun j => lt_of_lt_of_le (Real.exp_pos _) (hWjlow j)
  -- Bonferroni facts per block
  have hMj : ∀ j, Even (m * 2 ^ j) ∧ 0 < m * 2 ^ j := by
    intro j
    exact ⟨hm.1.mul_right _, Nat.mul_pos hm.2 (pow_pos (by norm_num : 0 < 2) j)⟩
  have hBup : ∀ j, Wj j ≤ B j ∧ B j - Wj j ≤ gj j ^ (m * 2 ^ j + 1) / ((m * 2 ^ j + 1).factorial : ℝ) := by
    intro j
    have h := L2MinusVanishing.p245e_fl_bonf (Tb j) (m * 2 ^ j) x (hTbx j)
    rw [(hMj j).1.neg_one_pow, one_mul] at h
    exact ⟨by linarith [h.1], h.2⟩
  have hBlo : ∀ j, B' j ≤ Wj j ∧ Wj j - B' j ≤ gj j ^ (m * 2 ^ j) / ((m * 2 ^ j).factorial : ℝ) := by
    intro j
    have h := L2MinusVanishing.p245e_fl_bonf (Tb j) (m * 2 ^ j - 1) x (hTbx j)
    have hodd : Odd (m * 2 ^ j - 1) := by
      obtain ⟨t, ht⟩ := (hMj j).1
      have := (hMj j).2
      exact ⟨t - 1, by omega⟩
    rw [hodd.neg_one_pow] at h
    have e : m * 2 ^ j - 1 + 1 = m * 2 ^ j := Nat.sub_add_cancel (hMj j).2
    rw [e] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  -- the per-block error
  have hGm : G ≤ m / 2 := by
    have he : 1 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h1 : Real.exp 1 * G ≤ m / 2 := by
      rw [hrdef, div_le_iff₀ hmpos] at hr; linarith
    nlinarith
  have hdelta : ∀ j, B j - B' j ≤ 2 * (r ^ m * (1 / 2) ^ j) := by
    intro j
    set M := m * 2 ^ j with hM
    have hMpos : 0 < M := (hMj j).2
    have hmM : m ≤ M := Nat.le_mul_of_pos_right m (pow_pos (by norm_num : 0 < 2) j)
    have hgG : gj j ≤ G := hg j
    have hgM : gj j ≤ M + 1 := by
      have : (m : ℝ) ≤ M := by exact_mod_cast hmM
      linarith
    have e1 := pow_div_fact_le (gj j) (hgj0 j) M hgM
    have e2 : gj j ^ M / (M.factorial : ℝ) ≤ G ^ M / (M.factorial : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (hgj0 j) hgG M
    have e3 := pow_div_fact_le_e G hG M hMpos
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
    have e4 : (Real.exp 1 * G / M) ^ M ≤ r ^ M := by
      apply pow_le_pow_left₀ (by positivity)
      rw [hrdef]
      apply div_le_div_of_nonneg_left (by positivity) hmpos
      exact_mod_cast hmM
    have e5 : r ^ M ≤ r ^ m * (1 / 2) ^ j := by
      have hsplit : M = m + m * (2 ^ j - 1) := by
        rw [hM, Nat.mul_sub, mul_one]
        have : m ≤ m * 2 ^ j := hmM
        omega
      rw [hsplit, pow_add]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0 m)
      have hj : j ≤ m * (2 ^ j - 1) := by
        have h2 : j < 2 ^ j := Nat.lt_two_pow_self
        have h3 : 1 ≤ m := hm.2
        calc j ≤ 2 ^ j - 1 := by omega
          _ ≤ m * (2 ^ j - 1) := Nat.le_mul_of_pos_left _ h3
      calc r ^ (m * (2 ^ j - 1)) ≤ (1 / 2) ^ (m * (2 ^ j - 1)) := pow_le_pow_left₀ hr0 hr _
        _ ≤ (1 / 2) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have := hBup j
    have := hBlo j
    linarith
  set ε : ℕ → ℝ := fun j => (B j - B' j) / Wj j with hε
  have hBB' : ∀ j, 0 ≤ B j - B' j := fun j => by linarith [(hBup j).1, (hBlo j).1]
  have hε0 : ∀ j, 0 ≤ ε j := fun j => div_nonneg (hBB' j) (hWjpos j).le
  have hεW : ∀ j, B j - B' j = ε j * Wj j := fun j => by
    simp only [hε]; field_simp [(hWjpos j).ne']
  have hBle : ∀ j, B j ≤ Wj j * (1 + ε j) := by
    intro j; have := hεW j; have := (hBlo j).1; nlinarith
  have hεle : ∀ j, ε j ≤ 2 * Real.exp (A₁ * G) * r ^ m * (1 / 2) ^ j := by
    intro j
    simp only [hε]
    rw [div_le_iff₀ (hWjpos j)]
    have h1 := hdelta j
    have h2 := hWjlow j
    have h3 : Real.exp (A₁ * G) * Real.exp (-(A₁ * G)) = 1 := by
      rw [← Real.exp_add]; simp
    have h4 : 0 ≤ 2 * Real.exp (A₁ * G) * r ^ m * (1 / 2) ^ j := by positivity
    have h5 := mul_le_mul_of_nonneg_left h2 h4
    have h6 : 2 * Real.exp (A₁ * G) * r ^ m * (1 / 2) ^ j * Real.exp (-(A₁ * G)) =
        2 * (r ^ m * (1 / 2) ^ j) := by
      rw [show 2 * Real.exp (A₁ * G) * r ^ m * (1 / 2) ^ j * Real.exp (-(A₁ * G)) =
        2 * (r ^ m * (1 / 2) ^ j) * (Real.exp (A₁ * G) * Real.exp (-(A₁ * G))) by ring, h3, mul_one]
    linarith [h1, h5, h6]
  have hsum : ∑ j ∈ Finset.range J, ε j ≤ Er := by
    calc ∑ j ∈ Finset.range J, ε j ≤ ∑ j ∈ Finset.range J, 2 * Real.exp (A₁ * G) * r ^ m * (1 / 2) ^ j :=
          Finset.sum_le_sum (fun j _ => hεle j)
      _ = 2 * Real.exp (A₁ * G) * r ^ m * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ 2 * Real.exp (A₁ * G) * r ^ m * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le J) (by positivity)
      _ = Er := by simp only [Er, hrdef]; ring
  have hEr1 : Er ≤ 1 := hE
  have hS0 : 0 ≤ ∑ j ∈ Finset.range J, ε j := Finset.sum_nonneg (fun j _ => hε0 j)
  set Pe : ℝ := ∏ j ∈ Finset.range J, (1 + ε j) with hPe
  have hPe1 : 1 ≤ Pe := Finset.one_le_prod (fun j _ => by linarith [hε0 j])
  have hPexp : Pe ≤ Real.exp (∑ j ∈ Finset.range J, ε j) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod (fun j _ => by linarith [hε0 j])
    intro j _; have := Real.add_one_le_exp (ε j); linarith
  have hPe2 : Pe ≤ Real.exp 1 := hPexp.trans (Real.exp_le_exp.mpr (hsum.trans hEr1))
  have hPm1 : Pe - 1 ≤ (∑ j ∈ Finset.range J, ε j) * Real.exp (∑ j ∈ Finset.range J, ε j) := by
    have h := Real.add_one_le_exp (-(∑ j ∈ Finset.range J, ε j))
    have h2 : Real.exp (-(∑ j ∈ Finset.range J, ε j)) * Real.exp (∑ j ∈ Finset.range J, ε j) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 := mul_le_mul_of_nonneg_right h (Real.exp_pos (∑ j ∈ Finset.range J, ε j)).le
    nlinarith [h2, h3, hPexp]
  have hW0 : 0 ≤ W := by rw [hWfib]; exact Finset.prod_nonneg (fun j _ => (hWjpos j).le)
  have hkey : Pe - 1 ≤ Real.exp 1 * Er := by
    have h1 : Real.exp (∑ j ∈ Finset.range J, ε j) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (hsum.trans hEr1)
    have := mul_le_mul hsum h1 (Real.exp_pos _).le (le_trans hS0 hsum)
    linarith
  -- the upper main term
  have hU0 : W ≤ ∏ j ∈ Finset.range J, B j := by
    rw [hWfib]
    exact Finset.prod_le_prod (fun j _ => (hWjpos j).le) (fun j _ => (hBup j).1)
  have hU1 : ∏ j ∈ Finset.range J, B j ≤ W * Pe := by
    calc ∏ j ∈ Finset.range J, B j ≤ ∏ j ∈ Finset.range J, (Wj j * (1 + ε j)) :=
          Finset.prod_le_prod (fun j _ => le_trans (hWjpos j).le (hBup j).1) (fun j _ => hBle j)
      _ = W * Pe := by rw [Finset.prod_mul_distrib, hWfib]
  have hUerr : ∏ j ∈ Finset.range J, B j - W ≤ Real.exp 1 * Er * W := by
    have := mul_le_mul_of_nonneg_left hkey hW0
    nlinarith
  -- the correction term D
  set D : ℝ := ∑ j ∈ Finset.range J, (B j - B' j) * ∏ i ∈ (Finset.range J).erase j, B i with hD
  have hBnn : ∀ i, 0 ≤ B i := fun i => le_trans (hWjpos i).le (hBup i).1
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hBB' j) (Finset.prod_nonneg (fun i _ => hBnn i)))
  have hD1 : D ≤ Real.exp 1 * Er * W := by
    have hterm : ∀ j ∈ Finset.range J, (B j - B' j) * ∏ i ∈ (Finset.range J).erase j, B i ≤
        ε j * (W * Pe) := by
      intro j hj
      have h1 : ∏ i ∈ (Finset.range J).erase j, B i ≤
          (∏ i ∈ (Finset.range J).erase j, Wj i) * ∏ i ∈ (Finset.range J).erase j, (1 + ε i) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod (fun i _ => hBnn i) (fun i _ => hBle i)
      have h2 : ∏ i ∈ (Finset.range J).erase j, (1 + ε i) ≤ Pe := by
        rw [hPe, ← Finset.mul_prod_erase _ _ hj]
        have h0 : 0 ≤ ∏ i ∈ (Finset.range J).erase j, (1 + ε i) :=
          Finset.prod_nonneg (fun i _ => by linarith [hε0 i])
        nlinarith [hε0 j]
      have h3 : Wj j * ∏ i ∈ (Finset.range J).erase j, Wj i = W := by
        rw [hWfib, Finset.mul_prod_erase _ _ hj]
      have hWe0 : 0 ≤ ∏ i ∈ (Finset.range J).erase j, Wj i :=
        Finset.prod_nonneg (fun i _ => (hWjpos i).le)
      rw [hεW j]
      calc ε j * Wj j * ∏ i ∈ (Finset.range J).erase j, B i
          ≤ ε j * Wj j * ((∏ i ∈ (Finset.range J).erase j, Wj i) * Pe) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hε0 j) (hWjpos j).le)
            exact h1.trans (mul_le_mul_of_nonneg_left h2 hWe0)
        _ = ε j * (W * Pe) := by rw [← h3]; ring
    calc D ≤ ∑ j ∈ Finset.range J, ε j * (W * Pe) := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range J, ε j) * (W * Pe) := by rw [Finset.sum_mul]
      _ ≤ Er * (W * Real.exp 1) := by
          apply mul_le_mul hsum (mul_le_mul_of_nonneg_left hPe2 hW0)
            (mul_nonneg hW0 (by linarith)) (le_trans hS0 hsum)
      _ = Real.exp 1 * Er * W := by ring
  have hEW0 : 0 ≤ Real.exp 1 * Er * W := le_trans (by linarith) hUerr
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
