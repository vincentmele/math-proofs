/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_abel`, Prove2Me theorem cfd276b4-b9d0-57c6-b5d7-9210354b61b8
  https://prove2.me/theorems/cfd276b4-b9d0-57c6-b5d7-9210354b61b8
Submission 806c8b64-95af-4463-9d9e-05f266880856 by vincentmele,
  submitted 2026-12-30 06:16 UTC, accepted 2026-12-30 06:17 UTC.
Statement by vincentmele, published 2026-12-30 06:09 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 06:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_abel`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

/-!
# Abel summation under a power bound on the partial sums

If `∑_{m ≤ k} a_m ≤ B k^α`, compare with `b_m = B(m^α - (m-1)^α)` (partial sums exactly `B k^α`): for nonnegative
weights `w` antitone on `m ≥ 1`, `∑ a_m w_m ≤ ∑ b_m w_m` (Abel). With `w_m = m^{-θ}` (head, `α = 1`, `b_m = B`) and
`w_m = max(m, X)^{-θ}` (tail), the elementary inequalities
`p t^{p-1} ≤ t^p - (t-1)^p` (`0 ≤ p ≤ 1`, weighted AM–GM) and `q t^{-q-1} ≤ (t-1)^{-q} - t^{-q}` (`q > 0`, `e^u ≥ 1+u`)
telescope the remaining sums.
-/

open Finset

namespace P246iAbel

/-- Abel's inequality: if the partial sums of `c` are nonnegative up to `N` and `w ≥ 0` is antitone on `m ≥ 1`,
then `(∑_{m ≤ N} c_m) w_N ≤ ∑_{m ≤ N} c_m w_m`. -/
private lemma abel_ineq (c w : ℕ → ℝ) (hw : ∀ m, 1 ≤ m → w (m + 1) ≤ w m) :
    ∀ N : ℕ, (∀ k ≤ N, 0 ≤ ∑ m ∈ Icc 1 k, c m) →
      (∑ m ∈ Icc 1 N, c m) * w N ≤ ∑ m ∈ Icc 1 N, c m * w m := by
  intro N
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro hD
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    have h1 := ih (fun k hk => hD k (by omega))
    have h2 : 0 ≤ ∑ m ∈ Icc 1 N, c m := hD N (by omega)
    have h3 : (∑ m ∈ Icc 1 N, c m) * w (N + 1) ≤ (∑ m ∈ Icc 1 N, c m) * w N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp
      · exact mul_le_mul_of_nonneg_left (hw N h) h2
    nlinarith

/-- The comparison form of Abel's inequality. -/
private lemma abel_le (a b w : ℕ → ℝ) (hw0 : ∀ m, 0 ≤ w m) (hw : ∀ m, 1 ≤ m → w (m + 1) ≤ w m) (N : ℕ)
    (hab : ∀ k ≤ N, ∑ m ∈ Icc 1 k, a m ≤ ∑ m ∈ Icc 1 k, b m) :
    ∑ m ∈ Icc 1 N, a m * w m ≤ ∑ m ∈ Icc 1 N, b m * w m := by
  have h := abel_ineq (fun m => b m - a m) w hw N (fun k hk => by
    rw [sum_sub_distrib]; linarith [hab k hk])
  have h0 : 0 ≤ (∑ m ∈ Icc 1 N, (b m - a m)) * w N := by
    apply mul_nonneg _ (hw0 N)
    rw [sum_sub_distrib]; linarith [hab N le_rfl]
  have : 0 ≤ ∑ m ∈ Icc 1 N, (b m - a m) * w m := le_trans h0 h
  simp only [sub_mul, sum_sub_distrib] at this
  linarith

/-- `m^α - (m-1)^α ≤ α m^{α-1}` for `α ≥ 1`, `m ≥ 1` (Bernoulli). -/
private lemma pow_sub_le (α : ℝ) (hα : 1 ≤ α) (t : ℝ) (ht : 1 ≤ t) :
    t ^ α - (t - 1) ^ α ≤ α * t ^ (α - 1) := by
  have ht0 : 0 < t := by linarith
  have hs : -1 ≤ -(1 / t) := by
    rw [neg_le_neg_iff, div_le_one ht0]; exact ht
  have hb := one_add_mul_self_le_rpow_one_add hs hα
  have e : 1 + -(1 / t) = (t - 1) / t := by field_simp; ring
  rw [e, Real.div_rpow (by linarith) ht0.le] at hb
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht0 α
  have e2 : t ^ (α - 1) = t ^ α / t := Real.rpow_sub_one ht0.ne' α
  rw [e2]
  rw [le_div_iff₀ htα] at hb
  have : (1 + α * -(1 / t)) * t ^ α = t ^ α - α * (t ^ α / t) := by field_simp; ring
  linarith

/-- `p t^{p-1} ≤ t^p - (t-1)^p` for `0 ≤ p ≤ 1`, `t ≥ 1` (weighted AM–GM). -/
private lemma rpow_inc_ge (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) (ht : 1 ≤ t) :
    p * t ^ (p - 1) ≤ t ^ p - (t - 1) ^ p := by
  have ht0 : 0 < t := by linarith
  have hu0 : 0 ≤ (t - 1) / t := div_nonneg (by linarith) ht0.le
  have h := Real.geom_mean_le_arith_mean2_weighted hp0 (by linarith : 0 ≤ 1 - p) hu0 zero_le_one
    (by ring : p + (1 - p) = 1)
  rw [Real.one_rpow, mul_one, Real.div_rpow (by linarith) ht0.le] at h
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht0 p
  rw [div_le_iff₀ htp] at h
  have e2 : t ^ (p - 1) = t ^ p / t := Real.rpow_sub_one ht0.ne' p
  rw [e2]
  have : (p * ((t - 1) / t) + (1 - p) * 1) * t ^ p = t ^ p - p * (t ^ p / t) := by field_simp; ring
  linarith

/-- `q t^{-q-1} ≤ (t-1)^{-q} - t^{-q}` for `q > 0`, `t > 1`. -/
private lemma rpow_dec (q : ℝ) (hq : 0 < q) (t : ℝ) (ht : 1 < t) :
    q * t ^ (-(q + 1)) ≤ (t - 1) ^ (-q) - t ^ (-q) := by
  have ht0 : 0 < t := by linarith
  have hu : 0 < (t - 1) / t := div_pos (by linarith) ht0
  -- u^{-q} ≥ 1 + q(1-u) with u = (t-1)/t
  have hlog : Real.log ((t - 1) / t) ≤ (t - 1) / t - 1 := Real.log_le_sub_one_of_pos hu
  have hexp : 1 + (-q * Real.log ((t - 1) / t)) ≤ ((t - 1) / t) ^ (-q) := by
    rw [Real.rpow_def_of_pos hu, mul_comm]
    exact Real.add_one_le_exp _ |>.trans' (by linarith)
  have hk : 1 + q / t ≤ ((t - 1) / t) ^ (-q) := by
    have e : (t - 1) / t - 1 = -(1 / t) := by field_simp; ring
    have : q / t ≤ -q * Real.log ((t - 1) / t) := by
      rw [e] at hlog
      have : -q * Real.log ((t - 1) / t) ≥ -q * (-(1 / t)) := by
        exact mul_le_mul_of_nonpos_left hlog (by linarith)
      have e3 : -q * (-(1 / t)) = q / t := by ring
      linarith
    linarith
  rw [Real.div_rpow (by linarith) ht0.le] at hk
  have htq : 0 < t ^ (-q) := Real.rpow_pos_of_pos ht0 _
  rw [le_div_iff₀ htq] at hk
  have e4 : t ^ (-(q + 1)) = t ^ (-q) / t := by
    rw [show -(q + 1) = -q - 1 by ring, Real.rpow_sub_one ht0.ne']
  rw [e4]
  have : (1 + q / t) * t ^ (-q) = t ^ (-q) + q * (t ^ (-q) / t) := by field_simp
  linarith

/-- `∑_{m=1}^N m^{-θ} ≤ N^{1-θ}/(1-θ)` for `0 < θ < 1`. -/
private lemma head_sum (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    ∀ N : ℕ, ∑ m ∈ Icc 1 N, (m : ℝ) ^ (-θ) ≤ (N : ℝ) ^ (1 - θ) / (1 - θ) := by
  intro N
  induction N with
  | zero => simp [Real.zero_rpow (by linarith : (1 - θ) ≠ 0)]
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h := rpow_inc_ge (1 - θ) (by linarith) (by linarith) ((N : ℝ) + 1) (by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
    rw [show (1 - θ) - 1 = -θ by ring, show ((N : ℝ) + 1) - 1 = N by ring] at h
    push_cast
    rw [le_div_iff₀ (by linarith)]
    rw [le_div_iff₀ (by linarith)] at ih
    nlinarith

/-- `∑_{M < m ≤ N} m^{-(q+1)} ≤ (M^{-q} - N^{-q})/q` for `q > 0`, `1 ≤ M ≤ N`. -/
private lemma tail_sum (q : ℝ) (hq : 0 < q) (M : ℕ) (hM : 1 ≤ M) :
    ∀ K : ℕ, ∑ m ∈ Ioc M (M + K), (m : ℝ) ^ (-(q + 1)) ≤
      ((M : ℝ) ^ (-q) - ((M + K : ℕ) : ℝ) ^ (-q)) / q := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show M + (K + 1) = (M + K) + 1 by ring, sum_Ioc_succ_top (by omega)]
    have hMK : (1 : ℝ) < ((M + K + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      push_cast; have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith
    have h := rpow_dec q hq _ hMK
    rw [show ((M + K + 1 : ℕ) : ℝ) - 1 = ((M + K : ℕ) : ℝ) by push_cast; ring] at h
    rw [le_div_iff₀ hq] at ih ⊢
    nlinarith

end P246iAbel

open P246iAbel in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_abel (a : ℕ → ℝ) (ha : ∀ m : ℕ, 0 ≤ a m) (B α : ℝ) (hα : 1 ≤ α)
    (hP : ∀ k : ℕ, 1 ≤ k → ∑ m ∈ Finset.Icc 1 k, a m ≤ B * (k : ℝ) ^ α) :
    (∀ θ X : ℝ, 0 < θ → θ < 1 → α = 1 → 1 ≤ X →
        ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, a m * (m : ℝ) ^ (-θ) ≤ B / (1 - θ) * X ^ (1 - θ)) ∧
      (∀ θ X : ℝ, α < θ → 1 ≤ X →
        Summable (fun m : ℕ => a (m + 1) * ((m : ℝ) + 1) ^ (-θ)) ∧
          ∑' m : ℕ, (if X < (m : ℝ) + 1 then a (m + 1) * ((m : ℝ) + 1) ^ (-θ) else 0) ≤
            B * α * 2 ^ θ * (1 + 1 / (θ - α)) * X ^ (α - θ)) := by
  have hB : 0 ≤ B := by
    have h := hP 1 le_rfl
    simp at h
    linarith [ha 1]
  -- the majorant with partial sums `B k^α`
  set b : ℕ → ℝ := fun m => B * ((m : ℝ) ^ α - ((m : ℝ) - 1) ^ α) with hbdef
  have hbsum : ∀ k : ℕ, ∑ m ∈ Icc 1 k, b m = B * (k : ℝ) ^ α := by
    intro k
    induction k with
    | zero => simp [Real.zero_rpow (by linarith : α ≠ 0)]
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega), ih, hbdef]
      push_cast
      rw [show (k : ℝ) + 1 - 1 = k by ring]
      ring
  have hab : ∀ k : ℕ, ∑ m ∈ Icc 1 k, a m ≤ ∑ m ∈ Icc 1 k, b m := by
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · rw [hbsum]; exact hP k h
  -- the tail core: weights `max(m, X)^{-θ}`
  have core : ∀ θ X : ℝ, α < θ → 1 ≤ X → ∀ N : ℕ,
      ∑ m ∈ Icc 1 N, a m * (max (m : ℝ) X) ^ (-θ) ≤ B * α * 2 ^ θ * (1 + 1 / (θ - α)) * X ^ (α - θ) := by
    intro θ X hθ hX N
    have hθ0 : 0 < θ := by linarith
    set w : ℕ → ℝ := fun m => (max (m : ℝ) X) ^ (-θ) with hwdef
    have hw0 : ∀ m, 0 ≤ w m := fun m => Real.rpow_nonneg (le_trans (by linarith) (le_max_right _ _)) _
    have hwa : ∀ m, 1 ≤ m → w (m + 1) ≤ w m := by
      intro m _
      simp only [hwdef]
      apply Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by linarith) (le_max_right _ _)) _ (by linarith)
      push_cast
      exact max_le_max (by linarith) le_rfl
    refine le_trans (abel_le a b w hw0 hwa N (fun k _ => hab k)) ?_
    set M := ⌊X⌋₊ with hMdef
    have hM1 : 1 ≤ M := Nat.le_floor (by simpa using hX)
    have hMX : (M : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hXM : X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
    have hM2 : X / 2 ≤ (M : ℝ) := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
      linarith
    -- the part `m ≤ M`
    have hlow : ∀ N' : ℕ, N' ≤ M → ∑ m ∈ Icc 1 N', b m * w m ≤ B * X ^ (α - θ) := by
      intro N' hN'
      have hw : ∀ m ∈ Icc 1 N', w m = X ^ (-θ) := by
        intro m hm
        have : (m : ℝ) ≤ X := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm).2.trans hN') hMX
        simp only [hwdef, max_eq_right this]
      rw [sum_congr rfl fun m hm => by rw [hw m hm], ← sum_mul, hbsum]
      have hN'X : (N' : ℝ) ≤ X := le_trans (by exact_mod_cast hN') hMX
      have : (N' : ℝ) ^ α ≤ X ^ α := Real.rpow_le_rpow (Nat.cast_nonneg _) hN'X (by linarith)
      rw [show X ^ (α - θ) = X ^ α * X ^ (-θ) by
        rw [← Real.rpow_add (by linarith)]; ring_nf]
      have hXθ : 0 ≤ X ^ (-θ) := Real.rpow_nonneg (by linarith) _
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hB hXθ)
      nlinarith
    -- the part `m > M`
    have hq : 0 < θ - α := by linarith
    have hhigh : ∀ K : ℕ, ∑ m ∈ Ioc M (M + K), b m * w m ≤
        B * α * ((M : ℝ) ^ (-(θ - α)) / (θ - α)) := by
      intro K
      have hts := tail_sum (θ - α) hq M hM1 K
      have hpt : ∀ m ∈ Ioc M (M + K), b m * w m ≤ B * α * (m : ℝ) ^ (-(θ - α + 1)) := by
        intro m hm
        have hmM : M < m := (Finset.mem_Ioc.mp hm).1
        have hmX : X < (m : ℝ) := lt_of_lt_of_le hXM (by exact_mod_cast hmM)
        have hm1 : (1 : ℝ) ≤ m := by linarith
        have hw : w m = (m : ℝ) ^ (-θ) := by simp only [hwdef, max_eq_left hmX.le]
        rw [hw, hbdef]
        have hps := pow_sub_le α hα m hm1
        have hmθ : 0 ≤ (m : ℝ) ^ (-θ) := Real.rpow_nonneg (by linarith) _
        calc B * ((m : ℝ) ^ α - ((m : ℝ) - 1) ^ α) * (m : ℝ) ^ (-θ)
            ≤ B * (α * (m : ℝ) ^ (α - 1)) * (m : ℝ) ^ (-θ) := by gcongr
          _ = B * α * (m : ℝ) ^ (-(θ - α + 1)) := by
              rw [mul_assoc B, mul_assoc, mul_assoc, ← Real.rpow_add (by linarith)]
              ring_nf
      calc ∑ m ∈ Ioc M (M + K), b m * w m ≤ ∑ m ∈ Ioc M (M + K), B * α * (m : ℝ) ^ (-(θ - α + 1)) :=
            sum_le_sum hpt
        _ = B * α * ∑ m ∈ Ioc M (M + K), (m : ℝ) ^ (-(θ - α + 1)) := by rw [mul_sum]
        _ ≤ B * α * (((M : ℝ) ^ (-(θ - α)) - ((M + K : ℕ) : ℝ) ^ (-(θ - α))) / (θ - α)) :=
            mul_le_mul_of_nonneg_left hts (by positivity)
        _ ≤ B * α * ((M : ℝ) ^ (-(θ - α)) / (θ - α)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply div_le_div_of_nonneg_right _ hq.le
            have : 0 ≤ ((M + K : ℕ) : ℝ) ^ (-(θ - α)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
            linarith
    -- `M^{-(θ-α)} ≤ 2^{θ} X^{α-θ}`
    have hMpow : (M : ℝ) ^ (-(θ - α)) ≤ 2 ^ θ * X ^ (α - θ) := by
      calc (M : ℝ) ^ (-(θ - α)) ≤ (X / 2) ^ (-(θ - α)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hM2 (by linarith)
        _ = 2 ^ (θ - α) * X ^ (α - θ) := by
            rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              show α - θ = -(θ - α) by ring]
            field_simp
        _ ≤ 2 ^ θ * X ^ (α - θ) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hXa : 0 ≤ X ^ (α - θ) := Real.rpow_nonneg (by linarith) _
    have h2θ : (1 : ℝ) ≤ 2 ^ θ := Real.one_le_rpow (by norm_num) hθ0.le
    have hfinal : B * X ^ (α - θ) + B * α * (2 ^ θ * X ^ (α - θ) / (θ - α)) ≤
        B * α * 2 ^ θ * (1 + 1 / (θ - α)) * X ^ (α - θ) := by
      have e : B * α * 2 ^ θ * (1 + 1 / (θ - α)) * X ^ (α - θ) =
          B * α * 2 ^ θ * X ^ (α - θ) + B * α * (2 ^ θ * X ^ (α - θ) / (θ - α)) := by
        field_simp
      rw [e]
      have : B * X ^ (α - θ) ≤ B * α * 2 ^ θ * X ^ (α - θ) := by
        have h1 : (1 : ℝ) ≤ α * 2 ^ θ := one_le_mul_of_one_le_of_one_le hα h2θ
        have : 0 ≤ B * X ^ (α - θ) := mul_nonneg hB hXa
        nlinarith
      linarith
    rcases le_or_gt N M with hNM | hNM
    · refine le_trans (hlow N hNM) (le_trans ?_ hfinal)
      have : 0 ≤ B * α * (2 ^ θ * X ^ (α - θ) / (θ - α)) := by positivity
      linarith
    · obtain ⟨K, rfl⟩ : ∃ K, N = M + K := ⟨N - M, by omega⟩
      have hsplit : ∀ K' : ℕ, ∑ m ∈ Icc 1 (M + K'), b m * w m =
          ∑ m ∈ Icc 1 M, b m * w m + ∑ m ∈ Ioc M (M + K'), b m * w m := by
        intro K'
        induction K' with
        | zero => simp
        | succ K' ih =>
          rw [show M + (K' + 1) = M + K' + 1 by ring, sum_Icc_succ_top (by omega),
            sum_Ioc_succ_top (by omega), ih]
          ring
      rw [hsplit K]
      refine le_trans (add_le_add (hlow M le_rfl) (hhigh K)) (le_trans ?_ hfinal)
      have : B * α * ((M : ℝ) ^ (-(θ - α)) / (θ - α)) ≤ B * α * (2 ^ θ * X ^ (α - θ) / (θ - α)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMpow hq.le) (by positivity)
      linarith
  refine ⟨?_, ?_⟩
  · -- head
    intro θ X h0 h1 hα1 hX
    subst hα1
    set N := ⌊X⌋₊ with hNdef
    have hw : ∀ m, 1 ≤ m → ((m + 1 : ℕ) : ℝ) ^ (-θ) ≤ (m : ℝ) ^ (-θ) := by
      intro m hm
      apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm) (by push_cast; linarith) (by linarith)
    have habl := abel_le a (fun _ => B) (fun m => (m : ℝ) ^ (-θ))
      (fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) hw N (fun k _ => by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp
        · rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          have := hP k h
          rw [Real.rpow_one] at this
          simp
          linarith)
    refine le_trans habl ?_
    rw [← mul_sum]
    have hs := head_sum θ h0 h1 N
    have hNX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
    have : (N : ℝ) ^ (1 - θ) ≤ X ^ (1 - θ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hNX (by linarith)
    calc B * ∑ m ∈ Icc 1 N, (m : ℝ) ^ (-θ) ≤ B * ((N : ℝ) ^ (1 - θ) / (1 - θ)) :=
          mul_le_mul_of_nonneg_left hs hB
      _ ≤ B * (X ^ (1 - θ) / (1 - θ)) := by
          apply mul_le_mul_of_nonneg_left _ hB
          exact div_le_div_of_nonneg_right this (by linarith)
      _ = B / (1 - θ) * X ^ (1 - θ) := by ring
  · -- tail
    intro θ X hθ hX
    have hθ0 : 0 < θ := by linarith
    have hshift : ∀ (f : ℕ → ℝ) (N : ℕ), ∑ m ∈ range N, f (m + 1) = ∑ m ∈ Icc 1 N, f m := by
      intro f N
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]
    have hf0 : ∀ m : ℕ, 0 ≤ a (m + 1) * ((m : ℝ) + 1) ^ (-θ) := fun m =>
      mul_nonneg (ha _) (Real.rpow_nonneg (by positivity) _)
    refine ⟨?_, ?_⟩
    · refine summable_of_sum_range_le hf0 (c := B * α * 2 ^ θ * (1 + 1 / (θ - α)) * (1 : ℝ) ^ (α - θ))
        fun N => ?_
      have e := hshift (fun m => a m * (m : ℝ) ^ (-θ)) N
      simp only [Nat.cast_add, Nat.cast_one] at e
      rw [e]
      refine le_trans (le_of_eq ?_) (core θ 1 hθ le_rfl N)
      refine sum_congr rfl fun m hm => ?_
      have : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [max_eq_left this]
    · refine Real.tsum_le_of_sum_range_le (fun m => by split_ifs; exacts [hf0 m, le_rfl]) fun N => ?_
      have e := hshift (fun m => if X < (m : ℝ) then a m * (m : ℝ) ^ (-θ) else 0) N
      simp only [Nat.cast_add, Nat.cast_one] at e
      rw [e]
      refine le_trans (sum_le_sum fun m hm => ?_) (core θ X hθ hX N)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      split_ifs with h
      · rw [max_eq_left h.le]
      · exact mul_nonneg (ha m) (Real.rpow_nonneg (le_trans (by linarith) (le_max_right _ _)) _)
