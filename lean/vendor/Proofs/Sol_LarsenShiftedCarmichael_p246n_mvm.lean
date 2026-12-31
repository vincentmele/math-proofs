/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_mvm`, Prove2Me theorem 00199f64-a7e2-5877-b0d2-5c2459bd6b47
  https://prove2.me/theorems/00199f64-a7e2-5877-b0d2-5c2459bd6b47
Submission b6716e8b-1aa2-47fa-aa0a-5f68ee5cb759 by vincentmele,
  submitted 2026-12-30 04:35 UTC, accepted 2026-12-30 04:37 UTC.
Statement by vincentmele, published 2026-12-30 04:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_mvm`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! From `|M(y)| ≤ A y e^{-c √log y}` to `|∑_{d ≤ y} μ(d)/d| ≤ A' e^{-c' √log y}`.

The identity `∑_{n ≤ KN} μ(n) ⌊KN/n⌋ = 1`, split at `n = N` (the part `n > N` regrouped by `k = ⌊KN/n⌋ < K`), gives
`KN·m(N) = 1 − ∑_{k<K} (M(KN/k) − M(N)) + O(N)`, hence `|m(N)| ≤ 1/(KN) + 1/K + A(2 + log K)e^{-c√log N}`;
then `K = ⌈e^{(c/2)√log N}⌉`. -/

namespace LarsenShiftedCarmichael.P246nMV

open Finset

private lemma mv_Icc (m : ℕ) : Finset.Icc 1 m = Finset.Ioc 0 m := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

private lemma mv_abs_mu (n : ℕ) : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := n)
  rw [← Int.cast_abs]
  exact_mod_cast h

/-- `∑_{n ≤ N} μ(n) ⌊N/n⌋ = 1`. -/
private lemma mv_I1 (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (R := ℝ)
    ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) N
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta] at h
  simp only [ArithmeticFunction.intCoe_apply] at h
  rw [← h, Finset.sum_eq_single 1]
  · simp [ArithmeticFunction.one_apply]
  · intro b _ hb
    rw [ArithmeticFunction.one_apply_ne hb]
  · intro h1
    exfalso
    apply h1
    rw [Finset.mem_Ioc]
    omega

/-- The part `N < n ≤ KN`, regrouped by `k = ⌊KN/n⌋`. -/
private lemma mv_swap (N K : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc N (K * N), ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((K * N / n : ℕ) : ℝ) =
      ∑ k ∈ Ioc 0 (K - 1), ∑ n ∈ Ioc N (K * N / k), ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
  have hcount : ∀ n ∈ Ioc N (K * N),
      ((K * N / n : ℕ) : ℝ) = ∑ k ∈ Ioc 0 (K - 1), if n ≤ K * N / k then (1 : ℝ) else 0 := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn0 : 0 < n := by omega
    rw [Finset.sum_boole]
    congr 1
    have hfe : (Ioc 0 (K - 1)).filter (fun k => n ≤ K * N / k) = Ioc 0 (K * N / n) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hk0, -⟩, hk⟩
        refine ⟨hk0, ?_⟩
        rw [Nat.le_div_iff_mul_le hk0] at hk
        rw [Nat.le_div_iff_mul_le hn0]
        calc k * n = n * k := Nat.mul_comm k n
          _ ≤ K * N := hk
      · rintro ⟨hk0, hk⟩
        rw [Nat.le_div_iff_mul_le hn0] at hk
        refine ⟨⟨hk0, ?_⟩, ?_⟩
        · have h1 : k * N < k * n := Nat.mul_lt_mul_of_pos_left hn.1 hk0
          have h2 : k * N < K * N := lt_of_lt_of_le h1 hk
          have h3 : k < K := Nat.lt_of_mul_lt_mul_right h2
          omega
        · rw [Nat.le_div_iff_mul_le hk0]
          calc n * k = k * n := Nat.mul_comm n k
            _ ≤ K * N := hk
    rw [hfe, Nat.card_Ioc, Nat.sub_zero]
  calc ∑ n ∈ Ioc N (K * N), ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((K * N / n : ℕ) : ℝ)
      = ∑ n ∈ Ioc N (K * N), ∑ k ∈ Ioc 0 (K - 1),
          if n ≤ K * N / k then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hcount n hn, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> simp
    _ = ∑ k ∈ Ioc 0 (K - 1), ∑ n ∈ Ioc N (K * N),
          if n ≤ K * N / k then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0 := Finset.sum_comm
    _ = ∑ k ∈ Ioc 0 (K - 1), ∑ n ∈ Ioc N (K * N / k), ((ArithmeticFunction.moebius n : ℤ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext n
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        have := Nat.div_le_self (K * N) k
        omega

/-- `1 = ∑_{n ≤ N} μ(n)⌊KN/n⌋ + ∑_{k < K} (M(KN/k) − M(N))`. -/
private lemma mv_ident (N K : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    1 = ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((K * N / n : ℕ) : ℝ) +
      ∑ k ∈ Ioc 0 (K - 1), (∑ n ∈ Ioc 0 (K * N / k), ((ArithmeticFunction.moebius n : ℤ) : ℝ) -
        ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ)) := by
  have hKN : N ≤ K * N := Nat.le_mul_of_pos_left N hK
  rw [← mv_I1 (K * N) (le_trans hN hKN), ← Finset.sum_Ioc_consecutive _ (Nat.zero_le N) hKN,
    mv_swap N K hN]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ioc] at hk
  have hNk : N ≤ K * N / k := by
    rw [Nat.le_div_iff_mul_le hk.1]
    calc N * k = k * N := Nat.mul_comm N k
      _ ≤ K * N := Nat.mul_le_mul_right N (by omega)
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le N) hNk]
  ring

/-- `|KN·m(N) − ∑_{n ≤ N} μ(n)⌊KN/n⌋| ≤ N` (here `a = KN`). -/
private lemma mv_frac (N a : ℕ) :
    |(a : ℝ) * ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / n -
      ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((a / n : ℕ) : ℝ)| ≤ N := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ n ∈ Ioc 0 N, |(a : ℝ) * (((ArithmeticFunction.moebius n : ℤ) : ℝ) / n) -
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((a / n : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Ioc 0 N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_Ioc] at hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
        have e : (a : ℝ) * (((ArithmeticFunction.moebius n : ℤ) : ℝ) / n) -
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((a / n : ℕ) : ℝ) =
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((a : ℝ) / n - ((a / n : ℕ) : ℝ)) := by ring
        rw [e, abs_mul]
        have h2 : 0 ≤ (a : ℝ) / n - ((a / n : ℕ) : ℝ) := sub_nonneg.mpr Nat.cast_div_le
        have h3 : (a : ℝ) / n - ((a / n : ℕ) : ℝ) ≤ 1 := by
          have hmod := Nat.div_add_mod a n
          have hlt := Nat.mod_lt a hn.1
          have h4 : (a : ℝ) ≤ ((a / n : ℕ) : ℝ) * n + n := by
            have : a ≤ a / n * n + n := by
              have : n * (a / n) = a / n * n := Nat.mul_comm _ _
              omega
            exact_mod_cast this
          rw [sub_le_iff_le_add, div_le_iff₀ hn0]
          linarith
        rw [abs_of_nonneg h2]
        calc |((ArithmeticFunction.moebius n : ℤ) : ℝ)| * ((a : ℝ) / n - ((a / n : ℕ) : ℝ)) ≤ 1 * 1 :=
              mul_le_mul (mv_abs_mu n) h3 h2 (by norm_num)
          _ = 1 := by norm_num
    _ = N := by simp

private lemma mv_harm (K : ℕ) : ∑ k ∈ Ioc 0 (K - 1), (1 : ℝ) / k ≤ 1 + Real.log K := by
  have h1 : ∑ k ∈ Ioc 0 (K - 1), (1 : ℝ) / k ≤ ∑ k ∈ Ioc 0 K, (1 : ℝ) / k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (Nat.sub_le K 1))
      (fun _ _ _ => by positivity)
  have h2 : ∑ k ∈ Ioc 0 K, (1 : ℝ) / k = (harmonic K : ℝ) := by
    rw [harmonic_eq_sum_Icc, mv_Icc]
    push_cast
    simp [one_div]
  rw [h2] at h1
  exact h1.trans (harmonic_le_one_add_log K)

private lemma mv_bound (A c : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hM : ∀ m : ℕ, 2 ≤ m → |∑ d ∈ Ioc 0 m, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
      A * m * Real.exp (-c * Real.sqrt (Real.log m)))
    (N K : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) :
    |∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / n| ≤
      1 / (K * N) + 1 / K + A * (2 + Real.log K) * Real.exp (-c * Real.sqrt (Real.log N)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  generalize he : Real.exp (-c * Real.sqrt (Real.log N)) = e
  have he0 : 0 < e := by rw [← he]; exact Real.exp_pos _
  have hMk : ∀ k ∈ Ioc 0 (K - 1), |∑ n ∈ Ioc 0 (K * N / k), ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
      A * ((K : ℝ) * N / k) * e := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hNk : N ≤ K * N / k := by
      rw [Nat.le_div_iff_mul_le hk.1]
      calc N * k = k * N := Nat.mul_comm N k
        _ ≤ K * N := Nat.mul_le_mul_right N (by omega)
    have h1 := hM (K * N / k) (le_trans hN hNk)
    have h2 : ((K * N / k : ℕ) : ℝ) ≤ (K : ℝ) * N / k := by
      have := Nat.cast_div_le (α := ℝ) (m := K * N) (n := k)
      push_cast at this
      exact this
    have h3 : (N : ℝ) ≤ ((K * N / k : ℕ) : ℝ) := by exact_mod_cast hNk
    have h4 : Real.exp (-c * Real.sqrt (Real.log ((K * N / k : ℕ) : ℝ))) ≤ e := by
      rw [← he]
      apply Real.exp_le_exp.mpr
      have : Real.sqrt (Real.log N) ≤ Real.sqrt (Real.log ((K * N / k : ℕ) : ℝ)) :=
        Real.sqrt_le_sqrt (Real.log_le_log hN0 h3)
      nlinarith
    calc _ ≤ A * ((K * N / k : ℕ) : ℝ) * Real.exp (-c * Real.sqrt (Real.log ((K * N / k : ℕ) : ℝ))) := h1
      _ ≤ A * ((K : ℝ) * N / k) * e := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hA.le) h4 (Real.exp_pos _).le (by positivity)
  have hMN : |∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ A * N * e := by
    have := hM N hN
    rwa [he] at this
  have hsumk : |∑ k ∈ Ioc 0 (K - 1), (∑ n ∈ Ioc 0 (K * N / k), ((ArithmeticFunction.moebius n : ℤ) : ℝ) -
        ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ))| ≤
      A * e * (K * N) * (2 + Real.log K) := by
    calc _ ≤ ∑ k ∈ Ioc 0 (K - 1), |∑ n ∈ Ioc 0 (K * N / k), ((ArithmeticFunction.moebius n : ℤ) : ℝ) -
          ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ioc 0 (K - 1), (A * ((K : ℝ) * N / k) * e + A * N * e) := by
          apply Finset.sum_le_sum
          intro k hk
          exact (abs_sub _ _).trans (add_le_add (hMk k hk) hMN)
      _ = A * e * (K * N) * ∑ k ∈ Ioc 0 (K - 1), (1 : ℝ) / k + ((K - 1 : ℕ) : ℝ) * (A * N * e) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ ≤ A * e * (K * N) * (1 + Real.log K) + K * (A * N * e) := by
          have h1 : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
          gcongr
          exact mv_harm K
      _ = A * e * (K * N) * (2 + Real.log K) := by ring
  have hid := mv_ident N K (by omega) hK
  have hfr := mv_frac N (K * N)
  have hKN : (0 : ℝ) < K * N := by positivity
  have hmain : |((K * N : ℕ) : ℝ) * ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / n| ≤
      N + 1 + A * e * (K * N) * (2 + Real.log K) := by
    have hT : ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ((K * N / n : ℕ) : ℝ) =
        1 - ∑ k ∈ Ioc 0 (K - 1), (∑ n ∈ Ioc 0 (K * N / k), ((ArithmeticFunction.moebius n : ℤ) : ℝ) -
          ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ)) := by linarith
    rw [hT] at hfr
    have h1 := abs_sub_abs_le_abs_sub (((K * N : ℕ) : ℝ) * ∑ n ∈ Ioc 0 N,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) / n) (1 - ∑ k ∈ Ioc 0 (K - 1),
        (∑ n ∈ Ioc 0 (K * N / k), ((ArithmeticFunction.moebius n : ℤ) : ℝ) -
          ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ)))
    have h2 := abs_sub (1 : ℝ) (∑ k ∈ Ioc 0 (K - 1),
        (∑ n ∈ Ioc 0 (K * N / k), ((ArithmeticFunction.moebius n : ℤ) : ℝ) -
          ∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ)))
    rw [abs_one] at h2
    linarith
  push_cast at hmain
  rw [abs_mul, abs_of_pos hKN] at hmain
  rw [← le_div_iff₀' hKN] at hmain
  calc _ ≤ (N + 1 + A * e * (K * N) * (2 + Real.log K)) / (K * N) := hmain
    _ = 1 / (K * N) + 1 / K + A * (2 + Real.log K) * e := by
        field_simp
        ring

end LarsenShiftedCarmichael.P246nMV

open LarsenShiftedCarmichael.P246nMV in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_mvm (A c : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hM : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
      A * y * Real.exp (-c * Real.sqrt (Real.log y))) :
    ∃ A' c' : ℝ, 0 < A' ∧ 0 < c' ∧ ∀ y : ℝ, 2 ≤ y →
      |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / d| ≤
        A' * Real.exp (-c' * Real.sqrt (Real.log y)) := by
  have hM' : ∀ m : ℕ, 2 ≤ m → |∑ d ∈ Finset.Ioc 0 m, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
      A * m * Real.exp (-c * Real.sqrt (Real.log m)) := by
    intro m hm
    have := hM m (by exact_mod_cast hm)
    rwa [Nat.floor_natCast, mv_Icc] at this
  refine ⟨2 + 4 * A, c / 4, by positivity, by positivity, fun y hy => ?_⟩
  have hN2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  rw [mv_Icc]
  generalize hN : ⌊y⌋₊ = N at hN2
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hyN : y ≤ 2 * N := by
    have := Nat.lt_floor_add_one y
    rw [hN] at this
    linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  generalize hu : Real.sqrt (Real.log N) = u
  have hu0 : 0 ≤ u := by rw [← hu]; exact Real.sqrt_nonneg _
  generalize ht : c / 2 * u = t
  have ht0 : 0 ≤ t := by rw [← ht]; positivity
  have hexp1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have hK1 : 1 ≤ ⌈Real.exp t⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]
    linarith)
  generalize hK : ⌈Real.exp t⌉₊ = K at hK1
  have hKt : Real.exp t ≤ K := by rw [← hK]; exact Nat.le_ceil _
  have hKt2 : (K : ℝ) < Real.exp t + 1 := by rw [← hK]; exact Nat.ceil_lt_add_one (by positivity)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hb := mv_bound A c hA hc hM' N K hN2 hK1
  rw [hu] at hb
  have hmt : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hemt : 0 < Real.exp (-t) := Real.exp_pos _
  have h2 : 1 / (K : ℝ) ≤ Real.exp (-t) := by
    rw [div_le_iff₀ hK0]
    nlinarith
  have h1 : 1 / ((K : ℝ) * N) ≤ Real.exp (-t) := by
    refine le_trans ?_ h2
    apply one_div_le_one_div_of_le hK0
    nlinarith
  have hlogK : Real.log K ≤ 1 + t := by
    have h1 : (K : ℝ) ≤ 2 * Real.exp t := by linarith
    have h2 : Real.log K ≤ Real.log (2 * Real.exp t) := Real.log_le_log hK0 h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp] at h2
    have := Real.log_two_lt_d9
    linarith
  have hcu : Real.exp (-c * u) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← ht]
    ring_nf
  have hte : t * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    have h := mul_le_mul_of_nonneg_left (show t ≤ Real.exp t by linarith) hemt.le
    rw [mul_comm (Real.exp (-t)) (Real.exp t), mul_comm (Real.exp t) (Real.exp (-t)), hmt] at h
    linarith
  have hem1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : A * (2 + Real.log K) * Real.exp (-c * u) ≤ 4 * A * Real.exp (-t) := by
    rw [hcu]
    have h4 : (2 + Real.log K) * Real.exp (-t) ≤ 4 := by
      have : (2 + Real.log K) * Real.exp (-t) ≤ (3 + t) * Real.exp (-t) := by
        apply mul_le_mul_of_nonneg_right _ hemt.le
        linarith
      nlinarith
    calc A * (2 + Real.log K) * (Real.exp (-t) * Real.exp (-t))
        = A * ((2 + Real.log K) * Real.exp (-t)) * Real.exp (-t) := by ring
      _ ≤ A * 4 * Real.exp (-t) := by gcongr
      _ = 4 * A * Real.exp (-t) := by ring
  have hfin : |∑ n ∈ Finset.Ioc 0 N, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / n| ≤
      (2 + 4 * A) * Real.exp (-t) := by
    calc _ ≤ 1 / (K * N) + 1 / K + A * (2 + Real.log K) * Real.exp (-c * u) := hb
      _ ≤ Real.exp (-t) + Real.exp (-t) + 4 * A * Real.exp (-t) := by linarith
      _ = (2 + 4 * A) * Real.exp (-t) := by ring
  refine hfin.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  -- (c/4) √log y ≤ t = (c/2) √log N
  have hy0 : 0 < y := by linarith
  have hlogy : Real.log y ≤ 4 * Real.log N := by
    have h1 : Real.log y ≤ Real.log (2 * N) := Real.log_le_log hy0 hyN
    rw [Real.log_mul (by norm_num) hN0.ne'] at h1
    have h2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hNr
    linarith
  have hsq : Real.sqrt (Real.log y) ≤ 2 * u := by
    rw [← hu]
    calc Real.sqrt (Real.log y) ≤ Real.sqrt (4 * Real.log N) := Real.sqrt_le_sqrt hlogy
      _ = 2 * Real.sqrt (Real.log N) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← ht]
  nlinarith
