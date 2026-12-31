/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_tau_sum`, Prove2Me theorem 33ce6dc9-dbd0-5087-b931-cbd101b97a3a
  https://prove2.me/theorems/33ce6dc9-dbd0-5087-b931-cbd101b97a3a
Submission eff65df1-271e-4570-9c3b-f4152dcedae3 by vincentmele,
  submitted 2026-12-30 04:37 UTC, accepted 2026-12-30 04:39 UTC.
Statement by vincentmele, published 2026-12-30 04:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_tau_sum`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! `∑_{q ≤ Q, q squarefree} j^{ω(q)} ≤ Q (1 + log Q)^j`, by induction on `j` through
`(j+1)^{ω(n)} = ∑_{d ∣ n} j^{ω(d)}` for squarefree `n` and the harmonic bound `H_N ≤ 1 + log N`. -/

namespace LarsenShiftedCarmichael.P246nTS

open Finset

/-- `j^{ω(n)}` on squarefree `n`, `0` elsewhere. -/
private noncomputable def ts_F (j n : ℕ) : ℝ := if Squarefree n then (j : ℝ) ^ n.primeFactors.card else 0

private lemma ts_F_nonneg (j n : ℕ) : 0 ≤ ts_F j n := by
  unfold ts_F
  split_ifs <;> positivity

private lemma ts_F_sq {j n : ℕ} (h : Squarefree n) : ts_F j n = (j : ℝ) ^ n.primeFactors.card := by
  unfold ts_F
  rw [if_pos h]

private lemma ts_F_nsq {j n : ℕ} (h : ¬ Squarefree n) : ts_F j n = 0 := by
  unfold ts_F
  rw [if_neg h]

/-- `(j+1)^{ω(n)} ≤ ∑_{d ∣ n} j^{ω(d)}` for squarefree `n` (in fact equality). -/
private lemma ts_div_sum (j n : ℕ) (hn : Squarefree n) :
    ((j + 1 : ℕ) : ℝ) ^ n.primeFactors.card ≤ ∑ d ∈ n.divisors, (j : ℝ) ^ d.primeFactors.card := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have himg : n.primeFactors.powerset.image (fun T => ∏ p ∈ T, p) ⊆ n.divisors := by
    intro d hd
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_powerset] at hT
    rw [Nat.mem_divisors]
    refine ⟨?_, hn0⟩
    calc ∏ p ∈ T, p ∣ ∏ p ∈ n.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hT
      _ = n := Nat.prod_primeFactors_of_squarefree hn
  have hpr : ∀ T ∈ n.primeFactors.powerset, ∀ p ∈ T, p.Prime := fun T hT p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro T hT T' hT' h
    rw [← Nat.primeFactors_prod (hpr T hT), ← Nat.primeFactors_prod (hpr T' hT')]
    exact congrArg Nat.primeFactors h
  calc ((j + 1 : ℕ) : ℝ) ^ n.primeFactors.card = ∑ T ∈ n.primeFactors.powerset, (j : ℝ) ^ T.card := by
        have := Finset.sum_pow_mul_eq_add_pow (j : ℝ) 1 n.primeFactors
        simp only [one_pow, mul_one] at this
        rw [this]
        push_cast
        ring
    _ = ∑ T ∈ n.primeFactors.powerset, (j : ℝ) ^ (∏ p ∈ T, p).primeFactors.card := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [Nat.primeFactors_prod (hpr T hT)]
    _ = ∑ d ∈ n.primeFactors.powerset.image (fun T => ∏ p ∈ T, p), (j : ℝ) ^ d.primeFactors.card := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ d ∈ n.divisors, (j : ℝ) ^ d.primeFactors.card :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)

/-- `∑_{n ≤ N} ∑_{de = n} g(d) h(e) ≤ (∑_{d ≤ N} g(d)) (∑_{e ≤ N} h(e))` for nonnegative `g`, `h`. -/
private lemma ts_conv (g h : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (hh : ∀ n, 0 ≤ h n) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, g x.1 * h x.2 ≤
      (∑ d ∈ Ioc 0 N, g d) * (∑ e ∈ Ioc 0 N, h e) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ x ∈ (Ioc 0 N ×ˢ Ioc 0 N).filter (fun x : ℕ × ℕ => x.1 * x.2 ≤ N),
      x.1 * x.2 ∈ Ioc 0 N := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hx
    simp only [Finset.mem_Ioc]
    exact ⟨Nat.mul_pos hx.1.1.1 hx.1.2.1, hx.2⟩
  calc ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, g x.1 * h x.2
      = ∑ n ∈ Ioc 0 N, ∑ x ∈ ((Ioc 0 N ×ˢ Ioc 0 N).filter (fun x : ℕ × ℕ => x.1 * x.2 ≤ N)).filter
          (fun x : ℕ × ℕ => x.1 * x.2 = n), g x.1 * h x.2 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.mem_Ioc] at hn
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal]
        constructor
        · rintro ⟨hx, -⟩
          have h1 : x.1 ≠ 0 := by
            rintro h
            rw [h, zero_mul] at hx
            omega
          have h2 : x.2 ≠ 0 := by
            rintro h
            rw [h, mul_zero] at hx
            omega
          have h3 : x.1 ≤ x.1 * x.2 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2)
          have h4 : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
          refine ⟨⟨⟨⟨Nat.pos_of_ne_zero h1, by omega⟩, Nat.pos_of_ne_zero h2, by omega⟩, by omega⟩, hx⟩
        · rintro ⟨-, h6⟩
          exact ⟨h6, by omega⟩
    _ = ∑ x ∈ (Ioc 0 N ×ˢ Ioc 0 N).filter (fun x : ℕ × ℕ => x.1 * x.2 ≤ N), g x.1 * h x.2 :=
        Finset.sum_fiberwise_of_maps_to hmaps _
    _ ≤ ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N, g x.1 * h x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => mul_nonneg (hg _) (hh _))

private lemma ts_point (j n : ℕ) (hn : 0 < n) :
    ts_F (j + 1) n / n ≤ ∑ x ∈ n.divisorsAntidiagonal, (ts_F j x.1 / x.1) * (1 / (x.2 : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ x ∈ n.divisorsAntidiagonal, (ts_F j x.1 / x.1) * (1 / (x.2 : ℝ)) =
      ∑ x ∈ n.divisorsAntidiagonal, ts_F j x.1 / n := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx1 : (x.1 : ℝ) * x.2 = n := by exact_mod_cast hx.1
    have hx10 : (x.1 : ℝ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hx1
      linarith
    have hx20 : (x.2 : ℝ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hx1
      linarith
    rw [← hx1]
    field_simp
  rw [h1, Nat.sum_divisorsAntidiagonal (fun a _ => ts_F j a / n), ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hn'.le
  by_cases hsq : Squarefree n
  · rw [ts_F_sq hsq]
    refine (ts_div_sum j n hsq).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro d hd
    rw [ts_F_sq (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]
  · rw [ts_F_nsq hsq]
    exact Finset.sum_nonneg (fun d _ => ts_F_nonneg j d)

private lemma ts_S (j N : ℕ) : ∑ n ∈ Ioc 0 N, ts_F j n / n ≤ (∑ n ∈ Ioc 0 N, (1 : ℝ) / n) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero]
    calc ∑ n ∈ Ioc 0 N, ts_F 0 n / n ≤ ∑ n ∈ Ioc 0 N, (if n = 1 then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_Ioc] at hn
          by_cases h1 : n = 1
          · subst h1
            rw [ts_F_sq squarefree_one]
            simp
          · rw [if_neg h1]
            by_cases hsq : Squarefree n
            · rw [ts_F_sq hsq]
              have hne : n.primeFactors.card ≠ 0 := by
                rw [Ne, Finset.card_eq_zero, Nat.primeFactors_eq_empty]
                omega
              rw [Nat.cast_zero, zero_pow hne, zero_div]
            · rw [ts_F_nsq hsq, zero_div]
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> norm_num
  | succ j ih =>
    calc ∑ n ∈ Ioc 0 N, ts_F (j + 1) n / n
        ≤ ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, (ts_F j x.1 / x.1) * (1 / (x.2 : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          exact ts_point j n (Finset.mem_Ioc.mp hn).1
      _ ≤ (∑ d ∈ Ioc 0 N, ts_F j d / d) * (∑ e ∈ Ioc 0 N, (1 : ℝ) / e) :=
          ts_conv (fun d => ts_F j d / d) (fun e => (1 : ℝ) / e)
            (fun n => div_nonneg (ts_F_nonneg j n) (Nat.cast_nonneg n)) (fun n => by positivity) N
      _ ≤ (∑ n ∈ Ioc 0 N, (1 : ℝ) / n) ^ j * (∑ e ∈ Ioc 0 N, (1 : ℝ) / e) := by
          gcongr
      _ = (∑ n ∈ Ioc 0 N, (1 : ℝ) / n) ^ (j + 1) := by ring

end LarsenShiftedCarmichael.P246nTS

open LarsenShiftedCarmichael.P246nTS in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_tau_sum (j : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) :
    ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree, (j : ℝ) ^ q.primeFactors.card ≤
      Q * (1 + Real.log Q) ^ j := by
  have hN1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by exact_mod_cast hQ)
  have hNQ : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le (by linarith)
  have hN0 : (0 : ℝ) < ⌊Q⌋₊ := by exact_mod_cast hN1
  have hIcc : Finset.Icc 1 ⌊Q⌋₊ = Finset.Ioc 0 ⌊Q⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [Finset.sum_filter, hIcc]
  have h1 : ∑ q ∈ Finset.Ioc 0 ⌊Q⌋₊, (if Squarefree q then (j : ℝ) ^ q.primeFactors.card else 0) ≤
      (⌊Q⌋₊ : ℝ) * ∑ q ∈ Finset.Ioc 0 ⌊Q⌋₊, ts_F j q / q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hq' := Finset.mem_Ioc.mp hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq'.1
    have hqN : (q : ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast hq'.2
    have hF := ts_F_nonneg j q
    change ts_F j q ≤ (⌊Q⌋₊ : ℝ) * (ts_F j q / q)
    rw [← mul_div_assoc, le_div_iff₀ hq0]
    nlinarith
  have h2 := ts_S j ⌊Q⌋₊
  have hH : ∑ n ∈ Finset.Ioc 0 ⌊Q⌋₊, (1 : ℝ) / n ≤ 1 + Real.log Q := by
    have : ∑ n ∈ Finset.Ioc 0 ⌊Q⌋₊, (1 : ℝ) / n = (harmonic ⌊Q⌋₊ : ℝ) := by
      rw [harmonic_eq_sum_Icc, hIcc]
      push_cast
      simp [one_div]
    rw [this]
    calc (harmonic ⌊Q⌋₊ : ℝ) ≤ 1 + Real.log ⌊Q⌋₊ := harmonic_le_one_add_log _
      _ ≤ 1 + Real.log Q := by
          have := Real.log_le_log hN0 hNQ
          linarith
  have hH0 : 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊Q⌋₊, (1 : ℝ) / n := Finset.sum_nonneg (fun _ _ => by positivity)
  calc ∑ q ∈ Finset.Ioc 0 ⌊Q⌋₊, (if Squarefree q then (j : ℝ) ^ q.primeFactors.card else 0)
      ≤ (⌊Q⌋₊ : ℝ) * ∑ q ∈ Finset.Ioc 0 ⌊Q⌋₊, ts_F j q / q := h1
    _ ≤ (⌊Q⌋₊ : ℝ) * (∑ n ∈ Finset.Ioc 0 ⌊Q⌋₊, (1 : ℝ) / n) ^ j := by gcongr
    _ ≤ Q * (1 + Real.log Q) ^ j := by gcongr
