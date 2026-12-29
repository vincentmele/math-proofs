/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.phi_reciprocal_mean`, Prove2Me theorem 844121e5-a794-5964-8fcc-6d46c8794569
  https://prove2.me/theorems/844121e5-a794-5964-8fcc-6d46c8794569
Submission 20c4bb66-8c8c-4819-b033-088647b82b8b by vincentmele,
  submitted 2026-12-22 22:35 UTC, accepted 2026-12-22 22:36 UTC.
Statement by vincentmele, published 2026-12-22 20:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 22:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_phi_reciprocal_mean`;
  44 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology ArithmeticFunction.zeta

namespace ABCarmichael
namespace PhiAux

private noncomputable def cc (w p : ℕ) : ℝ := if p ∣ w then -1 else 1 / ((p : ℝ) - 1)

private noncomputable def th (w d : ℕ) : ℝ :=
  if Squarefree d then ∏ p ∈ d.primeFactors, cc w p else 0

private noncomputable def hh (w n : ℕ) : ℝ :=
  if n.Coprime w then (n : ℝ) / (n.totient : ℝ) else 0

private noncomputable def thA (w : ℕ) : ArithmeticFunction ℝ :=
  ⟨th w, by simp [th]⟩

private noncomputable def hhA (w : ℕ) : ArithmeticFunction ℝ :=
  ⟨hh w, by simp [hh]⟩

private lemma thA_apply (w d : ℕ) : thA w d = th w d := rfl
private lemma hhA_apply (w d : ℕ) : hhA w d = hh w d := rfl

private lemma thA_mult (w : ℕ) : (thA w).IsMultiplicative := by
  refine ⟨by simp [thA_apply, th], ?_⟩
  intro m n hmn
  simp only [thA_apply, th]
  by_cases hm : Squarefree m
  · by_cases hn : Squarefree n
    · have hmn' : Squarefree (m * n) := Nat.squarefree_mul_iff.2 ⟨hmn, hm, hn⟩
      rw [if_pos hmn', if_pos hm, if_pos hn, hmn.primeFactors_mul,
        Finset.prod_union hmn.disjoint_primeFactors]
    · have : ¬ Squarefree (m * n) := fun h => hn (Nat.squarefree_mul_iff.1 h).2.2
      simp [this, hn]
  · have : ¬ Squarefree (m * n) := fun h => hm (Nat.squarefree_mul_iff.1 h).2.1
    simp [this, hm]

private lemma hhA_mult (w : ℕ) : (hhA w).IsMultiplicative := by
  refine ⟨by simp [hhA_apply, hh], ?_⟩
  intro m n hmn
  simp only [hhA_apply, hh]
  by_cases hm : m.Coprime w
  · by_cases hn : n.Coprime w
    · rw [if_pos (Nat.Coprime.mul_left hm hn), if_pos hm, if_pos hn, Nat.totient_mul hmn]
      push_cast
      rw [mul_div_mul_comm]
    · have : ¬ (m * n).Coprime w := fun h => hn (Nat.coprime_mul_iff_left.1 h).2
      simp [this, hn]
  · have : ¬ (m * n).Coprime w := fun h => hm (Nat.coprime_mul_iff_left.1 h).1
    simp [this, hm]

private lemma th_prime_pow (w p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) : th w (p ^ k) = 0 := by
  unfold th
  rw [if_neg]
  intro h
  have := (Nat.squarefree_pow_iff hp.ne_one (by omega)).1 h
  omega

private lemma th_one (w : ℕ) : th w 1 = 1 := by simp [th]

private lemma th_prime (w p : ℕ) (hp : p.Prime) : th w p = cc w p := by
  unfold th
  rw [if_pos hp.squarefree, Nat.Prime.primeFactors hp]
  simp

private lemma sum_th_divisors (w n : ℕ) :
    ∑ d ∈ n.divisors, th w d = hh w n := by
  have key : thA w * ArithmeticFunction.zeta = hhA w := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      ((thA_mult w).mul ArithmeticFunction.isMultiplicative_zeta.natCast) _ (hhA_mult w)]
    intro p i hp
    rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp only [thA_apply, hhA_apply]
    rcases i with _ | k
    · simp [th, hh]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h0 : ∑ x ∈ Finset.range k, th w (p ^ (x + 1 + 1)) = 0 :=
        Finset.sum_eq_zero fun x _ => th_prime_pow w p _ hp (by omega)
      rw [h0, pow_zero, pow_one, th_prime w p hp, th_one]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      by_cases hpw : p ∣ w
      · have hnc : ¬ (p ^ (k + 1)).Coprime w := fun h =>
          (hp.coprime_iff_not_dvd.1 ((Nat.coprime_pow_left_iff (by omega) _ _).1 h)) hpw
        simp [hh, hnc, cc, hpw]
      · have hc : (p ^ (k + 1)).Coprime w :=
          (Nat.coprime_pow_left_iff (by omega) _ _).2 (hp.coprime_iff_not_dvd.2 hpw)
        simp only [hh, if_pos hc, cc, if_neg hpw]
        rw [Nat.totient_prime_pow hp (by omega)]
        have hne : (p : ℝ) - 1 ≠ 0 := by linarith
        have hne2 : (p : ℝ) ≠ 0 := by linarith
        rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le]
        push_cast
        field_simp
        ring
  have := congrArg (fun f : ArithmeticFunction ℝ => f n) key
  simp only [ArithmeticFunction.coe_mul_zeta_apply, thA_apply, hhA_apply] at this
  exact this


private lemma abs_cc_le_one (w p : ℕ) (hp : p.Prime) : |cc w p| ≤ 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold cc
  split_ifs
  · simp
  · rw [abs_of_pos (by apply div_pos one_pos; linarith), div_le_one (by linarith)]
    linarith

private lemma cc_bound_big (w p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (hw : ¬ p ∣ w) :
    (p : ℝ) ^ 3 * |cc w p| ^ 4 ≤ 1 := by
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  unfold cc
  rw [if_neg hw]
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [abs_of_pos (by positivity), div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
  have key : ∀ s : ℝ, 0 ≤ s → (4 + s + 1) ^ 3 ≤ (4 + s) ^ 4 := by
    intro s hs
    nlinarith [pow_nonneg hs 2, pow_nonneg hs 3, pow_nonneg hs 4]
  have := key ((p : ℝ) - 5) (by linarith)
  have e1 : (4 + ((p : ℝ) - 5) + 1) = p := by ring
  have e2 : (4 + ((p : ℝ) - 5)) = p - 1 := by ring
  rw [e1, e2] at this
  exact this

private def TT (w : ℕ) : Finset ℕ := insert 2 (insert 3 w.primeFactors)

private def C0 (w : ℕ) : ℕ := ∏ p ∈ TT w, p ^ 3

private lemma th_bound4 (w : ℕ) (hw : w ≠ 0) (d : ℕ) :
    (d : ℝ) ^ 3 * |th w d| ^ 4 ≤ (C0 w : ℝ) := by
  by_cases hsq : Squarefree d
  swap
  · simp [th, hsq]
  have hd' : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    push_cast; rfl
  rw [th, if_pos hsq, hd', Finset.abs_prod, ← Finset.prod_pow, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  calc ∏ p ∈ d.primeFactors, ((p : ℝ) ^ 3 * |cc w p| ^ 4)
      ≤ ∏ p ∈ d.primeFactors, (if p ∈ TT w then ((p ^ 3 : ℕ) : ℝ) else 1) := by
        apply Finset.prod_le_prod
        · intro p hp
          positivity
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
          split_ifs with hT
          · push_cast
            have h4 : |cc w p| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_cc_le_one w p hpp)
            nlinarith [pow_pos hppos 3]
          · apply cc_bound_big w p hpp
            · intro h; exact hT (by simp [TT, h])
            · intro h; exact hT (by simp [TT, h])
            · intro h; exact hT (by simp [TT, Nat.mem_primeFactors, hpp, h, hw])
    _ = ((∏ p ∈ d.primeFactors.filter (· ∈ TT w), p ^ 3 : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Finset.prod_filter]
    _ ≤ (C0 w : ℝ) := by
        have : (∏ p ∈ d.primeFactors.filter (· ∈ TT w), p ^ 3 : ℕ) ≤ C0 w := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p hp; exact (Finset.mem_filter.1 hp).2
          · intro p hp _
            have hpp : 0 < p := by
              simp only [TT, Finset.mem_insert, Nat.mem_primeFactors] at hp
              rcases hp with h | h | h
              · omega
              · omega
              · exact h.1.pos
            exact Nat.one_le_pow _ _ hpp
        exact_mod_cast this

private noncomputable def Mc (w : ℕ) : ℝ := (C0 w : ℝ) ^ (1 / 4 : ℝ)

private lemma th_abs_le (w : ℕ) (hw : w ≠ 0) (d : ℕ) (hd : 1 ≤ d) :
    |th w d| ≤ Mc w * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hM : (Mc w) ^ 4 = C0 w := by
    unfold Mc
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hD : ((d : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 = ((d : ℝ) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    have : (-(3 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_neg hd0.le, Real.rpow_natCast]
  have h4 := th_bound4 w hw d
  have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (by unfold Mc; positivity) (by norm_num : (4 : ℕ) ≠ 0),
    mul_pow, hM, hD]
  rw [← div_eq_mul_inv, le_div_iff₀ hd3]
  linarith


private noncomputable def Hn (M : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ)

private lemma Hn_eq (M : ℕ) : Hn M = ((harmonic M : ℚ) : ℝ) := by
  unfold Hn
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

private lemma log_succ_sub_log_le (M : ℕ) (hM : 1 ≤ M) :
    Real.log ((M : ℝ) + 1) - Real.log M ≤ 1 / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← Real.log_div (by positivity) hM0.ne']
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((M : ℝ) + 1) / M by positivity)
  have e : ((M : ℝ) + 1) / M - 1 = 1 / M := by field_simp; ring
  linarith

private lemma harm_est (N d : ℕ) (hd : 1 ≤ d) (hdN : d ≤ N) :
    |Hn (N / d) - (Real.log N - Real.log d + Real.eulerMascheroniConstant)|
      ≤ 2 * (d : ℝ) / N := by
  set M := N / d with hMdef
  have hM1 : 1 ≤ M := Nat.div_pos hdN hd
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hd hdN)
  have hmod : N = d * M + N % d := (Nat.div_add_mod N d).symm
  have hlt : N % d < d := Nat.mod_lt _ hd
  have hxl : (d : ℝ) * M ≤ N := by exact_mod_cast (by omega : d * M ≤ N)
  have hxu : (N : ℝ) < d * (M + 1) := by exact_mod_cast (by nlinarith : N < d * (M + 1))
  -- Euler–Mascheroni bounds
  have e1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant M
  have e2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' M
  have hHn : Hn M = ((harmonic M : ℚ) : ℝ) := Hn_eq M
  have hM0' : M ≠ 0 := by omega
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', hM0', if_false] at e1 e2
  have hl := log_succ_sub_log_le M hM1
  -- log x vs log M
  have hx1 : Real.log M ≤ Real.log N - Real.log d := by
    rw [← Real.log_div hN0.ne' hd0.ne']
    apply Real.log_le_log hM0
    rw [le_div_iff₀ hd0]; linarith
  have hx2 : Real.log N - Real.log d ≤ Real.log ((M : ℝ) + 1) := by
    rw [← Real.log_div hN0.ne' hd0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hd0]; linarith
  have hMN : (N : ℝ) ≤ 2 * d * M := by
    have : (M : ℝ) + 1 ≤ 2 * M := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
      linarith
    nlinarith
  have hfin : 1 / (M : ℝ) ≤ 2 * (d : ℝ) / N := by
    rw [div_le_div_iff₀ hM0 hN0]; linarith
  rw [abs_le]
  constructor <;> linarith


private lemma swap_sum (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g d n
      = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), g d (d * m) := by
  rw [Finset.sum_comm' (t' := Finset.Icc 1 N)
    (s' := fun d => (Finset.Icc 1 N).filter (fun n => d ∣ n))]
  · apply Finset.sum_congr rfl
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    symm
    apply Finset.sum_nbij' (fun m => d * m) (fun n => n / d)
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · exact Nat.mul_pos hd1 hm.1
      · calc d * m ≤ d * (N / d) := Nat.mul_le_mul_left _ hm.2
          _ ≤ N := Nat.mul_div_le N d
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hd1, Nat.div_le_div_right hn.1.2⟩
    · intro m hm
      exact Nat.mul_div_cancel_left m hd1
    · intro n hn
      rw [Finset.mem_filter] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro m hm; rfl
  · intro n d
    simp only [Finset.mem_Icc, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, hdn, hn0⟩
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      exact ⟨⟨⟨h1, h2⟩, hdn⟩, hdpos, by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, hdn⟩, hdpos, hdN⟩
      exact ⟨⟨h1, h2⟩, hdn, by omega⟩

private lemma G_eq (w N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n w), (1 : ℝ) / (Nat.totient n : ℝ)
      = ∑ d ∈ Finset.Icc 1 N, (th w d / d) * Hn (N / d) := by
  have h1 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n w),
      (1 : ℝ) / (Nat.totient n : ℝ)
      = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, th w d / (n : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hφ : (Nat.totient n : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hn1).ne'
    rw [← Finset.sum_div, sum_th_divisors]
    unfold hh
    split_ifs
    · field_simp
    · simp
  rw [h1, swap_sum N (fun d n => th w d / (n : ℝ))]
  apply Finset.sum_congr rfl
  intro d hd
  unfold Hn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
  have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  push_cast
  field_simp


private lemma sum_Icc_eq_range (f : ℕ → ℝ) (h0 : f 0 = 0) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, f d = ∑ d ∈ Finset.range (N + 1), f d := by
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Icc, Finset.mem_range] at *
    omega
  · intro x hx hx'
    simp only [Finset.mem_Icc, Finset.mem_range, not_and] at *
    have : x = 0 := by omega
    subst this
    exact h0

private lemma tail_bound (f : ℕ → ℝ) (K a b : ℝ) (hK : 0 ≤ K) (hb : 0 < b) (hba : b < a)
    (hf : ∀ d : ℕ, |f d| ≤ K * (d : ℝ) ^ (-(1 + a))) :
    Summable f ∧ ∀ N : ℕ, 1 ≤ N →
      |∑' d : ℕ, f (d + (N + 1))|
        ≤ K * (∑' d : ℕ, (d : ℝ) ^ (-(1 + (a - b)))) * (N : ℝ) ^ (-b) := by
  have hs : ∀ s : ℝ, 1 < s → Summable (fun d : ℕ => (d : ℝ) ^ (-s)) := fun s hs =>
    Real.summable_nat_rpow.2 (by linarith)
  have hsum1 : Summable (fun d : ℕ => K * (d : ℝ) ^ (-(1 + a))) :=
    (hs _ (by linarith)).mul_left K
  refine ⟨Summable.of_norm_bounded hsum1 (fun d => by simpa using hf d), ?_⟩
  intro N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs1 : 1 < 1 + (a - b) := by linarith
  have hsum2 := hs _ hs1
  have hpt : ∀ i : ℕ, ‖f (i + (N + 1))‖
      ≤ K * (N : ℝ) ^ (-b) * ((i + (N + 1) : ℕ) : ℝ) ^ (-(1 + (a - b))) := by
    intro i
    have hn0 : (0 : ℝ) < ((i + (N + 1) : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hnN : (N : ℝ) ≤ ((i + (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ i + (N + 1))
    have h1 : ((i + (N + 1) : ℕ) : ℝ) ^ (-(1 + a))
        = ((i + (N + 1) : ℕ) : ℝ) ^ (-(1 + (a - b))) * ((i + (N + 1) : ℕ) : ℝ) ^ (-b) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    have h2 : ((i + (N + 1) : ℕ) : ℝ) ^ (-b) ≤ (N : ℝ) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos hN0 hnN (by linarith)
    have h3 := hf (i + (N + 1))
    rw [Real.norm_eq_abs]
    calc |f (i + (N + 1))| ≤ K * ((i + (N + 1) : ℕ) : ℝ) ^ (-(1 + a)) := h3
      _ = K * (((i + (N + 1) : ℕ) : ℝ) ^ (-b) * ((i + (N + 1) : ℕ) : ℝ) ^ (-(1 + (a - b)))) := by
          rw [h1]; ring
      _ ≤ K * ((N : ℝ) ^ (-b) * ((i + (N + 1) : ℕ) : ℝ) ^ (-(1 + (a - b)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn0.le _)) hK
      _ = K * (N : ℝ) ^ (-b) * ((i + (N + 1) : ℕ) : ℝ) ^ (-(1 + (a - b))) := by ring
  have hsh : Summable (fun i : ℕ => K * (N : ℝ) ^ (-b) *
      ((i + (N + 1) : ℕ) : ℝ) ^ (-(1 + (a - b)))) :=
    ((summable_nat_add_iff (N + 1)).2 hsum2).mul_left _
  have hg := hsh.hasSum
  rw [← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hg hpt).trans ?_
  rw [tsum_mul_left]
  have hle : ∑' i : ℕ, ((i + (N + 1) : ℕ) : ℝ) ^ (-(1 + (a - b)))
      ≤ ∑' d : ℕ, (d : ℝ) ^ (-(1 + (a - b))) := by
    rw [← hsum2.sum_add_tsum_nat_add (N + 1)]
    have : 0 ≤ ∑ i ∈ Finset.range (N + 1), (i : ℝ) ^ (-(1 + (a - b))) :=
      Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  have hnn : 0 ≤ K * (N : ℝ) ^ (-b) := mul_nonneg hK (Real.rpow_nonneg hN0.le _)
  calc K * (N : ℝ) ^ (-b) * ∑' i : ℕ, ((i + (N + 1) : ℕ) : ℝ) ^ (-(1 + (a - b)))
      ≤ K * (N : ℝ) ^ (-b) * ∑' d : ℕ, (d : ℝ) ^ (-(1 + (a - b))) :=
        mul_le_mul_of_nonneg_left hle hnn
    _ = _ := by ring

private lemma Mc_nonneg (w : ℕ) : 0 ≤ Mc w := by unfold Mc; positivity

private noncomputable def f1 (w d : ℕ) : ℝ := th w d / d
private noncomputable def f2 (w d : ℕ) : ℝ := f1 w d * Real.log d

private lemma f1_zero (w : ℕ) : f1 w 0 = 0 := by simp [f1]
private lemma f2_zero (w : ℕ) : f2 w 0 = 0 := by simp [f2, f1_zero]

private lemma f1_bound (w : ℕ) (hw : w ≠ 0) (d : ℕ) :
    |f1 w d| ≤ Mc w * (d : ℝ) ^ (-(1 + 3 / 4 : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [f1_zero, abs_zero]
    have := Mc_nonneg w
    positivity
  · have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have h := th_abs_le w hw d hd
    unfold f1
    rw [abs_div, abs_of_pos hd0]
    have e : (d : ℝ) ^ (-(1 + 3 / 4 : ℝ)) = (d : ℝ) ^ (-(3 / 4 : ℝ)) / d := by
      rw [show -(1 + 3 / 4 : ℝ) = -(3 / 4 : ℝ) + (-1) by ring, Real.rpow_add hd0,
        Real.rpow_neg_one]
      ring
    rw [e, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hd0.le

private lemma f2_bound (w : ℕ) (hw : w ≠ 0) (d : ℕ) :
    |f2 w d| ≤ (8 * Mc w) * (d : ℝ) ^ (-(1 + 5 / 8 : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [f2_zero, abs_zero]
    have := Mc_nonneg w
    positivity
  · have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hlog0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
    have hlog : Real.log d ≤ 8 * (d : ℝ) ^ (1 / 8 : ℝ) := by
      have := Real.log_le_rpow_div hd0.le (show (0 : ℝ) < 1 / 8 by norm_num)
      linarith [show (d : ℝ) ^ (1 / 8 : ℝ) / (1 / 8) = 8 * (d : ℝ) ^ (1 / 8 : ℝ) by ring]
    have h1 := f1_bound w hw d
    unfold f2
    rw [abs_mul, abs_of_nonneg hlog0]
    have e : (d : ℝ) ^ (-(1 + 5 / 8 : ℝ))
        = (d : ℝ) ^ (-(1 + 3 / 4 : ℝ)) * (d : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hd0]; congr 1; ring
    rw [e]
    have hnn : 0 ≤ Mc w * (d : ℝ) ^ (-(1 + 3 / 4 : ℝ)) := by
      have := Mc_nonneg w; positivity
    calc |f1 w d| * Real.log d ≤ (Mc w * (d : ℝ) ^ (-(1 + 3 / 4 : ℝ))) * (8 * (d : ℝ) ^ (1 / 8 : ℝ)) :=
          mul_le_mul h1 hlog hlog0 hnn
      _ = _ := by ring

private noncomputable def Sg : ℝ := ∑' d : ℕ, (d : ℝ) ^ (-(9 / 8 : ℝ))

private lemma Sg_summable : Summable (fun d : ℕ => (d : ℝ) ^ (-(9 / 8 : ℝ))) :=
  Real.summable_nat_rpow.2 (by norm_num)

private lemma Sg_nonneg : 0 ≤ Sg := tsum_nonneg (fun d => Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma partial_th (w : ℕ) (hw : w ≠ 0) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, |th w d| ≤ Mc w * (N : ℝ) ^ (3 / 8 : ℝ) * Sg := by
  have hMc := Mc_nonneg w
  calc ∑ d ∈ Finset.Icc 1 N, |th w d|
      ≤ ∑ d ∈ Finset.Icc 1 N, Mc w * (N : ℝ) ^ (3 / 8 : ℝ) * (d : ℝ) ^ (-(9 / 8 : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [Finset.mem_Icc] at hd
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
        have h := th_abs_le w hw d hd.1
        have h1 : (d : ℝ) ^ (-(3 / 4 : ℝ)) = (d : ℝ) ^ (3 / 8 : ℝ) * (d : ℝ) ^ (-(9 / 8 : ℝ)) := by
          rw [← Real.rpow_add hd0]; congr 1; ring
        have h2 : (d : ℝ) ^ (3 / 8 : ℝ) ≤ (N : ℝ) ^ (3 / 8 : ℝ) :=
          Real.rpow_le_rpow hd0.le (by exact_mod_cast hd.2) (by norm_num)
        calc |th w d| ≤ Mc w * (d : ℝ) ^ (-(3 / 4 : ℝ)) := h
          _ = Mc w * ((d : ℝ) ^ (3 / 8 : ℝ) * (d : ℝ) ^ (-(9 / 8 : ℝ))) := by rw [h1]
          _ ≤ Mc w * ((N : ℝ) ^ (3 / 8 : ℝ) * (d : ℝ) ^ (-(9 / 8 : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hd0.le _)) hMc
          _ = _ := by ring
    _ = Mc w * (N : ℝ) ^ (3 / 8 : ℝ) * ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(9 / 8 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ Mc w * (N : ℝ) ^ (3 / 8 : ℝ) * Sg := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Sg_summable.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)


private noncomputable def err (N d : ℕ) : ℝ :=
  Hn (N / d) - (Real.log N - Real.log d + Real.eulerMascheroniConstant)

private lemma R1_bound (w : ℕ) (hw : w ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, f1 w d * err N d| ≤ 2 * Mc w * Sg * (N : ℝ) ^ (-(5 / 8 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ d ∈ Finset.Icc 1 N, |f1 w d * err N d| ≤ |th w d| * (2 / N) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have he := harm_est N d hd.1 hd.2
    unfold err
    rw [abs_mul]
    have : |f1 w d| = |th w d| / d := by unfold f1; rw [abs_div, abs_of_pos hd0]
    rw [this]
    calc |th w d| / d * |Hn (N / d) - (Real.log N - Real.log d + Real.eulerMascheroniConstant)|
        ≤ |th w d| / d * (2 * d / N) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = |th w d| * (2 / N) := by field_simp
  calc |∑ d ∈ Finset.Icc 1 N, f1 w d * err N d|
      ≤ ∑ d ∈ Finset.Icc 1 N, |f1 w d * err N d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 N, |th w d| * (2 / N) := Finset.sum_le_sum hterm
    _ = (∑ d ∈ Finset.Icc 1 N, |th w d|) * (2 / N) := by rw [Finset.sum_mul]
    _ ≤ (Mc w * (N : ℝ) ^ (3 / 8 : ℝ) * Sg) * (2 / N) :=
        mul_le_mul_of_nonneg_right (partial_th w hw N) (by positivity)
    _ = 2 * Mc w * Sg * (N : ℝ) ^ (-(5 / 8 : ℝ)) := by
        have : (N : ℝ) ^ (-(5 / 8 : ℝ)) = (N : ℝ) ^ (3 / 8 : ℝ) / N := by
          rw [show -(5 / 8 : ℝ) = 3 / 8 + (-1) by ring, Real.rpow_add hN0, Real.rpow_neg_one]
          ring
        rw [this]; ring

set_option maxHeartbeats 1000000 in
private theorem main_N (w : ℕ) (hw : w ≠ 0) :
    ∃ κ γ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n w),
          (1 : ℝ) / (Nat.totient n : ℝ)) - (κ * Real.log N + γ)| ≤ C * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hMc := Mc_nonneg w
  obtain ⟨hs1, ht1⟩ := tail_bound (f1 w) (Mc w) (3 / 4) (5 / 8) hMc (by norm_num) (by norm_num)
    (fun d => by simpa using f1_bound w hw d)
  obtain ⟨hs2, ht2⟩ := tail_bound (f2 w) (8 * Mc w) (5 / 8) (1 / 2) (by positivity) (by norm_num)
    (by norm_num) (fun d => by simpa using f2_bound w hw d)
  have e1 : (1 + (3 / 4 - 5 / 8 : ℝ)) = 9 / 8 := by norm_num
  have e2 : (1 + (5 / 8 - 1 / 2 : ℝ)) = 9 / 8 := by norm_num
  simp only [e1] at ht1
  simp only [e2] at ht2
  have hγ1 := Real.eulerMascheroniConstant_lt_two_thirds
  have hγ0 : 0 < Real.eulerMascheroniConstant := lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  set κ := ∑' d, f1 w d with hκ
  set L := ∑' d, f2 w d with hL
  refine ⟨κ, Real.eulerMascheroniConstant * κ - L, 19 * Mc w * Sg, ?_⟩
  intro N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set γE := Real.eulerMascheroniConstant with hγE
  set T1 := ∑' d, f1 w (d + (N + 1)) with hT1
  set T2 := ∑' d, f2 w (d + (N + 1)) with hT2
  set S1 := ∑ d ∈ Finset.Icc 1 N, f1 w d with hS1
  set S2 := ∑ d ∈ Finset.Icc 1 N, f2 w d with hS2
  set R1 := ∑ d ∈ Finset.Icc 1 N, f1 w d * err N d with hR1
  have hS1' : S1 = κ - T1 := by
    have := hs1.sum_add_tsum_nat_add (N + 1)
    rw [hS1, sum_Icc_eq_range _ (f1_zero w)]
    linarith
  have hS2' : S2 = L - T2 := by
    have := hs2.sum_add_tsum_nat_add (N + 1)
    rw [hS2, sum_Icc_eq_range _ (f2_zero w)]
    linarith
  have hG : ∑ d ∈ Finset.Icc 1 N, f1 w d * Hn (N / d)
      = (Real.log N + γE) * S1 - S2 + R1 := by
    have : ∀ d ∈ Finset.Icc 1 N, f1 w d * Hn (N / d)
        = ((Real.log N + γE) * f1 w d - f2 w d) + f1 w d * err N d := by
      intro d _
      unfold f2 err
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have hmain : (∑ d ∈ Finset.Icc 1 N, f1 w d * Hn (N / d)) - (κ * Real.log N + (γE * κ - L))
      = -((Real.log N + γE) * T1) + T2 + R1 := by
    rw [hG, hS1', hS2']; ring
  have hGe : ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n w),
      (1 : ℝ) / (Nat.totient n : ℝ) = ∑ d ∈ Finset.Icc 1 N, f1 w d * Hn (N / d) := G_eq w N
  rw [hGe, hmain]
  -- bounds
  have hP58 : (N : ℝ) ^ (-(5 / 8 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hmix : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (-(5 / 8 : ℝ)) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hN0]; congr 1; norm_num
  have hP0 : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hN0.le _
  have hQ1 : 1 ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hlogN : Real.log N ≤ 8 * (N : ℝ) ^ (1 / 8 : ℝ) := by
    have := Real.log_le_rpow_div hN0.le (show (0 : ℝ) < 1 / 8 by norm_num)
    linarith [show (N : ℝ) ^ (1 / 8 : ℝ) / (1 / 8) = 8 * (N : ℝ) ^ (1 / 8 : ℝ) by ring]
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hA : 0 ≤ Real.log N + γE := by linarith
  have hA2 : Real.log N + γE ≤ 9 * (N : ℝ) ^ (1 / 8 : ℝ) := by linarith
  have hT1b : |T1| ≤ Mc w * Sg * (N : ℝ) ^ (-(5 / 8 : ℝ)) := ht1 N hN
  have hT2b : |T2| ≤ 8 * Mc w * Sg * (N : ℝ) ^ (-(1 / 2 : ℝ)) := ht2 N hN
  have hR1b := R1_bound w hw N hN
  have hSg := Sg_nonneg
  have hT5 : 0 ≤ (N : ℝ) ^ (-(5 / 8 : ℝ)) := Real.rpow_nonneg hN0.le _
  have hX : |(Real.log N + γE) * T1| ≤ 9 * Mc w * Sg * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_nonneg hA]
    calc (Real.log N + γE) * |T1|
        ≤ (9 * (N : ℝ) ^ (1 / 8 : ℝ)) * (Mc w * Sg * (N : ℝ) ^ (-(5 / 8 : ℝ))) :=
          mul_le_mul hA2 hT1b (abs_nonneg _) (by positivity)
      _ = 9 * Mc w * Sg * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (-(5 / 8 : ℝ))) := by ring
      _ = _ := by rw [hmix]
  have hR1c : |R1| ≤ 2 * Mc w * Sg * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
    hR1b.trans (mul_le_mul_of_nonneg_left hP58 (by positivity))
  have hX' := abs_le.1 hX
  have hT2' := abs_le.1 hT2b
  have hR1' := abs_le.1 hR1c
  rw [abs_le]
  constructor <;> linarith [hX'.1, hX'.2, hT2'.1, hT2'.2, hR1'.1, hR1'.2]


private lemma G_unbounded (w : ℕ) (hw : 1 ≤ w) (B : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ B < ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n w),
      (1 : ℝ) / (Nat.totient n : ℝ) := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hT := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨K, hK1, hK⟩ := ((Filter.eventually_ge_atTop 1).and
    (hT.eventually (Filter.eventually_gt_atTop (B * w)))).exists
  refine ⟨K * w, by nlinarith, ?_⟩
  have hinj : Set.InjOn (fun k : ℕ => 1 + k * w) (Finset.range K : Set ℕ) := by
    intro a _ b _ h
    have : a * w = b * w := by simpa using h
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have hsub : (Finset.range K).image (fun k : ℕ => 1 + k * w) ⊆
      (Finset.Icc 1 (K * w)).filter (fun n : ℕ => Nat.Coprime n w) := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have : (k + 1) * w ≤ K * w := Nat.mul_le_mul_right _ hk
      nlinarith
    · rw [Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left _
  have h1 : (∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1)) / w
      ≤ ∑ k ∈ Finset.range K, (1 : ℝ) / (Nat.totient (1 + k * w) : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro k _
    have hφ : 0 < Nat.totient (1 + k * w) := Nat.totient_pos.2 (by omega)
    have hle : Nat.totient (1 + k * w) ≤ (k + 1) * w := by
      calc Nat.totient (1 + k * w) ≤ 1 + k * w := Nat.totient_le _
        _ ≤ (k + 1) * w := by nlinarith
    have hle' : (Nat.totient (1 + k * w) : ℝ) ≤ ((k : ℝ) + 1) * w := by exact_mod_cast hle
    have hφ' : (0 : ℝ) < Nat.totient (1 + k * w) := by exact_mod_cast hφ
    rw [div_div]
    exact one_div_le_one_div_of_le hφ' hle'
  have h2 : ∑ k ∈ Finset.range K, (1 : ℝ) / (Nat.totient (1 + k * w) : ℝ)
      ≤ ∑ n ∈ (Finset.Icc 1 (K * w)).filter (fun n : ℕ => Nat.Coprime n w),
        (1 : ℝ) / (Nat.totient n : ℝ) := by
    calc ∑ k ∈ Finset.range K, (1 : ℝ) / (Nat.totient (1 + k * w) : ℝ)
        = ∑ n ∈ (Finset.range K).image (fun k : ℕ => 1 + k * w),
            (1 : ℝ) / (Nat.totient n : ℝ) := (Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (Nat.totient n : ℝ)) hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h3 : B < (∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1)) / w := by
    rw [lt_div_iff₀ hw0]; exact hK
  linarith


end PhiAux

private theorem p186_phi_reciprocal_mean_main (w : ℕ) (hw : 1 ≤ w) :
    ∃ κ γ C : ℝ, 0 < κ ∧ ∀ t : ℝ, 1 ≤ t →
      |(∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => Nat.Coprime n w),
          (1 : ℝ) / (Nat.totient n : ℝ)) - (κ * Real.log t + γ)| ≤ C * t ^ (-(1 : ℝ) / 2) := by
  obtain ⟨κ, γ, C, hmain⟩ := PhiAux.main_N w (by omega)
  have hκ : 0 < κ := by
    by_contra hneg
    have hneg := not_lt.1 hneg
    obtain ⟨N, hN, hB⟩ := PhiAux.G_unbounded w hw (γ + |C|)
    have h := hmain N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hP : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    have hP0 : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hN0.le _
    have hCP : C * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |C| := by
      calc C * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |C| * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) hP0
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hP (abs_nonneg _)
        _ = |C| := mul_one _
    have := (abs_le.1 h).2
    nlinarith [mul_nonneg (neg_nonneg.2 hneg) hlog]
  refine ⟨κ, γ, 2 * |C| + 2 * κ, hκ, ?_⟩
  intro t ht
  set N := ⌊t⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.le_floor (by simpa using ht)
  have hNt : (N : ℝ) ≤ t := Nat.floor_le (by linarith)
  have htN : t < N + 1 := Nat.lt_floor_add_one t
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have ht2N : t ≤ 2 * N := by linarith
  have h := hmain N hN
  -- log t - log N
  have hl1 : Real.log N ≤ Real.log t := Real.log_le_log hN0 hNt
  have hl2 : Real.log t - Real.log N ≤ 1 / N := by
    rw [← Real.log_div ht0.ne' hN0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < t / N by positivity)
    have e : t / N - 1 ≤ 1 / N := by
      rw [div_sub_one hN0.ne', div_le_div_iff_of_pos_right hN0]; linarith
    linarith
  -- comparisons of powers
  have hq : (t : ℝ) ^ (-(1 : ℝ) / 2) = t ^ (-(1 / 2 : ℝ)) := by congr 1; ring
  rw [hq]
  have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (-1 : ℝ) ≤ -(1 / 2) by norm_num)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hNP : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
    have h1 : (2 * (N : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht0 ht2N (by norm_num)
    rw [Real.mul_rpow (by norm_num) hN0.le] at h1
    have hP0 : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hN0.le _
    nlinarith
  have hinvt : 1 / t ≤ t ^ (-(1 / 2 : ℝ)) := by
    have := Real.rpow_le_rpow_of_exponent_le ht (show (-1 : ℝ) ≤ -(1 / 2) by norm_num)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hinvN : 1 / (N : ℝ) ≤ 2 * (1 / t) := by
    rw [div_le_iff₀ hN0]
    have : 1 / t * t = 1 := by field_simp
    nlinarith
  have hCN : C * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * |C| * t ^ (-(1 / 2 : ℝ)) := by
    calc C * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |C| * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hN0.le _)
      _ ≤ |C| * (2 * t ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hNP (abs_nonneg _)
      _ = 2 * |C| * t ^ (-(1 / 2 : ℝ)) := by ring
  have hκl : κ * (Real.log t - Real.log N) ≤ 2 * κ * t ^ (-(1 / 2 : ℝ)) := by
    calc κ * (Real.log t - Real.log N) ≤ κ * (1 / N) := mul_le_mul_of_nonneg_left hl2 hκ.le
      _ ≤ κ * (2 * (1 / t)) := mul_le_mul_of_nonneg_left hinvN hκ.le
      _ ≤ κ * (2 * t ^ (-(1 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hκ.le; linarith
      _ = 2 * κ * t ^ (-(1 / 2 : ℝ)) := by ring
  have hκnn : 0 ≤ κ * (Real.log t - Real.log N) := mul_nonneg hκ.le (by linarith)
  have hh := abs_le.1 h
  rw [abs_le]
  constructor <;> nlinarith [hh.1, hh.2]

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_phi_reciprocal_mean (w : ℕ) (hw : 1 ≤ w) :
    ∃ κ γ C : ℝ, 0 < κ ∧ ∀ t : ℝ, 1 ≤ t →
      |(∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n : ℕ => Nat.Coprime n w),
          (1 : ℝ) / (Nat.totient n : ℝ)) - (κ * Real.log t + γ)| ≤ C * t ^ (-(1 : ℝ) / 2) :=
  ABCarmichael.p186_phi_reciprocal_mean_main w hw
