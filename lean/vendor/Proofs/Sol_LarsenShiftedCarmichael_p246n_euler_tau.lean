/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_euler_tau`, Prove2Me theorem 3878362b-b2da-5885-9a54-eb7efe9f5410
  https://prove2.me/theorems/3878362b-b2da-5885-9a54-eb7efe9f5410
Submission b580ea7e-3923-499c-abcf-c2692552e740 by vincentmele,
  submitted 2026-12-30 04:59 UTC, accepted 2026-12-30 05:01 UTC.
Statement by vincentmele, published 2026-12-30 04:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:01 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_euler_tau`;
  21 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! A multiplicative `a` with local factors `∏_i (1 − T^{d_i})⁻¹`, `∑ d_i ≤ s`, satisfies `0 ≤ a ≤ τ_s`
(`τ_s = ζ^s`), hence `∑_{n ≤ Y} a(n)/n ≤ (1 + log Y)^s` and `∑_{n ≤ Y} |(μ ∗ a)(n)| ≤ Y (1 + log Y)^s`. -/

namespace LarsenShiftedCarmichael.P246nET

open Finset ArithmeticFunction

/-- The `k`-fold divisor function `τ_k = ζ^k`, real-valued. -/
private noncomputable abbrev et_Z : ArithmeticFunction ℝ := ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)

private lemma et_pow_succ_apply (k n : ℕ) : (et_Z ^ (k + 1)) n = ∑ i ∈ n.divisors, (et_Z ^ k) i := by
  rw [pow_succ, coe_mul_zeta_apply]

private lemma et_pow_nonneg (k n : ℕ) : 0 ≤ (et_Z ^ k) n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [et_pow_succ_apply]
    exact Finset.sum_nonneg fun i _ => ih i

private lemma et_pow_le_succ (k n : ℕ) (hn : n ≠ 0) : (et_Z ^ k) n ≤ (et_Z ^ (k + 1)) n := by
  rw [et_pow_succ_apply]
  exact Finset.single_le_sum (f := fun i => (et_Z ^ k) i) (fun i _ => et_pow_nonneg k i)
    (Nat.mem_divisors_self n hn)

private lemma et_pow_mono {g s : ℕ} (h : g ≤ s) (n : ℕ) (hn : n ≠ 0) : (et_Z ^ g) n ≤ (et_Z ^ s) n := by
  induction s, h using Nat.le_induction with
  | base => exact le_refl _
  | succ s _ ih => exact ih.trans (et_pow_le_succ s n hn)

private lemma et_pow_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (et_Z ^ (k + 1)) (p ^ e) = ∑ j ∈ range (e + 1), (et_Z ^ k) (p ^ j) := by
  rw [et_pow_succ_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

/-- The solutions of `∑ x_i d_i = e`, as a finset. -/
private def et_sol (g : ℕ) (d : Fin g → ℕ) (e : ℕ) : Finset (Fin g → ℕ) :=
  (Fintype.piFinset fun _ => range (e + 1)).filter (fun x => ∑ i, x i * d i = e)

private lemma et_mem_sol {g : ℕ} {d : Fin g → ℕ} (hd : ∀ i, 1 ≤ d i) {e : ℕ} {x : Fin g → ℕ} :
    x ∈ et_sol g d e ↔ ∑ i, x i * d i = e := by
  unfold et_sol
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc x i ≤ x i * d i := Nat.le_mul_of_pos_right _ (hd i)
      _ ≤ ∑ j, x j * d j :=
          Finset.single_le_sum (f := fun j => x j * d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = e := h

private lemma et_card_sol {g : ℕ} {d : Fin g → ℕ} (hd : ∀ i, 1 ≤ d i) (e : ℕ) :
    Nat.card {x : Fin g → ℕ // ∑ i, x i * d i = e} = (et_sol g d e).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (et_mem_sol hd).symm)

private lemma et_fiber {g : ℕ} (d : Fin (g + 1) → ℕ) (hd : ∀ i, 1 ≤ d i) (e t : ℕ) :
    ((et_sol (g + 1) d e).filter (fun x => x 0 = t)).card =
      if t * d 0 ≤ e then (et_sol g (Fin.tail d) (e - t * d 0)).card else 0 := by
  have hd' : ∀ i, 1 ≤ Fin.tail d i := fun i => hd i.succ
  split_ifs with ht
  · apply Finset.card_nbij' (fun x => Fin.tail x) (fun y => Fin.cons t y)
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, et_mem_sol hd, Fin.sum_univ_succ] at hx
      rw [Finset.mem_coe, et_mem_sol hd']
      obtain ⟨hx1, hx0⟩ := hx
      rw [hx0] at hx1
      simp only [Fin.tail]
      omega
    · intro y hy
      rw [Finset.mem_coe, et_mem_sol hd'] at hy
      rw [Finset.mem_coe, Finset.mem_filter, et_mem_sol hd, Fin.sum_univ_succ]
      refine ⟨?_, Fin.cons_zero _ _⟩
      simp only [Fin.cons_zero, Fin.cons_succ]
      simp only [Fin.tail] at hy
      omega
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [← hx.2]
      exact Fin.cons_self_tail x
    · intro y _
      exact Fin.tail_cons _ _
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hx0
    rw [et_mem_sol hd, Fin.sum_univ_succ, hx0] at hx
    omega

private lemma et_sum_shift (e d0 : ℕ) (hd0 : 1 ≤ d0) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∑ t ∈ range (e + 1), (if t * d0 ≤ e then F (e - t * d0) else 0) ≤ ∑ j ∈ range (e + 1), F j := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun t => e - t * d0) ((range (e + 1)).filter (fun t => t * d0 ≤ e) : Set ℕ) := by
    intro t ht t' ht' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht ht'
    have h1 : t * d0 = t' * d0 := by simp only at h; omega
    exact Nat.eq_of_mul_eq_mul_right hd0 h1
  rw [← Finset.sum_image (f := F) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hF j)
  intro j hj
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hj
  rw [Finset.mem_range]
  omega

private lemma et_local {p : ℕ} (hp : p.Prime) : ∀ (g : ℕ) (d : Fin g → ℕ), (∀ i, 1 ≤ d i) → ∀ e : ℕ,
    ((et_sol g d e).card : ℝ) ≤ (et_Z ^ g) (p ^ e) := by
  intro g
  induction g with
  | zero =>
    intro d hd e
    rw [pow_zero, one_apply]
    by_cases he : e = 0
    · subst he
      rw [if_pos (pow_zero p)]
      have : (et_sol 0 d 0).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x _ y _
        exact Subsingleton.elim x y
      exact_mod_cast this
    · have h1 : p ^ e ≠ 1 := by
        intro h
        exact he ((Nat.pow_eq_one.mp h).resolve_left hp.one_lt.ne')
      rw [if_neg h1]
      have : et_sol 0 d e = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [et_mem_sol hd, Finset.univ_eq_empty, Finset.sum_empty] at hx
        exact he hx.symm
      rw [this, Finset.card_empty, Nat.cast_zero]
  | succ g ih =>
    intro d hd e
    rw [et_pow_prime_pow g hp e]
    have hmaps : ((et_sol (g + 1) d e : Set (Fin (g + 1) → ℕ))).MapsTo (fun x => x 0) (range (e + 1)) := by
      intro x hx
      exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1) 0
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    have hd' : ∀ i, 1 ≤ Fin.tail d i := fun i => hd i.succ
    calc ∑ t ∈ range (e + 1), (((et_sol (g + 1) d e).filter (fun x => x 0 = t)).card : ℝ)
        = ∑ t ∈ range (e + 1),
            (if t * d 0 ≤ e then ((et_sol g (Fin.tail d) (e - t * d 0)).card : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [et_fiber d hd e t]
          split_ifs <;> simp
      _ ≤ ∑ t ∈ range (e + 1), (if t * d 0 ≤ e then (et_Z ^ g) (p ^ (e - t * d 0)) else 0) := by
          apply Finset.sum_le_sum
          intro t _
          split_ifs
          · exact ih (Fin.tail d) hd' _
          · exact le_refl _
      _ ≤ ∑ j ∈ range (e + 1), (et_Z ^ g) (p ^ j) :=
          et_sum_shift e (d 0) (hd 0) (fun j => (et_Z ^ g) (p ^ j)) (fun j => et_pow_nonneg g _)

/-- `a` as an arithmetic function (value `0` at `0`). -/
private noncomputable def et_A (a : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else a n, by simp⟩

private lemma et_A_apply (a : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) : et_A a n = a n := by
  simp [et_A, hn]

private lemma et_A_mult (a : ℕ → ℝ) (ha1 : a 1 = 1) (hamul : ∀ m n, m.Coprime n → a (m * n) = a m * a n) :
    (et_A a).IsMultiplicative := by
  refine ⟨by rw [et_A_apply a one_ne_zero, ha1], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · subst hm
    rw [Nat.coprime_zero_left] at hmn
    subst hmn
    rw [mul_one, et_A_apply a one_ne_zero, ha1, mul_one]
  by_cases hn : n = 0
  · subst hn
    rw [Nat.coprime_zero_right] at hmn
    subst hmn
    rw [one_mul, et_A_apply a one_ne_zero, ha1, one_mul]
  rw [et_A_apply a (mul_ne_zero hm hn), et_A_apply a hm, et_A_apply a hn, hamul m n hmn]

private lemma et_point (s : ℕ) (a : ℕ → ℝ) (ha1 : a 1 = 1)
    (hamul : ∀ m n, m.Coprime n → a (m * n) = a m * a n)
    (haloc : ∀ ℓ, ℓ.Prime → ∃ (g : ℕ) (d : Fin g → ℕ), (∀ i, 1 ≤ d i) ∧ ∑ i, d i ≤ s ∧
      ∀ k, a (ℓ ^ k) = Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k})
    (n : ℕ) (hn : n ≠ 0) : 0 ≤ a n ∧ a n ≤ (et_Z ^ s) n := by
  have hA := et_A_mult a ha1 hamul
  have hZ : (et_Z ^ s).IsMultiplicative := (isMultiplicative_zeta.natCast).pow
  have hloc : ∀ p ∈ n.primeFactors, 0 ≤ et_A a (p ^ n.factorization p) ∧
      et_A a (p ^ n.factorization p) ≤ (et_Z ^ s) (p ^ n.factorization p) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨g, d, hd1, hds, hk⟩ := haloc p hpp
    have hpk : p ^ n.factorization p ≠ 0 := pow_ne_zero _ hpp.ne_zero
    rw [et_A_apply a hpk, hk, et_card_sol hd1]
    have hg : g ≤ s := by
      have : ∑ _i : Fin g, (1 : ℕ) ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => hd1 i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
      omega
    exact ⟨Nat.cast_nonneg _, (et_local hpp g d hd1 _).trans (et_pow_mono hg _ hpk)⟩
  have hfA := ArithmeticFunction.IsMultiplicative.multiplicative_factorization (et_A a) hA hn
  have hfZ := ArithmeticFunction.IsMultiplicative.multiplicative_factorization (et_Z ^ s) hZ hn
  rw [Finsupp.prod, Nat.support_factorization] at hfA hfZ
  rw [← et_A_apply a hn, hfA, hfZ]
  exact ⟨Finset.prod_nonneg fun p hp => (hloc p hp).1,
    Finset.prod_le_prod (fun p hp => (hloc p hp).1) (fun p hp => (hloc p hp).2)⟩

/-- `∑_{n ≤ N} ∑_{de = n} g(d) h(e) ≤ (∑_{d ≤ N} g(d)) (∑_{e ≤ N} h(e))` for nonnegative `g`, `h`. -/
private lemma et_conv (g h : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (hh : ∀ n, 0 ≤ h n) (N : ℕ) :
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

private lemma et_point_div (k n : ℕ) (hn : 0 < n) :
    (et_Z ^ (k + 1)) n / n = ∑ x ∈ n.divisorsAntidiagonal, ((et_Z ^ k) x.1 / x.1) * (1 / (x.2 : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [et_pow_succ_apply, ← Nat.sum_divisorsAntidiagonal (fun a _ => (et_Z ^ k) a), Finset.sum_div]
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

private lemma et_harm (k N : ℕ) : ∑ n ∈ Ioc 0 N, (et_Z ^ k) n / n ≤ (∑ n ∈ Ioc 0 N, (1 : ℝ) / n) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    calc ∑ n ∈ Ioc 0 N, (et_Z ^ 0) n / n = ∑ n ∈ Ioc 0 N, (if n = 1 then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [pow_zero, one_apply]
          split_ifs with h
          · subst h
            norm_num
          · rw [zero_div]
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> norm_num
  | succ k ih =>
    calc ∑ n ∈ Ioc 0 N, (et_Z ^ (k + 1)) n / n
        = ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, ((et_Z ^ k) x.1 / x.1) * (1 / (x.2 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro n hn
          exact et_point_div k n (Finset.mem_Ioc.mp hn).1
      _ ≤ (∑ d ∈ Ioc 0 N, (et_Z ^ k) d / d) * (∑ e ∈ Ioc 0 N, (1 : ℝ) / e) :=
          et_conv (fun d => (et_Z ^ k) d / d) (fun e => (1 : ℝ) / e)
            (fun n => div_nonneg (et_pow_nonneg k n) (Nat.cast_nonneg n)) (fun n => by positivity) N
      _ ≤ (∑ n ∈ Ioc 0 N, (1 : ℝ) / n) ^ k * (∑ e ∈ Ioc 0 N, (1 : ℝ) / e) := by
          gcongr
      _ = (∑ n ∈ Ioc 0 N, (1 : ℝ) / n) ^ (k + 1) := by ring

private lemma et_harmonic (Y : ℝ) (hY : 1 ≤ Y) :
    ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (1 : ℝ) / n ≤ 1 + Real.log Y := by
  have hN1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY)
  have hNY : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hN0 : (0 : ℝ) < ⌊Y⌋₊ := by exact_mod_cast hN1
  have hIcc : Finset.Icc 1 ⌊Y⌋₊ = Finset.Ioc 0 ⌊Y⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have : ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (1 : ℝ) / n = (harmonic ⌊Y⌋₊ : ℝ) := by
    rw [harmonic_eq_sum_Icc, hIcc]
    push_cast
    simp [one_div]
  rw [this]
  calc (harmonic ⌊Y⌋₊ : ℝ) ≤ 1 + Real.log ⌊Y⌋₊ := harmonic_le_one_add_log _
    _ ≤ 1 + Real.log Y := by
        have := Real.log_le_log hN0 hNY
        linarith

private lemma et_Icc (Y : ℝ) : Finset.Icc 1 ⌊Y⌋₊ = Finset.Ioc 0 ⌊Y⌋₊ := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

end LarsenShiftedCarmichael.P246nET

open LarsenShiftedCarmichael.P246nET Finset ArithmeticFunction in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_euler_tau (s : ℕ) (hs : 1 ≤ s) (a : ℕ → ℝ) (ha1 : a 1 = 1)
    (hamul : ∀ m n, m.Coprime n → a (m * n) = a m * a n)
    (haloc : ∀ ℓ, ℓ.Prime → ∃ (g : ℕ) (d : Fin g → ℕ), (∀ i, 1 ≤ d i) ∧ ∑ i, d i ≤ s ∧
      ∀ k, a (ℓ ^ k) = Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k}) :
    (∀ n, 1 ≤ n → 0 ≤ a n) ∧
      (∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n / n ≤ (1 + Real.log Y) ^ s) ∧
      (∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        |∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * a x.2| ≤
          Y * (1 + Real.log Y) ^ s) := by
  have hpt := et_point s a ha1 hamul haloc
  have hH0 : ∀ Y : ℝ, 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (1 : ℝ) / n := fun Y =>
    Finset.sum_nonneg fun n _ => by positivity
  -- the sum of a(n)/n
  have hdiv : ∀ Y : ℝ, 1 ≤ Y → ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n / n ≤ (1 + Real.log Y) ^ s := by
    intro Y hY
    rw [et_Icc]
    calc ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, a n / n ≤ ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (et_Z ^ s) n / n := by
          apply Finset.sum_le_sum
          intro n hn
          have hn0 : n ≠ 0 := (Finset.mem_Ioc.mp hn).1.ne'
          exact div_le_div_of_nonneg_right (hpt n hn0).2 (Nat.cast_nonneg n)
      _ ≤ (∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (1 : ℝ) / n) ^ s := et_harm s _
      _ ≤ (1 + Real.log Y) ^ s := pow_le_pow_left₀ (hH0 Y) (et_harmonic Y hY) s
  refine ⟨fun n hn => (hpt n (by omega)).1, hdiv, ?_⟩
  intro Y hY
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  rw [et_Icc]
  calc ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊,
        |∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * a x.2|
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, ∑ i ∈ n.divisors, (et_Z ^ s) i := by
        apply Finset.sum_le_sum
        intro n hn
        have hn0 : n ≠ 0 := (Finset.mem_Ioc.mp hn).1.ne'
        calc |∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * a x.2|
            ≤ ∑ x ∈ n.divisorsAntidiagonal, |((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * a x.2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x ∈ n.divisorsAntidiagonal, (et_Z ^ s) x.2 := by
              apply Finset.sum_le_sum
              intro x hx
              have hx2 : x.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hx).2
              obtain ⟨h0, h1⟩ := hpt x.2 hx2
              rw [abs_mul, abs_of_nonneg h0]
              have hmu : |((ArithmeticFunction.moebius x.1 : ℤ) : ℝ)| ≤ 1 := by
                rw [← Int.cast_abs]
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one
              calc |((ArithmeticFunction.moebius x.1 : ℤ) : ℝ)| * a x.2 ≤ 1 * a x.2 :=
                    mul_le_mul_of_nonneg_right hmu h0
                _ ≤ (et_Z ^ s) x.2 := by rw [one_mul]; exact h1
          _ = ∑ i ∈ n.divisors, (et_Z ^ s) i :=
              Nat.sum_divisorsAntidiagonal' (fun _ b => (et_Z ^ s) b)
    _ = ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, ((et_Z ^ s) * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)) n := by
        apply Finset.sum_congr rfl
        intro n _
        rw [coe_mul_zeta_apply]
    _ = ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (et_Z ^ s) n * ((⌊Y⌋₊ / n : ℕ) : ℝ) :=
        sum_Ioc_mul_zeta_eq_sum _ _
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, Y * ((et_Z ^ s) n / n) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
        have h1 : ((⌊Y⌋₊ / n : ℕ) : ℝ) ≤ Y / n :=
          (Nat.cast_div_le).trans (div_le_div_of_nonneg_right (Nat.floor_le hY0) hn0.le)
        calc (et_Z ^ s) n * ((⌊Y⌋₊ / n : ℕ) : ℝ) ≤ (et_Z ^ s) n * (Y / n) :=
              mul_le_mul_of_nonneg_left h1 (et_pow_nonneg s n)
          _ = Y * ((et_Z ^ s) n / n) := by ring
    _ = Y * ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (et_Z ^ s) n / n := by rw [Finset.mul_sum]
    _ ≤ Y * (1 + Real.log Y) ^ s := by
        apply mul_le_mul_of_nonneg_left _ hY0
        exact (et_harm s _).trans (pow_le_pow_left₀ (hH0 Y) (et_harmonic Y hY) s)
