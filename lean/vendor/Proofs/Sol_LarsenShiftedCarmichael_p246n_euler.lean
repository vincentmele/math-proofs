/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_euler`, Prove2Me theorem a326e2bb-5a61-5c66-8dd3-6f54e9c21934
  https://prove2.me/theorems/a326e2bb-5a61-5c66-8dd3-6f54e9c21934
Submission b2ec36cb-29a5-4523-a19c-b4e48c07cfa6 by vincentmele,
  submitted 2026-12-30 05:33 UTC, accepted 2026-12-30 05:36 UTC.
Statement by vincentmele, published 2026-12-30 04:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_euler`;
  11 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246n_eu_genfun
import Theorems.Thm_LarsenShiftedCarmichael_p246n_eu_product
import Theorems.Thm_LarsenShiftedCarmichael_p246n_eu_local
import Theorems.Thm_LarsenShiftedCarmichael_p246n_eu_sums

/-! Proof of `LarsenShiftedCarmichael.p246n_euler`: `h` is the multiplicative function with local factors
`(1 + f(ℓ)T) ∏_i (1 − T^{d_i}) (1 − T)⁻¹`; `f = (μ ∗ a) ∗ h` is checked on prime powers through the generating function
`p246n_eu_genfun`; the bound comes from the Euler-product inequality `p246n_eu_product`, the local bounds
`p246n_eu_local` and the prime sums `p246n_eu_sums`. -/

namespace LarsenShiftedCarmichael.P246nEU

open PowerSeries Finset

private lemma eu_one_sub_X_mul_mk' : (1 - X : PowerSeries ℝ) * PowerSeries.mk 1 = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_mk]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_mk, coeff_one]; simp

/-- An arithmetic function from a function on `ℕ` (value `0` at `0`). -/
private noncomputable def toAF (u : ℕ → ℝ) : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else u n, by simp⟩

private lemma toAF_apply (u : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) : toAF u n = u n := by
  simp [toAF, hn]

private lemma toAF_mul (u : ℕ → ℝ) (hu1 : u 1 = 1) (hum : ∀ m n, m.Coprime n → u (m * n) = u m * u n) :
    (toAF u).IsMultiplicative := by
  refine ⟨by simp [toAF, hu1], fun {m n} hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [toAF]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [toAF]
  rw [toAF_apply _ (by positivity), toAF_apply _ (by omega), toAF_apply _ (by omega), hum m n hmn]

private lemma eu_rpow_pow (x y : ℝ) (hx : 0 ≤ x) (k : ℕ) : (x ^ k) ^ y = (x ^ y) ^ k := by
  rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx, ← Real.rpow_natCast (x ^ y) k, ← Real.rpow_mul hx, mul_comm]

/-- The local series of an arithmetic function at `p`. -/
private noncomputable def loc (F : ArithmeticFunction ℝ) (p : ℕ) : PowerSeries ℝ := PowerSeries.mk fun k => F (p ^ k)

private lemma eu_conv_pp (F G : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (F * G) (p ^ k) = ∑ i ∈ range (k + 1), F (p ^ i) * G (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => F i * G j),
    Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.pow_div (by omega) hp.pos]

private lemma eu_loc_mul (F G : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) : loc (F * G) p = loc F p * loc G p := by
  ext k
  rw [loc, coeff_mk, eu_conv_pp F G hp k, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  simp [loc, coeff_mk]

private lemma eu_coeff_one_prod {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℝ) (hF : ∀ i ∈ s, coeff 0 (F i) = 1) :
    coeff 0 (∏ i ∈ s, F i) = 1 ∧ coeff 1 (∏ i ∈ s, F i) = ∑ i ∈ s, coeff 1 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a s ha ih =>
    obtain ⟨ih0, ih1⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have ha0 := hF a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    constructor
    · rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ha0, ih0, mul_one]
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        ha0, ih0, ih1]
      ring

/-- `a(p) = #{i : d i = 1}` from the generating function. -/
private lemma eu_card_one (g : ℕ) (d : Fin g → ℕ) (hd : ∀ i, 1 ≤ d i) :
    (Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = 1} : ℝ) = ((Finset.univ.filter fun i => d i = 1).card : ℝ) := by
  classical
  have hgen := LarsenShiftedCarmichael.p246n_eu_genfun g d hd
  have hP := eu_coeff_one_prod (Finset.univ : Finset (Fin g)) (fun i => (1 - X ^ d i : PowerSeries ℝ))
    (fun i _ => by rw [map_sub, coeff_one, if_pos rfl, coeff_X_pow, if_neg (by have := hd i; omega)]; ring)
  obtain ⟨hP0, hP1⟩ := hP
  have hP1' : coeff 1 (∏ i, (1 - X ^ d i) : PowerSeries ℝ) = -((Finset.univ.filter fun i => d i = 1).card : ℝ) := by
    rw [hP1, Finset.card_filter]
    push_cast
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub, coeff_one, if_neg one_ne_zero, coeff_X_pow]
    by_cases h : d i = 1
    · rw [if_pos h.symm, if_pos h]; ring
    · rw [if_neg (fun h' => h h'.symm), if_neg h]; ring
  have c0 := congrArg (coeff 0) hgen
  have c1 := congrArg (coeff 1) hgen
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_mk, hP0, mul_one, coeff_one,
    if_pos rfl] at c0
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    coeff_mk, coeff_mk, hP0, hP1', c0, coeff_one, if_neg one_ne_zero] at c1
  simp only [zero_add] at c1
  linarith

private lemma eu_xbound (s : ℕ) (hs : 3 ≤ s) (p : ℕ) (hp : p.Prime) :
    0 ≤ (p : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) ∧ (p : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) ≤ 3 / 5 ∧
      (4 * s ^ 2 < p → 2 * s * (p : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) ≤ 1) := by
  have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set σ : ℝ := 1 - 1 / ((s : ℝ) + 1) with hσ
  have hσ34 : 3 / 4 ≤ σ := by
    rw [hσ]
    have : 1 / ((s : ℝ) + 1) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hpos : 0 < (p : ℝ) ^ σ := Real.rpow_pos_of_pos hp0 σ
  have hneg : (p : ℝ) ^ (-σ) = 1 / (p : ℝ) ^ σ := by rw [Real.rpow_neg hp0.le, one_div]
  refine ⟨(Real.rpow_pos_of_pos hp0 _).le, ?_, ?_⟩
  · -- p^σ ≥ 2^{3/4} ≥ 5/3
    have h1 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (p : ℝ) ^ σ := by
      calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)
        _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ34
    have h2 : (5 / 3 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
      have hy : 0 < (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
      have h4 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hc
      push_neg at hc
      have : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) < (5 / 3 : ℝ) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ hc hy.le (by norm_num)
      rw [h4] at this
      norm_num at this
    rw [hneg, div_le_iff₀ hpos]
    linarith
  · intro hpM
    have hM : (4 * (s : ℝ) ^ 2) < p := by exact_mod_cast hpM
    have h1 : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : 2 * (s : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      rw [show 2 * (s : ℝ) = Real.sqrt ((2 * s) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [hneg, mul_one_div, div_le_one hpos]
    linarith

end LarsenShiftedCarmichael.P246nEU

open LarsenShiftedCarmichael LarsenShiftedCarmichael.P246nEU PowerSeries in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_euler : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ s : ℕ, 3 ≤ s → ∀ (a f : ℕ → ℝ) (B : Finset ℕ),
    a 1 = 1 → (∀ m n, m.Coprime n → a (m * n) = a m * a n) →
    (∀ ℓ, ℓ.Prime → ∃ (g : ℕ) (d : Fin g → ℕ), (∀ i, 1 ≤ d i) ∧ ∑ i, d i ≤ s ∧
      ∀ k, a (ℓ ^ k) = Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k}) →
    f 1 = 1 → (∀ m n, m.Coprime n → f (m * n) = f m * f n) →
    (∀ ℓ k, ℓ.Prime → 2 ≤ k → f (ℓ ^ k) = 0) →
    (∀ ℓ, ℓ.Prime → -1 ≤ f ℓ ∧ f ℓ ≤ (s : ℝ) - 1) →
    (∀ ℓ, ℓ.Prime → ℓ ∉ B → f ℓ = a ℓ - 1) → B.card ≤ 3 →
    ∃ h : ℕ → ℝ, (∀ q, 1 ≤ q → f q = ∑ x ∈ q.divisorsAntidiagonal,
        (∑ y ∈ x.1.divisorsAntidiagonal, ((ArithmeticFunction.moebius y.1 : ℤ) : ℝ) * a y.2) * h x.2) ∧
      ∀ N : ℕ, ∑ e ∈ Finset.Icc 1 N, |h e| * (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) ≤
        Real.exp (A₁ * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) := by
  obtain ⟨A₂, hA₂, hsums⟩ := p246n_eu_sums
  refine ⟨A₂, hA₂, ?_⟩
  intro s hs a f B ha1 hamul haloc hf1 hfmul hfsq hfr hgood hB
  classical
  choose! G D hD using haloc
  -- the local factors and `h`
  let Hloc : ℕ → PowerSeries ℝ := fun ℓ =>
    (1 + C (f ℓ) * X) * (∏ i, (1 - X ^ D ℓ i)) * PowerSeries.mk 1
  have hH0 : ∀ ℓ, ℓ.Prime → coeff 0 (Hloc ℓ) = 1 := by
    intro ℓ hℓ
    have hprod := (eu_coeff_one_prod (Finset.univ : Finset (Fin (G ℓ))) (fun i => (1 - X ^ D ℓ i : PowerSeries ℝ))
      (fun i _ => by
        rw [map_sub, coeff_one, if_pos rfl, coeff_X_pow, if_neg (by have := (hD ℓ hℓ).1 i; omega)]
        ring)).1
    simp only [Hloc]
    rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, hprod, coeff_mk]
    simp
  let h : ℕ → ℝ := fun n => n.factorization.prod fun q k => coeff k (Hloc q)
  have hh1 : h 1 = 1 := by simp [h]
  have hhpp : ∀ p k, p.Prime → h (p ^ k) = coeff k (Hloc p) := by
    intro p k hp
    simp only [h]
    rw [hp.factorization_pow, Finsupp.prod_single_index (hH0 p hp)]
  have hhmul : ∀ m n, m.Coprime n → h (m * n) = h m * h n := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.coprime_zero_left] at hmn
      rw [hmn, mul_one, hh1, mul_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.coprime_zero_right] at hmn
      rw [hmn, one_mul, hh1, one_mul]
    simp only [h]
    rw [Nat.factorization_mul_of_coprime hmn]
    exact Finsupp.prod_add_index_of_disjoint (by
      rw [Nat.support_factorization, Nat.support_factorization]
      exact hmn.disjoint_primeFactors) _
  refine ⟨h, ?_, ?_⟩
  · -- the identity `f = (μ ∗ a) ∗ h`, by multiplicativity
    let AF : ArithmeticFunction ℝ := toAF a
    let FF : ArithmeticFunction ℝ := toAF f
    let HF : ArithmeticFunction ℝ := toAF h
    let μR : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℤ)
    have hAF := toAF_mul a ha1 hamul
    have hFF := toAF_mul f hf1 hfmul
    have hHF := toAF_mul h hh1 hhmul
    have hμR : μR.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast
    have key : FF = (μR * AF) * HF := by
      rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers FF hFF _ ((hμR.mul hAF).mul hHF)]
      intro p k hp
      have hloc : loc FF p = loc μR p * loc AF p * loc HF p := by
        have e1 : loc μR p = 1 - X := by
          ext k
          rw [loc, coeff_mk, map_sub, coeff_one, coeff_X]
          simp only [μR, ArithmeticFunction.intCoe_apply]
          rcases k with _ | k
          · simp
          · rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
            rcases k with _ | k <;> simp
        have e2 : loc AF p = PowerSeries.mk (fun k => (Nat.card {e : Fin (G p) → ℕ // ∑ i, e i * D p i = k} : ℝ)) := by
          ext k
          rw [loc, coeff_mk, coeff_mk]
          simp only [AF]
          rw [toAF_apply _ (pow_ne_zero _ hp.ne_zero), (hD p hp).2.2 k]
        have e3 : loc HF p = Hloc p := by
          ext k
          rw [loc, coeff_mk]
          simp only [HF]
          rw [toAF_apply _ (pow_ne_zero _ hp.ne_zero), hhpp p k hp]
        have e4 : loc FF p = 1 + C (f p) * X := by
          ext k
          rw [loc, coeff_mk]
          simp only [FF]
          rw [toAF_apply _ (pow_ne_zero _ hp.ne_zero), map_add, coeff_one, coeff_C_mul, coeff_X]
          rcases k with _ | k
          · simp [hf1]
          rcases k with _ | k
          · simp
          · rw [hfsq p (k + 1 + 1) hp (by omega)]
            simp
        rw [e1, e2, e3, e4]
        have hgen := p246n_eu_genfun (G p) (D p) (hD p hp).1
        simp only [Hloc]
        calc (1 + C (f p) * X : PowerSeries ℝ) =
            (1 + C (f p) * X) * ((PowerSeries.mk (fun k => (Nat.card {e : Fin (G p) → ℕ // ∑ i, e i * D p i = k} : ℝ)) *
              ∏ i, (1 - X ^ D p i)) * ((1 - X) * PowerSeries.mk 1)) := by
              rw [hgen, eu_one_sub_X_mul_mk', mul_one, mul_one]
          _ = _ := by ring
      have := congrArg (coeff k) hloc
      rw [← eu_loc_mul _ _ hp, ← eu_loc_mul _ _ hp] at this
      simpa [loc, coeff_mk] using this
    intro q hq
    have hq0 : q ≠ 0 := by omega
    have := congrArg (fun F : ArithmeticFunction ℝ => F q) key
    simp only [FF] at this
    rw [toAF_apply _ hq0] at this
    rw [this, ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx1 : x.1 ≠ 0 := fun h0 => hq0 (by rw [← hx.1, h0, zero_mul])
    have hx2 : x.2 ≠ 0 := fun h0 => hq0 (by rw [← hx.1, h0, mul_zero])
    simp only [HF]
    rw [toAF_apply _ hx2, ArithmeticFunction.mul_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    rw [Nat.mem_divisorsAntidiagonal] at hy
    have hy2 : y.2 ≠ 0 := fun h0 => hx1 (by rw [← hy.1, h0, mul_zero])
    simp only [μR, AF]
    rw [toAF_apply _ hy2, ArithmeticFunction.intCoe_apply]
  · -- the bound
    intro N
    set σ : ℝ := 1 - 1 / ((s : ℝ) + 1) with hσ
    let gg : ℕ → ℝ := fun e => |h e| * (e : ℝ) ^ (-σ)
    have hg0 : ∀ n, 0 ≤ gg n := fun n => by
      simp only [gg]
      exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hg1 : gg 1 = 1 := by simp [gg, hh1]
    have hgmul : ∀ m n, m.Coprime n → gg (m * n) = gg m * gg n := by
      intro m n hmn
      simp only [gg]
      rw [hhmul m n hmn, abs_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
      ring
    have hprod := p246n_eu_product gg hg0 hg1 hgmul N
    refine hprod.trans ?_
    -- each local factor is at most `exp (term p)`
    have hloc : ∀ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        ∑ k ∈ Finset.range (N + 1), gg (p ^ k) ≤
          Real.exp (if p ∈ B then 2 * (s : ℝ) else if p ≤ 4 * s ^ 2 then 3 * s * (p : ℝ) ^ (-σ)
            else 5 * (s : ℝ) ^ 2 * ((p : ℝ) ^ (-σ)) ^ 2) := by
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2
      obtain ⟨hx0, hx35, hx2⟩ := eu_xbound s hs p hpp
      have hsum : ∑ k ∈ Finset.range (N + 1), gg (p ^ k) =
          ∑ k ∈ Finset.range (N + 1), |coeff k (Hloc p)| * ((p : ℝ) ^ (-σ)) ^ k := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [gg]
        rw [hhpp p k hpp, Nat.cast_pow, eu_rpow_pow _ _ (Nat.cast_nonneg p)]
      rw [hsum]
      have L := p246n_eu_local s hs (G p) (D p) (hD p hpp).1 (hD p hpp).2.1 (f p) (hfr p hpp)
        ((p : ℝ) ^ (-σ)) hx0 hx35 N
      by_cases hpB : p ∈ B
      · rw [if_pos hpB]
        exact L.1
      · rw [if_neg hpB]
        have hfp : f p = ((Finset.univ.filter fun i => D p i = 1).card : ℝ) - 1 := by
          rw [hgood p hpp hpB, ← eu_card_one (G p) (D p) (hD p hpp).1]
          have := (hD p hpp).2.2 1
          rw [pow_one] at this
          rw [this]
        obtain ⟨L2, L3⟩ := L.2 hfp
        by_cases hpM : p ≤ 4 * s ^ 2
        · rw [if_pos hpM]
          convert L2 using 2
        · rw [if_neg hpM]
          convert L3 (hx2 (by omega)) using 2
    calc ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ∑ k ∈ Finset.range (N + 1), gg (p ^ k)
        ≤ ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.exp (if p ∈ B then 2 * (s : ℝ)
            else if p ≤ 4 * s ^ 2 then 3 * s * (p : ℝ) ^ (-σ) else 5 * (s : ℝ) ^ 2 * ((p : ℝ) ^ (-σ)) ^ 2) :=
          Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => hg0 _) hloc
      _ = Real.exp (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (if p ∈ B then 2 * (s : ℝ)
            else if p ≤ 4 * s ^ 2 then 3 * s * (p : ℝ) ^ (-σ) else 5 * (s : ℝ) ^ 2 * ((p : ℝ) ^ (-σ)) ^ 2)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (A₂ * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) :=
          Real.exp_le_exp.mpr (hsums s hs N B hB)
