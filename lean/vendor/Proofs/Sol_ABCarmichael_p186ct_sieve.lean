/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186ct_sieve`, Prove2Me theorem a8185b0c-0695-5fed-9d01-47441c556c3c
  https://prove2.me/theorems/a8185b0c-0695-5fed-9d01-47441c556c3c
Submission 2fdb0843-836e-448f-98ae-ba1faf2e6067 by vincentmele,
  submitted 2026-12-23 07:11 UTC, accepted 2026-12-23 07:13 UTC.
Statement by vincentmele, published 2026-12-23 07:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186ct_sieve`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_Sieve_Selberg_defs
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Theorems.Thm_Aux_sum_pow_cardDistinctFactors_le_self_mul_log_pow
import Theorems.Thm_Aux_log_le_sum_inv
import Theorems.Thm_ABCarmichael_p186ct_ap_count
import Theorems.Thm_ABCarmichael_p186ct_inv_coprime
import Theorems.Thm_ABCarmichael_p186ct_bsum_filter
open Real Filter
open scoped Topology
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve Sieve

namespace ABCarmichael

/-- The primes `≤ ⌊√y⌋` not dividing `q`. -/
private noncomputable def p186ct_primeSet (q : ℕ) (y : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.sqrt y⌋₊ + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ q)

private noncomputable def p186ct_sv (q : ℕ) (j : ℤ) (t z y : ℝ) (hy : 1 ≤ y) : SelbergSieve where
  support := (Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q])
  prodPrimes := ∏ p ∈ p186ct_primeSet q y, p
  prodPrimes_squarefree := Sieve.prodDistinctPrimes_squarefree _ (fun p hp => by
    simp only [p186ct_primeSet, Finset.mem_filter] at hp; exact hp.2.1)
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := z / q
  nu := (ζ : ArithmeticFunction ℝ).pdiv .id
  nu_mult := by arith_mult
  nu_pos_of_prime := fun p hp _ ↦ by
    simp [if_neg hp.ne_zero, Nat.pos_of_ne_zero hp.ne_zero]
  nu_lt_one_of_prime := fun p hp _ ↦ by
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, hp.ne_zero, ↓reduceIte, Nat.cast_one,
      ArithmeticFunction.id_apply, one_div]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  level := y
  one_le_level := hy

private lemma p186ct_cop_P (q : ℕ) (y : ℝ) : Nat.Coprime (∏ p ∈ p186ct_primeSet q y, p) q := by
  apply Nat.Coprime.prod_left
  intro p hp
  simp only [p186ct_primeSet, Finset.mem_filter] at hp
  exact (Nat.Prime.coprime_iff_not_dvd hp.2.1).mpr hp.2.2

private lemma p186ct_siftedSum (q : ℕ) (j : ℤ) (t z y : ℝ) (hy : 1 ≤ y) :
    siftedSum (s := (p186ct_sv q j t z y hy).toBoundingSieve) =
      ((((Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q])).filter
        (fun n : ℕ => Nat.Coprime (∏ p ∈ p186ct_primeSet q y, p) n)).card : ℝ) := by
  unfold siftedSum
  simp only [p186ct_sv]
  convert Finset.sum_boole (R := ℝ) (s := (Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q]))
    (p := fun d => Nat.Coprime (∏ p ∈ p186ct_primeSet q y, p) d) using 3
  exact if_congr Iff.rfl rfl rfl

private lemma p186ct_primes_le (q : ℕ) (j : ℤ) (t z y : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z) (hy : 1 ≤ y) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      siftedSum (s := (p186ct_sv q j t z y hy).toBoundingSieve) + Real.sqrt y := by
  rw [p186ct_siftedSum]
  have hset : {p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]} =
      ↑(((Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q])).filter Nat.Prime) := by
    ext p
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_filter, Finset.mem_Ioc]
    rw [Nat.floor_lt ht, Nat.le_floor_iff (by linarith)]
    tauto
  rw [hset, Set.ncard_coe_finset]
  set N := ⌊Real.sqrt y⌋₊ with hN
  have hsub : ((Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q])).filter Nat.Prime ⊆
      (((Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q])).filter
        (fun n : ℕ => Nat.Coprime (∏ p ∈ p186ct_primeSet q y, p) n)) ∪ Finset.Icc 1 N := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_union]
    by_cases hpN : p ≤ N
    · right; exact Finset.mem_Icc.mpr ⟨hp.2.one_lt.le, hpN⟩
    · left
      rw [Finset.mem_filter]
      refine ⟨hp.1, ?_⟩
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hp.2]
      intro hdvd
      obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hp.2.prime _).mp hdvd
      simp only [p186ct_primeSet, Finset.mem_filter, Finset.mem_range] at hr
      have := (Nat.prime_dvd_prime_iff_eq hp.2 hr.2.1).mp hpr
      omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (((Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q])).filter
        (fun n : ℕ => Nat.Coprime (∏ p ∈ p186ct_primeSet q y, p) n)) (Finset.Icc 1 N)
  have h3 : (Finset.Icc 1 N).card = N := by simp
  have h4 : (N : ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg _)
  have h5 : ((((Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q])).filter Nat.Prime).card : ℝ) ≤
      ((((Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q])).filter
        (fun n : ℕ => Nat.Coprime (∏ p ∈ p186ct_primeSet q y, p) n)).card : ℝ) + N := by
    exact_mod_cast (h1.trans h2).trans (by omega)
  linarith

private lemma p186ct_rem_le (q : ℕ) (j : ℤ) (t z y : ℝ) (hq : 1 ≤ q) (ht : 0 ≤ t) (hz : 0 ≤ z) (hy : 1 ≤ y)
    (d : ℕ) (hd : d ∣ (p186ct_sv q j t z y hy).prodPrimes) :
    |rem (s := (p186ct_sv q j t z y hy).toBoundingSieve) d| ≤ 2 := by
  have hdq : Nat.Coprime d q := (p186ct_cop_P q y).coprime_dvd_left hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (BoundingSieve.prodPrimes_ne_zero (s := (p186ct_sv q j t z y hy).toBoundingSieve)))
  have hcount := p186ct_ap_count q j d t z hq hd0 hdq ht hz
  have h1 : multSum (s := (p186ct_sv q j t z y hy).toBoundingSieve) d =
      ((((Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q] ∧ d ∣ n)).card : ℕ) : ℝ) := by
    unfold multSum
    simp only [p186ct_sv]
    rw [← Finset.filter_filter]
    convert Finset.sum_boole (R := ℝ) (s := (Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q]))
      (p := fun n => d ∣ n) using 3
  have h2 : (p186ct_sv q j t z y hy).nu d = 1 / (d : ℝ) := by
    simp [p186ct_sv, ArithmeticFunction.pdiv_apply, hd0.ne']
  simp only [rem]
  rw [h1]
  have h3 : (p186ct_sv q j t z y hy).toBoundingSieve.nu d = 1 / (d : ℝ) := h2
  have h4 : (p186ct_sv q j t z y hy).toBoundingSieve.totalMass = z / q := rfl
  rw [h3, h4]
  have h5 : 1 / (d : ℝ) * (z / q) = z / ((q : ℝ) * d) := by
    field_simp
  rw [h5]
  exact hcount

private lemma p186ct_S_ge (q : ℕ) (j : ℤ) (t z y : ℝ) (hy : 1 ≤ y) (hq : 1 ≤ q) :
    ((Nat.totient q : ℝ) / q) * (Real.log y / 2) ≤
      SelbergSieve.selbergBoundingSum (p186ct_sv q j t z y hy) := by
  have hb : SelbergSieve.selbergBoundingSum (p186ct_sv q j t z y hy) ≥
      ∑ m ∈ (Finset.Icc 1 ⌊Real.sqrt y⌋₊).filter (fun m : ℕ => Nat.Coprime m q), (1 / (m : ℝ)) := by
    apply p186ct_bsum_filter q (p186ct_sv q j t z y hy) rfl
    intro p hp hp2 hpq
    show p ∣ ∏ r ∈ p186ct_primeSet q y, r
    apply Finset.dvd_prod_of_mem
    have hple : (p : ℝ) ≤ Real.sqrt y := Real.le_sqrt_of_sq_le hp2
    have : p ≤ ⌊Real.sqrt y⌋₊ := Nat.le_floor hple
    simp only [p186ct_primeSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp, hpq⟩
  have hinv := p186ct_inv_coprime q ⌊Real.sqrt y⌋₊ hq
  have hlog := Aux.log_le_sum_inv (Real.sqrt y) (by rw [Real.one_le_sqrt]; exact hy)
  have hlog2 : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt (by linarith)
  have hphi : (0 : ℝ) ≤ (Nat.totient q : ℝ) / q := by positivity
  have h1 : Real.log y / 2 ≤ ∑ m ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, (1 / (m : ℝ)) := by
    rw [← hlog2]; simpa [one_div] using hlog
  calc ((Nat.totient q : ℝ) / q) * (Real.log y / 2)
      ≤ ((Nat.totient q : ℝ) / q) * ∑ m ∈ Finset.Icc 1 ⌊Real.sqrt y⌋₊, (1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hphi
    _ ≤ _ := hinv
    _ ≤ _ := hb

private theorem p186ct_sieve_aux (q : ℕ) (j : ℤ) (t z y : ℝ) (hq : 1 ≤ q)
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hy : 1 < y) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log y) + 2 * y * (1 + Real.log y) ^ 3 +
        Real.sqrt y := by
  have hy1 : 1 ≤ y := hy.le
  have hprimes := p186ct_primes_le q j t z y ht hz hy1
  have hsel := SelbergSieve.selberg_bound_simple (p186ct_sv q j t z y hy1)
  have hlev : (p186ct_sv q j t z y hy1).level = y := rfl
  rw [hlev] at hsel
  have hS := p186ct_S_ge q j t z y hy1 hq
  have hlogpos : 0 < Real.log y := Real.log_pos hy
  have hphipos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have herr : ∑ d ∈ Nat.divisors (p186ct_sv q j t z y hy1).prodPrimes,
      (if (d : ℝ) ≤ y then (3 : ℝ) ^ ω d *
        |rem (s := (p186ct_sv q j t z y hy1).toBoundingSieve) d| else 0) ≤ 2 * y * (1 + Real.log y) ^ 3 := by
    have hAux := Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (P := (p186ct_sv q j t z y hy1).prodPrimes)
      (h := 3) y hy1 (p186ct_sv q j t z y hy1).prodPrimes_squarefree
    calc _ ≤ ∑ d ∈ Nat.divisors (p186ct_sv q j t z y hy1).prodPrimes,
          2 * (if (d : ℝ) ≤ y then (3 : ℝ) ^ ω d else 0) := by
          apply Finset.sum_le_sum
          intro d hd
          have hrem := p186ct_rem_le q j t z y hq ht hz hy1 d (Nat.dvd_of_mem_divisors hd)
          split_ifs
          · have : (0 : ℝ) ≤ (3 : ℝ) ^ ω d := by positivity
            nlinarith
          · simp
      _ = 2 * ∑ d ∈ Nat.divisors (p186ct_sv q j t z y hy1).prodPrimes,
          (if (d : ℝ) ≤ y then (3 : ℝ) ^ ω d else 0) := by rw [Finset.mul_sum]
      _ ≤ 2 * (y * (1 + Real.log y) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          simpa using hAux
      _ = _ := by ring
  have hX : (p186ct_sv q j t z y hy1).toBoundingSieve.totalMass = z / q := rfl
  have hS0 : 0 < ((Nat.totient q : ℝ) / q) * (Real.log y / 2) := by positivity
  have hdiv : (p186ct_sv q j t z y hy1).toBoundingSieve.totalMass /
      SelbergSieve.selbergBoundingSum (p186ct_sv q j t z y hy1) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log y) := by
    rw [hX]
    calc z / q / SelbergSieve.selbergBoundingSum (p186ct_sv q j t z y hy1)
        ≤ z / q / (((Nat.totient q : ℝ) / q) * (Real.log y / 2)) :=
          div_le_div_of_nonneg_left (by positivity) hS0 hS
      _ = _ := by field_simp
  linarith

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186ct_sieve (q : ℕ) (j : ℤ) (t z y : ℝ) (hq : 1 ≤ q)
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hy : 1 < y) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log y) + 2 * y * (1 + Real.log y) ^ 3 +
        Real.sqrt y :=
  p186ct_sieve_aux q j t z y hq ht hz hy
