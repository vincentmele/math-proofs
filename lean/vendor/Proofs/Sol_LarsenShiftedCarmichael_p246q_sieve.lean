/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246q_sieve`, Prove2Me theorem 152c6cd4-0044-5c49-acfa-ad9e7d5c0e55
  https://prove2.me/theorems/152c6cd4-0044-5c49-acfa-ad9e7d5c0e55
Submission 474d6bee-b2fc-404c-8fba-e4ebac705cbb by vincentmele,
  submitted 2026-12-29 21:45 UTC, accepted 2026-12-29 21:46 UTC.
Statement by vincentmele, published 2026-12-29 21:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246q_sieve`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_phi_facts

open LarsenShiftedCarmichael

namespace QS

/-- the primes in `(Z, 2Z]`. -/
private def P2 (Z : ℕ) : Finset ℕ := open Classical in (Finset.Ioc Z (2 * Z)).filter Nat.Prime

private lemma mem_P2 {Z p : ℕ} : p ∈ P2 Z ↔ Z < p ∧ p ≤ 2 * Z ∧ p.Prime := by
  classical
  simp only [P2, Finset.mem_filter, Finset.mem_Ioc]
  tauto

/-- the shifted primes `p - 1`. -/
private def supp (Z : ℕ) : Finset ℕ := (P2 Z).image (fun p => p - 1)

private lemma card_supp_filter (Z : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    ((supp Z).filter f).card = ((P2 Z).filter (fun p => f (p - 1))).card := by
  classical
  rw [supp, Finset.filter_image, Finset.card_image_of_injOn]
  intro a ha b hb h
  have ha' := (mem_P2.mp (Finset.mem_filter.mp ha).1).2.2.two_le
  have hb' := (mem_P2.mp (Finset.mem_filter.mp hb).1).2.2.two_le
  simp only at h
  omega

private lemma dvd_iff_modEq {e p : ℕ} (hp : 1 ≤ p) : e ∣ p - 1 ↔ p ≡ 1 [MOD e] := by
  constructor
  · intro h; exact ((Nat.modEq_iff_dvd' hp).mpr h).symm
  · intro h; exact (Nat.modEq_iff_dvd' hp).mp h.symm

private lemma P2_count (Z e : ℕ) :
    (((P2 Z).filter (fun p => e ∣ p - 1)).card : ℝ) =
      ((((Finset.range (2 * Z + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD e])).card : ℕ) : ℝ) -
      ((((Finset.range (Z + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD e])).card : ℕ) : ℝ) := by
  classical
  set A := (Finset.range (2 * Z + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD e]) with hA
  set B := (Finset.range (Z + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD e]) with hB
  have hBA : B ⊆ A := by
    intro p hp
    simp only [hA, hB, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have heq : (P2 Z).filter (fun p => e ∣ p - 1) = A \ B := by
    ext p
    simp only [Finset.mem_filter, mem_P2, Finset.mem_sdiff, hA, hB, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨⟨by omega, h3, (dvd_iff_modEq h3.one_lt.le).mp h4⟩, ?_⟩
      rintro ⟨h5, _⟩
      omega
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have : ¬ p < Z + 1 := fun h => h4 ⟨h, h2, h3⟩
      refine ⟨⟨by omega, by omega, h2⟩, (dvd_iff_modEq h2.one_lt.le).mpr h3⟩
  rw [heq, Finset.card_sdiff_of_subset hBA]
  have : B.card ≤ A.card := Finset.card_le_card hBA
  push_cast [this]
  rfl

end QS

open QS in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246q_sieve (S : Finset ℕ) (Z : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 3 ≤ q) (hZ : 2 ≤ Z) :
    ∃ B : BoundingSieve,
      B.prodPrimes = ∏ q ∈ S, q ∧
      (∀ p : ℕ, p.Prime → p ∣ B.prodPrimes → B.nu p = 1 / ((p : ℝ) - 1)) ∧
      B.totalMass = (∫ t in (2 : ℝ)..((2 * Z : ℕ) : ℝ), 1 / Real.log t) -
        (∫ t in (2 : ℝ)..(Z : ℝ), 1 / Real.log t) ∧
      (∀ e ∈ B.prodPrimes.divisors, |B.rem e| ≤
        |((((Finset.range (2 * Z + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD e])).card : ℕ) : ℝ) -
          (∫ t in (2 : ℝ)..((2 * Z : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient e : ℝ)| +
        |((((Finset.range (Z + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD e])).card : ℕ) : ℝ) -
          (∫ t in (2 : ℝ)..(Z : ℝ), 1 / Real.log t) / (Nat.totient e : ℝ)|) ∧
      B.siftedSum = ((((Finset.Ioc Z (2 * Z)).filter
        (fun p : ℕ => p.Prime ∧ ∀ q ∈ S, ¬ q ∣ p - 1)).card : ℕ) : ℝ) := by
  classical
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => (hS q hq).1
  set P : ℕ := ∏ q ∈ S, q with hP
  have hPsq : Squarefree P := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hSp p hp).squarefree)
    simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hSp p hp) (hSp q hq)).mpr hpq
  have hPpf : P.primeFactors = S := by
    have := Nat.primeFactors_prod (s := S) hSp
    simpa [hP] using this
  have hP0 : P ≠ 0 := hPsq.ne_zero
  have hdvdS : ∀ p : ℕ, p.Prime → p ∣ P → p ∈ S := by
    intro p hp hpP
    rw [← hPpf]
    exact Nat.mem_primeFactors.mpr ⟨hp, hpP, hP0⟩
  set g : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) with hg
  set L2 : ℝ := ∫ t in (2 : ℝ)..((2 * Z : ℕ) : ℝ), 1 / Real.log t with hL2
  set L1 : ℝ := ∫ t in (2 : ℝ)..(Z : ℝ), 1 / Real.log t with hL1
  let B : BoundingSieve :=
    { support := supp Z
      prodPrimes := P
      prodPrimes_squarefree := hPsq
      weights := fun _ => 1
      weights_nonneg := fun _ => by norm_num
      totalMass := L2 - L1
      nu := ArithmeticFunction.prodPrimeFactors g
      nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors g
      nu_pos_of_prime := fun p hp _ => by
        rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
          Finset.prod_singleton]
        have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        show (0 : ℝ) < 1 / ((p : ℝ) - 1)
        apply one_div_pos.mpr; linarith
      nu_lt_one_of_prime := fun p hp hpP => by
        rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
          Finset.prod_singleton]
        have : (3 : ℝ) ≤ p := by exact_mod_cast (hS p (hdvdS p hp hpP)).2
        show 1 / ((p : ℝ) - 1) < 1
        rw [div_lt_one (by linarith)]; linarith }
  have hnu_prime : ∀ p : ℕ, p.Prime → B.nu p = g p := by
    intro p hp
    show ArithmeticFunction.prodPrimeFactors g p = g p
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
  have hnu_e : ∀ e : ℕ, e ∣ P → B.nu e = 1 / (Nat.totient e : ℝ) := by
    intro e he
    have hesq : Squarefree e := Squarefree.squarefree_of_dvd he hPsq
    have hpf : ∀ p ∈ e.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have h1 : B.nu e = ∏ p ∈ e.primeFactors, B.nu p := (B.prod_primeFactors_nu he).symm
    have h2 := p246g_l2_phi_facts.2 1 one_pos e.primeFactors hpf
    rw [Nat.prod_primeFactors_of_squarefree hesq] at h2
    simp only [one_mul, Nat.totient_one, Nat.cast_one, div_one] at h2
    rw [h1, h2]
    have : ∏ p ∈ e.primeFactors, B.nu p = ∏ p ∈ e.primeFactors, (1 / (Nat.totient p : ℝ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hnu_prime p (hpf p hp), hg]
      have hpp := hpf p hp
      rw [Nat.totient_prime hpp]
      have : (1 : ℕ) ≤ p := hpp.one_lt.le
      push_cast [Nat.cast_sub this]
      rfl
    rw [this, Finset.prod_div_distrib]
    simp
  refine ⟨B, rfl, ?_, rfl, ?_, ?_⟩
  · intro p hp hpP
    rw [hnu_prime p hp]
  · intro e he
    have heP : e ∣ P := (Nat.mem_divisors.mp he).1
    have he0 : 0 < e := Nat.pos_of_ne_zero (by
      rintro rfl
      exact hP0 (zero_dvd_iff.mp heP))
    have hmult : B.multSum e = (((P2 Z).filter (fun p => e ∣ p - 1)).card : ℝ) := by
      show ∑ n ∈ supp Z, (if e ∣ n then (1 : ℝ) else 0) = _
      rw [Finset.sum_boole, card_supp_filter Z (fun n => e ∣ n)]
    have hrem : B.rem e = (((P2 Z).filter (fun p => e ∣ p - 1)).card : ℝ) - 1 / (Nat.totient e : ℝ) * (L2 - L1) := by
      rw [BoundingSieve.rem, hmult, hnu_e e heP]
    rw [hrem, P2_count Z e]
    set c2 : ℝ := ((((Finset.range (2 * Z + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD e])).card : ℕ) : ℝ)
    set c1 : ℝ := ((((Finset.range (Z + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD e])).card : ℕ) : ℝ)
    have : c2 - c1 - 1 / (Nat.totient e : ℝ) * (L2 - L1) =
        (c2 - L2 / (Nat.totient e : ℝ)) + (-(c1 - L1 / (Nat.totient e : ℝ))) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
  · show (∑ n ∈ supp Z, if Nat.Coprime P n then (1 : ℝ) else 0) = _
    rw [Finset.sum_boole, card_supp_filter Z (fun n => Nat.Coprime P n)]
    congr 2
    ext p
    simp only [Finset.mem_filter, mem_P2, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨⟨h1, h2⟩, h3, fun q hq hqd => ?_⟩
      have hqp := hSp q hq
      have := Nat.dvd_gcd (Finset.dvd_prod_of_mem (fun q => q) hq) hqd
      rw [Nat.Coprime.gcd_eq_one h4] at this
      exact hqp.one_lt.ne' (Nat.dvd_one.mp this)
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨h1, h2, h3⟩, ?_⟩
      apply Nat.Coprime.prod_left
      intro q hq
      exact (Nat.Prime.coprime_iff_not_dvd (hSp q hq)).mpr (h4 q hq)
