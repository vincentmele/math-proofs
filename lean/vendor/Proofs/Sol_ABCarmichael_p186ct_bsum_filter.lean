/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186ct_bsum_filter`, Prove2Me theorem 8ce171d9-b416-5783-8459-2148ab264e6f
  https://prove2.me/theorems/8ce171d9-b416-5783-8459-2148ab264e6f
Submission 2ae476f9-41b2-4c3b-ae7f-dfea8d14c72e by vincentmele,
  submitted 2026-12-23 07:10 UTC, accepted 2026-12-23 07:11 UTC.
Statement by vincentmele, published 2026-12-23 07:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186ct_bsum_filter`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_Sieve_Selberg_defs
import Definitions.Def_Sieve_SelbergBounds_defs
import Definitions.Def_E5_SieveAux
import Theorems.Thm_Erdos5_SieveAux_prod_factors_sum_pow_compMult
open Real Filter
open scoped Topology
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve Sieve

namespace ABCarmichael

private theorem p186ct_cm_apply_pow (f : ArithmeticFunction ℝ) (hf : Sieve.CompletelyMultiplicative f) (a n : ℕ) :
    f (a^n) = f a ^ n := by
  induction n with
  | zero => simp_rw [pow_zero, hf.1]
  | succ n' ih => simp_rw [pow_succ, hf.2, ih]

private theorem p186ct_prod_factors_one_div_compMult_ge (M : ℕ) (f : ArithmeticFunction ℝ)
    (hf : Sieve.CompletelyMultiplicative f) (hf_nonneg : ∀ n, 0 ≤ f n) (d : ℕ) (hd : Squarefree d)
    (hf_size : ∀ n, n.Prime → n ∣ d → f n < 1) :
    f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n) := by
  calc f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    = ∏ p ∈ d.primeFactors, f p / (1 - f p)                 := by
        conv => { lhs; congr; rw [←Nat.prod_primeFactors_of_squarefree hd] }
        rw [(Erdos5.SieveAux.CompletelyMultiplicative.isMultiplicative hf).map_prod_of_subset_primeFactors _ _ subset_rfl,
          ←Finset.prod_mul_distrib]
        simp_rw[one_div, div_eq_mul_inv]
  _ ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, (f p)^n  := by
    gcongr with p hp
    · exact fun p _ => Finset.sum_nonneg fun n _ => pow_nonneg (hf_nonneg p) n
    rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
    rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico,
      ← mul_div_mul_left (c := (-1 : ℝ)) (f p ^ (M + 1) - f p ^ 1)]
    · gcongr
      · apply hf_nonneg
      · linarith [hf_size p hp.1 hp.2]
      · rw [pow_one]
        have : 0 ≤ f p ^ (M + 1) := by
          apply pow_nonneg
          apply hf_nonneg
        linarith only [this]
      · linarith only
    · norm_num
    · apply ne_of_lt <| hf_size p hp.1 hp.2
    · apply Nat.succ_le_iff.mpr (Nat.succ_pos _)

  _ = ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)  := by
     simp_rw [p186ct_cm_apply_pow _ hf]

private theorem p186ct_prod_primes_dvd_of_dvd (P : ℕ) {s : Finset ℕ} (h : ∀ p ∈ s, p ∣ P) (h' : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p ∣ P := by
  simp_rw [Nat.prime_iff] at h'
  apply Finset.prod_primes_dvd _ h' h

private lemma p186ct_sqrt_le_self (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  refine Iff.mpr Real.sqrt_le_iff ?_
  constructor
  · linarith
  refine le_self_pow₀ hx ?right.h
  norm_num

private lemma p186ct_squarefree_dvd_pow (a b N : ℕ) (ha : Squarefree a) (hab : a ∣ b ^ N) : a ∣ b := by
  by_cases hN : N=0
  · rw [hN, pow_zero, Nat.dvd_one] at hab
    rw [hab]; simp
  rw [Squarefree.dvd_pow_iff_dvd ha hN] at hab
  exact hab


private theorem p186ct_bsum_gen (q : ℕ) (s : SelbergSieve)
    (hP : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Real.sqrt s.level → Nat.Coprime m q →
      ∀ p : ℕ, p.Prime → p ∣ m → p ∣ s.prodPrimes)
    (hnu : Sieve.CompletelyMultiplicative s.nu) (hnu_nonneg : ∀ n, 0 ≤ s.nu n)
    (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1) :
    s.selbergBoundingSum ≥
      ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m : ℕ => Nat.Coprime m q), s.nu m := by
  unfold selbergBoundingSum
  calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then selbergTerms _ l else 0)
     ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
        ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
   _ ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m : ℕ => Nat.Coprime m q), s.nu m           := ?_
  · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hlsq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
    trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
    · rw [Erdos5.SieveAux.prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
      · exact hnu
      · exact hlsq
      · rw [ne_eq, Nat.floor_eq_zero, not_lt]
        exact s.one_le_level
    rw [selbergTerms_apply _ l]
    apply p186ct_prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
    · intro p hpp hpl
      apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
    · exact hnu_nonneg

  rw [←Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hm, hmcop⟩ := hm
    have hprod_pos : 0 < (∏ p ∈ m.primeFactors, p) := by
      apply Finset.prod_pos;
      intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
    have hprod_ne_zero :  (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
      apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
    rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
    rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
    · have hm_ne_zero : m ≠ 0 := by
        exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
      use ∏ p ∈ m.primeFactors, p
      constructor; constructor; constructor
      · apply p186ct_prod_primes_dvd_of_dvd <;> intro p hp
        · exact hP m hm.1 hm.2 hmcop p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        exact Nat.prime_of_mem_primeFactors hp
      · exact prodPrimes_ne_zero
      · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
        · trans (m:ℝ)
          · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
            exact Nat.prod_primeFactors_dvd m
          exact hm.2
        apply le_of_lt; norm_cast
      constructor; constructor
      · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
        · intro p
          have hy_mul_prod_nonneg : 0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
            apply mul_nonneg
            · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
            · norm_num
          trans (Nat.factorization m) p * 1
          · rw [mul_one]
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hpp : p.Prime
          swap
          · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
          by_cases hpdvd : p ∣ m
          swap
          · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
          apply mul_le_mul
          · trans m
            · apply le_of_lt <| Nat.factorization_lt _ _
              apply hm_ne_zero
            apply Nat.le_floor
            refine le_trans hm.2 ?_
            apply p186ct_sqrt_le_self _ s.one_le_level
          · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
            apply Finset.dvd_prod_of_mem
            rw [Nat.mem_primeFactors]
            exact ⟨hpp, hpdvd, hm_ne_zero⟩
          · norm_num
          · norm_num
        exact hm_ne_zero
      · exact hprod_ne_zero
      · exact Nat.prod_primeFactors_dvd m
    · apply Real.sqrt_nonneg
  · intro i hi j hj hij t hti htj x hx
    simp only [Finset.bot_eq_empty, Finset.notMem_empty]
    specialize hti hx
    specialize htj hx
    simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
    have h : ∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
      intro i j n hiP hix hij
      apply p186ct_squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
      exact Trans.trans hix hij
    have hidvdj : i ∣ j := by
      apply h i j hi.1.1 hti.2 htj.1.1
    have hjdvdi : j ∣ i := by
      apply h j i hj.1.1 htj.2 hti.1.1
    exact hij <| Nat.dvd_antisymm hidvdj hjdvdi

private theorem p186ct_cm_zeta : Sieve.CompletelyMultiplicative (ζ : ArithmeticFunction ℝ) := by
  unfold Sieve.CompletelyMultiplicative
  simp_rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, one_ne_zero, ite_false,
    mul_eq_zero, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, mul_ite, mul_zero, mul_one,
    true_and, ← ite_or, or_comm, implies_true]

private theorem p186ct_cm_id : Sieve.CompletelyMultiplicative ArithmeticFunction.id := by
  constructor <;> simp

private theorem p186ct_cm_pdiv {f g : ArithmeticFunction ℝ} (hf : Sieve.CompletelyMultiplicative f)
    (hg : Sieve.CompletelyMultiplicative g) :
    Sieve.CompletelyMultiplicative (ArithmeticFunction.pdiv f g) := by
  constructor
  · rw [ArithmeticFunction.pdiv_apply, hf.1, hg.1, div_one]
  intro a b
  simp_rw [ArithmeticFunction.pdiv_apply, hf.2, hg.2]; ring

private theorem p186ct_bsum_filter_aux (q : ℕ) (s : SelbergSieve)
    (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ^ 2 ≤ s.level → ¬ p ∣ q → p ∣ s.prodPrimes) :
    SelbergSieve.selbergBoundingSum s ≥
      ∑ m ∈ (Finset.Icc 1 ⌊Real.sqrt s.level⌋₊).filter (fun m : ℕ => Nat.Coprime m q),
        (1 / (m : ℝ)) := by
  have hcm : Sieve.CompletelyMultiplicative s.nu := by
    rw [hnu]; exact p186ct_cm_pdiv p186ct_cm_zeta p186ct_cm_id
  have hnn : ∀ n, 0 ≤ s.nu n := by
    intro n; rw [hnu]
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.id_apply]
    split_ifs <;> positivity
  have hlt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1 :=
    fun p hp hpP => s.nu_lt_one_of_prime p hp hpP
  have hgen := p186ct_bsum_gen q s ?_ hcm hnn hlt
  · refine le_trans (le_of_eq ?_) hgen
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [hnu]
    have : m ≠ 0 := by omega
    simp [ArithmeticFunction.pdiv_apply, this]
  · intro m hm1 hm2 hmc p hp hpm
    apply hP p hp _ _
    · have h1 : (p : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm1 hpm
      have h2 : (p : ℝ) ≤ Real.sqrt s.level := h1.trans hm2
      have h3 : (p : ℝ) ^ 2 ≤ s.level := by
        have := Real.sq_sqrt (by linarith [s.one_le_level] : (0:ℝ) ≤ s.level)
        nlinarith [Real.sqrt_nonneg s.level, Nat.cast_nonneg (α := ℝ) p]
      exact h3
    · intro hpq
      have := Nat.eq_one_of_dvd_coprimes hmc hpm hpq
      exact hp.one_lt.ne' this

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186ct_bsum_filter (q : ℕ) (s : SelbergSieve)
    (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ^ 2 ≤ s.level → ¬ p ∣ q → p ∣ s.prodPrimes) :
    SelbergSieve.selbergBoundingSum s ≥
      ∑ m ∈ (Finset.Icc 1 ⌊Real.sqrt s.level⌋₊).filter (fun m : ℕ => Nat.Coprime m q),
        (1 / (m : ℝ)) := by
  exact p186ct_bsum_filter_aux q s hnu hP
