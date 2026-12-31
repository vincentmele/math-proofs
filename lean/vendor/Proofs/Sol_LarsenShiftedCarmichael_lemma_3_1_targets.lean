/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_3_1_targets`, Prove2Me theorem bb6032b7-6249-59e6-a6a7-d3c273d3f722
  https://prove2.me/theorems/bb6032b7-6249-59e6-a6a7-d3c273d3f722
Submission 19e51f94-cad9-4ce4-bff1-125315baf70e by vincentmele,
  submitted 2026-12-28 01:16 UTC, accepted 2026-12-28 01:17 UTC.
Statement by vincentmele, published 2026-12-26 21:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_3_1_targets`;
  16 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace P246a

open LarsenShiftedCarmichael

/-! ### The squarefree part -/

private theorem sqf_spec (t : ℤ) (ht : t ≠ 0) :
    ∃ s : ℕ, t.natAbs = s ^ 2 * sqf t ∧ sqf t = ∏ ℓ ∈ (sqf t).primeFactors, ℓ ∧
      ∀ ℓ ∈ (sqf t).primeFactors, ℓ.Prime ∧ ℓ ∣ t.natAbs := by
  classical
  have hn : t.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ht
  set n := t.natAbs with hn_def
  have hsqf : sqf t = ∏ p ∈ n.primeFactors with Odd (padicValNat p n), p := by
    unfold sqf
    rw [Finset.prod_filter]
  have hpr : ∀ p ∈ n.primeFactors.filter (fun p => Odd (padicValNat p n)), p.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact hp.1.1
  have hpf : (sqf t).primeFactors = n.primeFactors.filter (fun p => Odd (padicValNat p n)) := by
    rw [hsqf]; exact Nat.primeFactors_prod hpr
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_, ?_, ?_⟩
  · have h1 : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      have := Nat.prod_factorization_pow_eq_self hn
      rw [Finsupp.prod, Nat.support_factorization] at this
      exact this.symm
    rw [hsqf, Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_lhs => rw [h1]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : p.Prime := (Nat.mem_primeFactors.1 hp).1
    rw [Nat.factorization_def n hp']
    by_cases h : Odd (padicValNat p n)
    · simp only [h, if_true]
      rw [← pow_mul, ← pow_succ]
      congr 1
      obtain ⟨j, hj⟩ := h
      omega
    · simp only [h, if_false, mul_one]
      rw [← pow_mul]
      congr 1
      rw [Nat.not_odd_iff_even] at h
      obtain ⟨j, hj⟩ := h
      omega
  · rw [hpf]; exact hsqf
  · intro ℓ hℓ
    rw [hpf] at hℓ
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hℓ
    exact ⟨hℓ.1.1, hℓ.1.2.1⟩

/-! ### Jacobi symbol facts -/

private theorem jac_prod (S : Finset ℕ) (g : ℕ → ℤ) (q : ℕ) :
    jacobiSym (∏ ℓ ∈ S, g ℓ) q = ∏ ℓ ∈ S, jacobiSym (g ℓ) q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, jacobiSym.mul_left, ih]

private theorem jac_neg_one (q : ℕ) (hq4 : q % 4 = 3) : jacobiSym (-1) q = -1 := by
  rw [jacobiSym.at_neg_one (Nat.odd_iff.2 (Nat.odd_of_mod_four_eq_three hq4))]
  exact ZMod.χ₄_nat_three_mod_four hq4

private theorem jac_sq_one (s : ℤ) (q : ℕ) (hq : q.Prime) (hqs : ¬ (q : ℤ) ∣ s) :
    jacobiSym (s ^ 2) q = 1 := by
  apply jacobiSym.sq_one'
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ((Nat.prime_iff_prime_int.1 hq).coprime_iff_not_dvd.2 hqs).symm

private theorem jac_three (q : ℕ) (hq4 : q % 4 = 3) (hq3 : q % 3 = 2) : jacobiSym 3 q = 1 := by
  have h := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := q) (by norm_num) hq4
  have h2 : jacobiSym (q : ℤ) 3 = -1 := by
    rw [jacobiSym.mod_left]
    have : (q : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
    rw [this]
    norm_num
  push_cast at h
  rw [h, h2]; norm_num

private theorem pm_prod (S : Finset ℕ) (g : ℕ → ℤ) (h : ∀ i ∈ S, g i = 1 ∨ g i = -1) :
    (∏ i ∈ S, g i) = 1 ∨ (∏ i ∈ S, g i) = -1 := by
  apply Finset.prod_induction g (fun z => z = 1 ∨ z = -1) _ (Or.inl rfl) h
  intro x y hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-! ### (a) odd order and the Jacobi symbol -/

private theorem part_a (t : ℤ) (q : ℕ) (hq : q.Prime) (hq4 : q % 4 = 3) (hqt : ¬ (q : ℤ) ∣ t) :
    Odd (orderOf (t : ZMod q)) ↔ jacobiSym t q = 1 := by
  have := Fact.mk hq
  have hx : (t : ZMod q) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hm : q - 1 = q / 2 * 2 := by omega
  have hmodd : Odd (q / 2) := by rw [Nat.odd_iff]; omega
  have hpow := legendreSym.eq_pow q t
  have hdvd := ZMod.orderOf_dvd_card_sub_one hx
  constructor
  · intro hodd
    have h1 : orderOf (t : ZMod q) ∣ q / 2 := by
      rw [hm] at hdvd
      exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_two_right.2 hodd) hdvd
    have h2 : (t : ZMod q) ^ (q / 2) = 1 := orderOf_dvd_iff_pow_eq_one.1 h1
    rcases legendreSym.eq_one_or_neg_one q hx with h | h
    · exact h
    · exfalso
      rw [h, h2] at hpow
      simp only [Int.cast_neg, Int.cast_one] at hpow
      exact ZMod.neg_one_ne_one hpow
  · intro hJ
    rw [hJ] at hpow
    simp only [Int.cast_one] at hpow
    exact Odd.of_dvd_nat hmodd (orderOf_dvd_iff_pow_eq_one.2 hpow.symm)

/-! ### (b) the reciprocity formula -/

private theorem part_b (t : ℤ) (ht : Odd t) (q : ℕ) (hq : q.Prime) (hq4 : q % 4 = 3) (hqt : ¬ (q : ℤ) ∣ t) :
    jacobiSym t q =
      Int.sign t * ∏ ℓ ∈ (sqf t).primeFactors, (-1 : ℤ) ^ ((ℓ - 1) / 2) * jacobiSym q ℓ := by
  have ht0 : t ≠ 0 := by rintro rfl; exact absurd ht (by decide)
  obtain ⟨s, hs, hprod, hpr⟩ := sqf_spec t ht0
  have hnodd : Odd t.natAbs := Int.natAbs_odd.2 ht
  have hts : t = Int.sign t * ((s : ℤ) ^ 2 * (∏ ℓ ∈ (sqf t).primeFactors, (ℓ : ℤ))) := by
    conv_lhs => rw [← Int.sign_mul_natAbs t]
    congr 1
    have : ((t.natAbs : ℕ) : ℤ) = ((s ^ 2 * sqf t : ℕ) : ℤ) := by rw [← hs]
    rw [this]
    push_cast
    congr 1
    conv_lhs => rw [hprod]
    push_cast; rfl
  have hqs : ¬ (q : ℤ) ∣ (s : ℤ) := by
    intro h
    apply hqt
    have h1 : (s : ℤ) ∣ t := by
      have : (s : ℤ) ∣ (t.natAbs : ℤ) := by
        rw [hs]; push_cast
        exact Dvd.dvd.mul_right (dvd_pow_self (s : ℤ) two_ne_zero) _
      exact (Int.dvd_natAbs).1 this
    exact dvd_trans h h1
  have hsign : jacobiSym (Int.sign t) q = Int.sign t := by
    rcases lt_or_gt_of_ne ht0 with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, jac_neg_one q hq4]
    · rw [Int.sign_eq_one_of_pos h, jacobiSym.one_left]
  have hterm : ∀ ℓ ∈ (sqf t).primeFactors,
      jacobiSym (ℓ : ℤ) q = (-1 : ℤ) ^ ((ℓ - 1) / 2) * jacobiSym q ℓ := by
    intro ℓ hℓ
    obtain ⟨hℓp, hℓd⟩ := hpr ℓ hℓ
    have hℓodd : Odd ℓ := by
      rcases hℓp.eq_two_or_odd' with h | h
      · exfalso
        subst h
        exact absurd (Odd.of_dvd_nat hnodd hℓd) (by decide)
      · exact h
    have hℓ4 : ℓ % 4 = 1 ∨ ℓ % 4 = 3 := by
      have := Nat.odd_iff.1 hℓodd; omega
    rcases hℓ4 with h | h
    · have := jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.2 (Nat.odd_of_mod_four_eq_three hq4))
      rw [this]
      have he : Even ((ℓ - 1) / 2) := by rw [Nat.even_iff]; omega
      rw [he.neg_one_pow, one_mul]
    · have := jacobiSym.quadratic_reciprocity_three_mod_four h hq4
      rw [this]
      have ho : Odd ((ℓ - 1) / 2) := by rw [Nat.odd_iff]; omega
      rw [ho.neg_one_pow]; ring
  have key : jacobiSym t q = Int.sign t * (1 * ∏ ℓ ∈ (sqf t).primeFactors, jacobiSym (ℓ : ℤ) q) := by
    conv_lhs => rw [hts]
    rw [jacobiSym.mul_left, jacobiSym.mul_left, jac_prod, hsign, jac_sq_one _ q hq hqs]
  rw [key, one_mul]
  congr 1
  exact Finset.prod_congr rfl hterm

/-! ### (c) the classes `E`, `s²`, `3 s²` -/

private theorem part_c (t : ℤ) (q : ℕ) (hq : q.Prime) (hq4 : q % 4 = 3) (hq3 : q % 3 = 2)
    (hqt : ¬ (q : ℤ) ∣ t) :
    (InE t → jacobiSym t q = -1) ∧ ((∃ s : ℤ, t = s ^ 2 ∨ t = 3 * s ^ 2) → jacobiSym t q = 1) := by
  have h3 := jac_three q hq4 hq3
  constructor
  · rintro ⟨s, -, h | h⟩
    · have hqs : ¬ (q : ℤ) ∣ s := fun hd => hqt (h ▸ (dvd_neg.2 (dvd_pow hd two_ne_zero)))
      rw [h, show -s ^ 2 = -1 * s ^ 2 by ring, jacobiSym.mul_left, jac_neg_one q hq4, jac_sq_one s q hq hqs]
      norm_num
    · have hqs : ¬ (q : ℤ) ∣ s := fun hd => hqt (h ▸ (dvd_mul_of_dvd_right (dvd_pow hd two_ne_zero) _))
      rw [h, show -3 * s ^ 2 = -1 * 3 * s ^ 2 by ring, jacobiSym.mul_left, jacobiSym.mul_left,
        jac_neg_one q hq4, jac_sq_one s q hq hqs, h3]
      norm_num
  · rintro ⟨s, h | h⟩
    · have hqs : ¬ (q : ℤ) ∣ s := fun hd => hqt (h ▸ dvd_pow hd two_ne_zero)
      rw [h, jac_sq_one s q hq hqs]
    · have hqs : ¬ (q : ℤ) ∣ s := fun hd => hqt (h ▸ (dvd_mul_of_dvd_right (dvd_pow hd two_ne_zero) _))
      rw [h, jacobiSym.mul_left, jac_sq_one s q hq hqs, h3]; norm_num


/-! ### (d) choice of the class -/

private theorem pm_mul (x y : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private theorem exists_residue (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (B : ℤ) (hB : B = 1 ∨ B = -1) :
    ∃ x : ℕ, 2 ≤ x ∧ x < ℓ ∧ jacobiSym (x : ℤ) ℓ = B := by
  rcases hB with rfl | rfl
  · refine ⟨4, by norm_num, by omega, ?_⟩
    have : jacobiSym ((2 : ℤ) ^ 2) ℓ = 1 := by
      apply jacobiSym.sq_one'
      rw [← Int.isCoprime_iff_gcd_eq_one]
      have h2 : ¬ (ℓ : ℤ) ∣ 2 := by
        intro h
        have : ℓ ∣ 2 := by exact_mod_cast h
        have := Nat.le_of_dvd (by norm_num) this
        omega
      exact ((Nat.prime_iff_prime_int.1 hℓ).coprime_iff_not_dvd.2 h2).symm
    simpa using this
  · have hf := Fact.mk hℓ
    have hchar : ringChar (ZMod ℓ) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]; omega
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
    have hval : a.val < ℓ := ZMod.val_lt a
    refine ⟨a.val, ?_, hval, ?_⟩
    · by_contra hlt
      have : a.val = 0 ∨ a.val = 1 := by omega
      apply ha
      rcases this with h | h
      · have : a = 0 := by rw [← ZMod.natCast_zmod_val a, h]; simp
        rw [this]; exact ⟨0, by simp⟩
      · have : a = 1 := by rw [← ZMod.natCast_zmod_val a, h]; simp
        rw [this]; exact ⟨1, by simp⟩
    · rw [← jacobiSym.legendreSym.to_jacobiSym]
      apply (legendreSym.eq_neg_one_iff' ℓ).2
      rw [ZMod.natCast_zmod_val]; exact ha

private theorem core (t : ℤ) (ht : Odd t) (hnE : ¬ InE t) :
    ∃ r : ℕ → ℕ, (∀ ℓ, ℓ.Prime → 2 < ℓ → 2 ≤ r ℓ ∧ r ℓ < ℓ) ∧
      Int.sign t * ∏ ℓ ∈ (sqf t).primeFactors,
        ((-1 : ℤ) ^ ((ℓ - 1) / 2) * jacobiSym (r ℓ : ℤ) ℓ) = 1 := by
  classical
  have ht0 : t ≠ 0 := by rintro rfl; exact absurd ht (by decide)
  obtain ⟨s, hs, hprod, hpr⟩ := sqf_spec t ht0
  have hnodd : Odd t.natAbs := Int.natAbs_odd.2 ht
  set T := (sqf t).primeFactors with hT
  have hT3 : ∀ ℓ ∈ T, ℓ.Prime ∧ 2 < ℓ := by
    intro ℓ hℓ
    obtain ⟨hp, hd⟩ := hpr ℓ hℓ
    refine ⟨hp, ?_⟩
    rcases hp.eq_two_or_odd' with h | h
    · exfalso; subst h; exact absurd (Odd.of_dvd_nat hnodd hd) (by decide)
    · have := hp.two_le
      have h2 : ℓ ≠ 2 := by rintro rfl; exact absurd h (by decide)
      omega
  have hJ2 : ∀ ℓ ∈ T, jacobiSym (2 : ℤ) ℓ = 1 ∨ jacobiSym (2 : ℤ) ℓ = -1 := by
    intro ℓ hℓ
    obtain ⟨hp, hl⟩ := hT3 ℓ hℓ
    apply jacobiSym.eq_one_or_neg_one
    rw [← Int.isCoprime_iff_gcd_eq_one]
    have h2 : ¬ (ℓ : ℤ) ∣ 2 := by
      intro h
      have : ℓ ∣ 2 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) this
      omega
    exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 h2).symm
  have hsign : Int.sign t = 1 ∨ Int.sign t = -1 := by
    rcases lt_or_gt_of_ne ht0 with h | h
    · right; exact Int.sign_eq_neg_one_of_neg h
    · left; exact Int.sign_eq_one_of_pos h
  by_cases h5 : ∃ ℓ₀ ∈ T, 5 ≤ ℓ₀
  · obtain ⟨ℓ₀, hℓ₀, hℓ₀5⟩ := h5
    obtain ⟨hp₀, -⟩ := hT3 ℓ₀ hℓ₀
    set g : ℕ → ℤ := fun ℓ => (-1 : ℤ) ^ ((ℓ - 1) / 2) * jacobiSym (2 : ℤ) ℓ with hg
    have hgpm : ∀ ℓ ∈ T, g ℓ = 1 ∨ g ℓ = -1 := by
      intro ℓ hℓ
      refine pm_mul _ _ ?_ (hJ2 ℓ hℓ)
      rcases neg_one_pow_eq_or ℤ ((ℓ - 1) / 2) with h | h
      · left; exact h
      · right; exact h
    set B : ℤ := Int.sign t * (∏ ℓ ∈ T.erase ℓ₀, g ℓ) * (-1 : ℤ) ^ ((ℓ₀ - 1) / 2) with hB
    have hBpm : B = 1 ∨ B = -1 := by
      have h1 := pm_prod (T.erase ℓ₀) g (fun i hi => hgpm i (Finset.mem_of_mem_erase hi))
      have h2 : (-1 : ℤ) ^ ((ℓ₀ - 1) / 2) = 1 ∨ (-1 : ℤ) ^ ((ℓ₀ - 1) / 2) = -1 :=
        neg_one_pow_eq_or ℤ _
      exact pm_mul _ _ (pm_mul _ _ hsign h1) h2
    obtain ⟨x₀, hx2, hxl, hxJ⟩ := exists_residue ℓ₀ hp₀ hℓ₀5 B hBpm
    refine ⟨fun ℓ => if ℓ = ℓ₀ then x₀ else 2, ?_, ?_⟩
    · intro ℓ hp hl
      by_cases h : ℓ = ℓ₀
      · simp only [h, if_true]; exact ⟨hx2, hxl⟩
      · simp only [h, if_false]; exact ⟨le_rfl, hl⟩
    · rw [← Finset.mul_prod_erase T _ hℓ₀]
      have hrest : ∏ ℓ ∈ T.erase ℓ₀, ((-1 : ℤ) ^ ((ℓ - 1) / 2) *
          jacobiSym (((fun ℓ => if ℓ = ℓ₀ then x₀ else 2) ℓ : ℕ) : ℤ) ℓ) = ∏ ℓ ∈ T.erase ℓ₀, g ℓ := by
        apply Finset.prod_congr rfl
        intro ℓ hℓ
        have hne : ℓ ≠ ℓ₀ := Finset.ne_of_mem_erase hℓ
        simp only [hne, if_false, hg]
        norm_num
      rw [hrest]
      simp only [if_true]
      rw [hxJ]
      have hBB : B * B = 1 := by rcases hBpm with h | h <;> rw [h] <;> norm_num
      calc Int.sign t * ((-1 : ℤ) ^ ((ℓ₀ - 1) / 2) * B * ∏ ℓ ∈ T.erase ℓ₀, g ℓ)
          = B * B := by rw [hB]; ring
        _ = 1 := hBB
  · push Not at h5
    have hsub : T ⊆ {3} := by
      intro ℓ hℓ
      obtain ⟨hp, hl⟩ := hT3 ℓ hℓ
      have := h5 ℓ hℓ
      have h4 : ℓ = 3 ∨ ℓ = 4 := by omega
      rcases h4 with h | h
      · simp [h]
      · exfalso; subst h; exact absurd hp (by norm_num)
    have hsodd : Odd s := by
      have h1 : Odd (s ^ 2 * sqf t) := hs ▸ hnodd
      have h2 : Odd (s ^ 2) := (Nat.odd_mul.1 h1).1
      by_contra hns
      rw [Nat.not_odd_iff_even] at hns
      exact (Nat.not_even_iff_odd.2 h2) (Nat.even_pow.2 ⟨hns, two_ne_zero⟩)
    have hpos : 0 < t := by
      by_contra hneg
      have hneg' : t < 0 := lt_of_le_of_ne (not_lt.1 hneg) ht0
      have hnat : (t.natAbs : ℤ) = -t := by omega
      have hs' : (t.natAbs : ℤ) = (s : ℤ) ^ 2 * (sqf t : ℤ) := by exact_mod_cast hs
      have hsO : Odd (s : ℤ) := by exact_mod_cast hsodd
      rcases Finset.subset_singleton_iff.1 hsub with h | h
      · have h1 : sqf t = 1 := by rw [hprod, h]; simp
        have key : -t = (s : ℤ) ^ 2 * ((sqf t : ℕ) : ℤ) := by rw [← hnat]; exact hs'
        rw [h1] at key
        apply hnE
        exact ⟨s, hsO, Or.inl (by push_cast at key; linarith)⟩
      · have h1 : sqf t = 3 := by rw [hprod, h]; simp
        have key : -t = (s : ℤ) ^ 2 * ((sqf t : ℕ) : ℤ) := by rw [← hnat]; exact hs'
        rw [h1] at key
        apply hnE
        exact ⟨s, hsO, Or.inr (by push_cast at key; linarith)⟩
    refine ⟨fun _ => 2, fun ℓ hp hl => ⟨le_rfl, hl⟩, ?_⟩
    rw [Int.sign_eq_one_of_pos hpos, one_mul]
    rcases Finset.subset_singleton_iff.1 hsub with h | h
    · rw [h]; simp
    · rw [h]
      simp only [Finset.prod_singleton]
      norm_num

/-! ### the moduli `K` -/

private theorem K_facts (t : ℤ) (ht : Odd t) :
    (∀ ℓ ∈ (Klcm t).primeFactors, ℓ.Prime ∧ 2 < ℓ) ∧
    (∀ ℓ ∈ (sqf t).primeFactors, ℓ ∈ (Klcm t).primeFactors) ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → q ∈ (Klcm t).primeFactors) := by
  have ht0 : t ≠ 0 := by rintro rfl; exact absurd ht (by decide)
  have hn : t.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ht0
  have hnodd : Odd t.natAbs := Int.natAbs_odd.2 ht
  have hrad0 : rad t.natAbs ≠ 0 := by
    unfold rad
    exact Finset.prod_ne_zero_iff.2 fun p hp => (Nat.mem_primeFactors.1 hp).1.ne_zero
  have hK0 : Klcm t ≠ 0 := Nat.lcm_ne_zero (by norm_num) hrad0
  have hdvd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t.natAbs → ℓ ∈ (Klcm t).primeFactors := by
    intro ℓ hℓ hd
    rw [Nat.mem_primeFactors]
    refine ⟨hℓ, ?_, hK0⟩
    have h1 : ℓ ∣ rad t.natAbs := by
      unfold rad
      exact Finset.dvd_prod_of_mem (fun p => p) (Nat.mem_primeFactors.2 ⟨hℓ, hd, hn⟩)
    exact dvd_trans h1 (Nat.dvd_lcm_right 3 _)
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.1 hℓ
    refine ⟨hp, ?_⟩
    have hne : ℓ ≠ 2 := by
      rintro rfl
      have h3 : 2 ∣ 3 * rad t.natAbs :=
        dvd_trans hd (Nat.lcm_dvd (dvd_mul_right 3 _) (dvd_mul_left _ 3))
      rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h3 with h | h
      · omega
      · unfold rad at h
        obtain ⟨p, hp', hpd⟩ := (Prime.dvd_finset_prod_iff Nat.prime_two.prime _).1 h
        have hpp := (Nat.mem_primeFactors.1 hp')
        have : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp.1).1 hpd).symm
        subst this
        exact absurd (Odd.of_dvd_nat hnodd hpp.2.1) (by decide)
    have := hp.two_le
    omega
  · intro ℓ hℓ
    obtain ⟨hp, hd⟩ := (sqf_spec t ht0).choose_spec.2.2 ℓ hℓ
    exact hdvd ℓ hp hd
  · intro q hq hd
    exact hdvd q hq (Int.natCast_dvd.1 hd)

private theorem crt_c (Pr : Finset ℕ) (hPr : ∀ ℓ ∈ Pr, ℓ.Prime ∧ 2 < ℓ) (r : ℕ → ℕ) :
    ∃ c : ℤ, c % 4 = 3 ∧ ∀ ℓ ∈ Pr, c ≡ r ℓ [ZMOD ℓ] := by
  classical
  let a : ℕ → ℕ := fun i => if i = 4 then 3 else r i
  have hs : ∀ i ∈ insert 4 Pr, (id i) ≠ 0 := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | h
    · norm_num
    · exact (hPr i h).1.ne_zero
  have hpp : Set.Pairwise (↑(insert 4 Pr) : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro i hi j hj hij
    simp only [Function.onFun, id]
    have hcop4 : ∀ ℓ ∈ Pr, Nat.Coprime 4 ℓ := by
      intro ℓ hℓ
      obtain ⟨hp, hl⟩ := hPr ℓ hℓ
      have : Nat.Coprime (2 ^ 2) ℓ := Nat.Coprime.pow_left 2
        ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))
      simpa using this
    rcases Finset.mem_insert.1 (by exact_mod_cast hi) with rfl | hi'
    · rcases Finset.mem_insert.1 (by exact_mod_cast hj) with rfl | hj'
      · exact absurd rfl hij
      · exact hcop4 j hj'
    · rcases Finset.mem_insert.1 (by exact_mod_cast hj) with rfl | hj'
      · exact (hcop4 i hi').symm
      · exact (Nat.coprime_primes (hPr i hi').1 (hPr j hj').1).2 hij
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a id (insert 4 Pr) hs hpp
  refine ⟨k, ?_, ?_⟩
  · have := hk 4 (Finset.mem_insert_self _ _)
    simp only [id, a, if_true] at this
    unfold Nat.ModEq at this
    omega
  · intro ℓ hℓ
    have := hk ℓ (Finset.mem_insert_of_mem hℓ)
    have hne : ℓ ≠ 4 := by
      rintro rfl
      exact absurd (hPr 4 hℓ).1 (by norm_num)
    simp only [id, a, hne, if_false] at this
    exact Int.natCast_modEq_iff.2 this

private theorem main_B (t : ℤ) (ht : Odd t) (hnE : ¬ InE t) :
    ∃ c : ℤ, c % 4 = 3 ∧
      (∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) ∧
      ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] →
        q % 4 = 3 ∧ ¬ (q : ℤ) ∣ t ∧ jacobiSym t q = 1 := by
  obtain ⟨r, hr, hprod⟩ := core t ht hnE
  obtain ⟨hK1, hK2, hK3⟩ := K_facts t ht
  obtain ⟨c, hc4, hcℓ⟩ := crt_c (Klcm t).primeFactors hK1 r
  have hnd : ∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1 := by
    intro ℓ hℓ
    obtain ⟨hp, hl⟩ := hK1 ℓ hℓ
    obtain ⟨hr1, hr2⟩ := hr ℓ hp hl
    have hd : (ℓ : ℤ) ∣ (r ℓ : ℤ) - c := Int.modEq_iff_dvd.1 (hcℓ ℓ hℓ)
    have hrpos : (0 : ℤ) < r ℓ := by exact_mod_cast (by omega : 0 < r ℓ)
    have hrlt : (r ℓ : ℤ) < ℓ := by exact_mod_cast hr2
    constructor
    · intro h
      have : (ℓ : ℤ) ∣ (r ℓ : ℤ) := by
        have := dvd_add hd h; simpa using this
      obtain ⟨m, hm⟩ := this
      have hℓpos : (0 : ℤ) < ℓ := by exact_mod_cast hp.pos
      have h1 : 0 < m := by
        by_contra hm0; push Not at hm0; nlinarith
      have h2 : m < 1 := by
        by_contra hm1; push Not at hm1; nlinarith
      omega
    · intro h
      have : (ℓ : ℤ) ∣ (r ℓ : ℤ) - 1 := by
        have := dvd_add hd h; simpa using this
      obtain ⟨m, hm⟩ := this
      have hℓpos : (0 : ℤ) < ℓ := by exact_mod_cast hp.pos
      have hr21 : (2 : ℤ) ≤ r ℓ := by exact_mod_cast hr1
      have h1 : 0 < m := by
        by_contra hm0; push Not at hm0; nlinarith
      have h2 : m < 1 := by
        by_contra hm1; push Not at hm1; nlinarith
      omega
  refine ⟨c, hc4, hnd, ?_⟩
  intro q hq hmod
  have hdvd4 : ((4 : ℕ) : ℤ) ∣ ((4 * Klcm t : ℕ) : ℤ) := by
    push_cast; exact dvd_mul_right _ _
  have hmod4 : (q : ℤ) ≡ c [ZMOD 4] := by
    have := hmod.of_dvd hdvd4; simpa using this
  have hq4 : q % 4 = 3 := by
    unfold Int.ModEq at hmod4; omega
  have hmodℓ : ∀ ℓ ∈ (Klcm t).primeFactors, (q : ℤ) ≡ r ℓ [ZMOD ℓ] := by
    intro ℓ hℓ
    have hℓK : (ℓ : ℤ) ∣ ((4 * Klcm t : ℕ) : ℤ) := by
      have : ℓ ∣ 4 * Klcm t := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hℓ) 4
      exact_mod_cast this
    exact (hmod.of_dvd hℓK).trans (hcℓ ℓ hℓ)
  have hqt : ¬ (q : ℤ) ∣ t := by
    intro hd
    have hqK := hK3 q hq hd
    have h1 := (hmod.of_dvd (by
      have : q ∣ 4 * Klcm t := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqK) 4
      exact_mod_cast this : (q : ℤ) ∣ ((4 * Klcm t : ℕ) : ℤ)))
    apply (hnd q hqK).1
    have h2 : (q : ℤ) ∣ c - q := Int.modEq_iff_dvd.1 h1
    have : (q : ℤ) ∣ c := by
      have := dvd_add h2 (dvd_refl (q : ℤ)); simpa using this
    exact this
  refine ⟨hq4, hqt, ?_⟩
  rw [part_b t ht q hq hq4 hqt]
  have : ∏ ℓ ∈ (sqf t).primeFactors, ((-1 : ℤ) ^ ((ℓ - 1) / 2) * jacobiSym (q : ℤ) ℓ) =
      ∏ ℓ ∈ (sqf t).primeFactors, ((-1 : ℤ) ^ ((ℓ - 1) / 2) * jacobiSym (r ℓ : ℤ) ℓ) := by
    apply Finset.prod_congr rfl
    intro ℓ hℓ
    rw [jacobiSym.mod_left' (hmodℓ ℓ (hK2 ℓ hℓ))]
  rw [this, hprod]

private theorem solution_aux (t : ℤ) (ht : Odd t) :
    (∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ (q : ℤ) ∣ t →
      (Odd (orderOf (t : ZMod q)) ↔ jacobiSym t q = 1) ∧
      jacobiSym t q =
        Int.sign t * ∏ ℓ ∈ (sqf t).primeFactors, (-1 : ℤ) ^ ((ℓ - 1) / 2) * jacobiSym q ℓ ∧
      (q % 3 = 2 →
        (InE t → jacobiSym t q = -1) ∧ ((∃ s : ℤ, t = s ^ 2 ∨ t = 3 * s ^ 2) → jacobiSym t q = 1))) ∧
    (¬ InE t → ∃ c : ℤ, c % 4 = 3 ∧
      (∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) ∧
      ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1) ∧
    (InE t → ∀ q : ℕ, q.Prime → q % 4 = 3 → q % 3 = 2 → ¬ (q : ℤ) ∣ t →
      ¬ Odd (orderOf (t : ZMod q))) ∧
    (¬ InE t → ∃ c : ℤ, c % 4 = 3 ∧
      (∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) ∧
      ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → Odd (orderOf (t : ZMod q))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq hq4 hqt
    exact ⟨part_a t q hq hq4 hqt, part_b t ht q hq hq4 hqt, fun hq3 => part_c t q hq hq4 hq3 hqt⟩
  · intro hnE
    obtain ⟨c, h4, hc, hq⟩ := main_B t ht hnE
    exact ⟨c, h4, hc, fun q hq' hmod => (hq q hq' hmod).2.2⟩
  · intro hE q hq hq4 hq3 hqt hodd
    have := (part_a t q hq hq4 hqt).1 hodd
    rw [(part_c t q hq hq4 hq3 hqt).1 hE] at this
    norm_num at this
  · intro hnE
    obtain ⟨c, h4, hc, hq⟩ := main_B t ht hnE
    refine ⟨c, h4, hc, fun q hq' hmod => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hq q hq' hmod
    exact (part_a t q hq' h1 h2).2 h3

end P246a

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_3_1_targets (t : ℤ) (ht : Odd t) :
    (∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ (q : ℤ) ∣ t →
      (Odd (orderOf (t : ZMod q)) ↔ jacobiSym t q = 1) ∧
      jacobiSym t q =
        Int.sign t * ∏ ℓ ∈ (sqf t).primeFactors, (-1 : ℤ) ^ ((ℓ - 1) / 2) * jacobiSym q ℓ ∧
      (q % 3 = 2 →
        (InE t → jacobiSym t q = -1) ∧ ((∃ s : ℤ, t = s ^ 2 ∨ t = 3 * s ^ 2) → jacobiSym t q = 1))) ∧
    (¬ InE t → ∃ c : ℤ, c % 4 = 3 ∧
      (∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) ∧
      ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → jacobiSym t q = 1) ∧
    (InE t → ∀ q : ℕ, q.Prime → q % 4 = 3 → q % 3 = 2 → ¬ (q : ℤ) ∣ t →
      ¬ Odd (orderOf (t : ZMod q))) ∧
    (¬ InE t → ∃ c : ℤ, c % 4 = 3 ∧
      (∀ ℓ ∈ (Klcm t).primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) ∧
      ∀ q : ℕ, q.Prime → (q : ℤ) ≡ c [ZMOD (4 * Klcm t : ℕ)] → Odd (orderOf (t : ZMod q))) :=
  P246a.solution_aux t ht
