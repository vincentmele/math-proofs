/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_9_4_residues`, Prove2Me theorem 880aa8d2-baca-5a93-8e9e-3b87ceb256f8
  https://prove2.me/theorems/880aa8d2-baca-5a93-8e9e-3b87ceb256f8
Submission 044c727e-7aa4-4e65-9977-8b490dd7acc4 by vincentmele,
  submitted 2026-12-29 18:46 UTC, accepted 2026-12-29 18:47 UTC.
Statement by vincentmele, published 2026-12-29 18:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_4_residues`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace P257E1

/-- Congruences are preserved by finite products of integers. -/
private theorem prod_modEq_int {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (n : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) : ∏ i ∈ s, f i ≡ ∏ i ∈ s, g i [ZMOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The local requirements at the prime `ℓ` for the vector `t`: the data `a_i` will be chosen with
`a_i ≡ t_i` modulo the `ℓ`-part of `lcm(q, 4)`. -/
private def Loc (q : ℕ) (a : ℤ) {k : ℕ} (ℓ : ℕ) (t : Fin k → ℤ) : Prop :=
  (ℓ = 2 → ∀ i, t i ≡ 3 [ZMOD 4]) ∧
  (ℓ ≠ 2 → ∀ i, ¬ (ℓ : ℤ) ∣ t i ∧ ¬ (ℓ : ℤ) ∣ t i - 1) ∧
  ∀ j : ℕ, ℓ ^ j ∣ q → (∏ i, t i) ≡ a [ZMOD (ℓ : ℤ) ^ j]

/-- Chinese remainder theorem over a finite set of primes, with integer targets. -/
private theorem crt_int (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) (e : ℕ → ℕ) (t : ℕ → ℤ) :
    ∃ x : ℤ, ∀ ℓ ∈ T, x ≡ t ℓ [ZMOD (ℓ : ℤ) ^ e ℓ] := by
  have hs : ∀ ℓ ∈ T, ℓ ^ e ℓ ≠ 0 := fun ℓ h => pow_ne_zero _ (hT ℓ h).ne_zero
  have pp : Set.Pairwise (T : Set ℕ) (Function.onFun Nat.Coprime fun ℓ => ℓ ^ e ℓ) := by
    intro a ha b hb hab
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hT a ha) (hT b hb)).2 hab)
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset
    (fun ℓ => (t ℓ % (((ℓ ^ e ℓ : ℕ)) : ℤ)).toNat) (fun ℓ => ℓ ^ e ℓ) T hs pp
  refine ⟨k, fun ℓ hℓ => ?_⟩
  have h1 := hk ℓ hℓ
  have hpos : (0 : ℤ) < ((ℓ ^ e ℓ : ℕ) : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (hs ℓ hℓ)
  have h2 : ((k : ℕ) : ℤ) ≡ (((t ℓ % (((ℓ ^ e ℓ : ℕ)) : ℤ)).toNat : ℕ) : ℤ)
      [ZMOD ((ℓ ^ e ℓ : ℕ) : ℤ)] := Int.natCast_modEq_iff.2 h1
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')] at h2
  have h3 := h2.trans (Int.mod_modEq (t ℓ) _)
  simpa using h3

private theorem dvd_transfer (ℓ A T c : ℤ) (h : A ≡ T [ZMOD ℓ]) (hd : ℓ ∣ A - c) : ℓ ∣ T - c := by
  have h1 := Int.modEq_iff_dvd.1 h
  have : T - c = (T - A) + (A - c) := by ring
  rw [this]; exact dvd_add h1 hd

/-- Assembling local solutions by the Chinese remainder theorem. -/
private theorem assemble (q : ℕ) (hq : 0 < q) (a : ℤ) (k : ℕ)
    (hloc : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.lcm q 4 → ∃ t : Fin k → ℤ, Loc q a ℓ t) :
    ∃ as : Fin k → ℤ,
      (∀ i, Int.gcd (as i) (Nat.lcm q 4) = 1 ∧ as i ≡ 3 [ZMOD 4] ∧
        ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as i - 1) ∧
      (∏ i, as i) ≡ a [ZMOD q] := by
  classical
  set Q := Nat.lcm q 4 with hQ
  have hQ0 : Q ≠ 0 := Nat.lcm_ne_zero hq.ne' (by norm_num)
  let T : ℕ → Fin k → ℤ := fun ℓ =>
    if h : ℓ.Prime ∧ ℓ ∣ Q then Classical.choose (hloc ℓ h.1 h.2) else fun _ => 0
  have hT : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Q → Loc q a ℓ (T ℓ) := by
    intro ℓ h1 h2
    simp only [T, dif_pos (And.intro h1 h2)]
    exact Classical.choose_spec (hloc ℓ h1 h2)
  have hcrt : ∀ i : Fin k, ∃ x : ℤ, ∀ ℓ ∈ Q.primeFactors, x ≡ T ℓ i [ZMOD (ℓ : ℤ) ^ Q.factorization ℓ] :=
    fun i => crt_int Q.primeFactors (fun ℓ h => Nat.prime_of_mem_primeFactors h)
      (fun ℓ => Q.factorization ℓ) (fun ℓ => T ℓ i)
  choose A hA using hcrt
  -- weakening of the congruences
  have hweak : ∀ i, ∀ ℓ ∈ Q.primeFactors, ∀ j, j ≤ Q.factorization ℓ →
      A i ≡ T ℓ i [ZMOD (ℓ : ℤ) ^ j] := by
    intro i ℓ hℓ j hj
    refine Int.ModEq.of_dvd ?_ (hA i ℓ hℓ)
    exact pow_dvd_pow _ hj
  have hmem : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Q → ℓ ∈ Q.primeFactors := fun ℓ h1 h2 =>
    Nat.mem_primeFactors.2 ⟨h1, h2, hQ0⟩
  have hfac1 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Q → 1 ≤ Q.factorization ℓ := fun ℓ h1 h2 =>
    (h1.dvd_iff_one_le_factorization hQ0).1 h2
  -- the prime 2
  have h4Q : 4 ∣ Q := Nat.dvd_lcm_right q 4
  have h2Q : 2 ∣ Q := dvd_trans (by norm_num) h4Q
  have hfac2 : 2 ≤ Q.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hQ0).1 (by simpa using h4Q)
  have hmod4 : ∀ i, A i ≡ 3 [ZMOD 4] := by
    intro i
    have h1 := hweak i 2 (hmem 2 Nat.prime_two h2Q) 2 hfac2
    have h2 := ((hT 2 Nat.prime_two h2Q).1 rfl i)
    have h3 : A i ≡ T 2 i [ZMOD 4] := by simpa using h1
    exact h3.trans h2
  -- odd primes of q
  have hodd : ∀ i, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q → ℓ ≠ 2 →
      ¬ (ℓ : ℤ) ∣ A i ∧ ¬ (ℓ : ℤ) ∣ A i - 1 := by
    intro i ℓ hℓ hℓq hℓ2
    have hℓQ : ℓ ∣ Q := dvd_trans hℓq (Nat.dvd_lcm_left q 4)
    have h1 := hweak i ℓ (hmem ℓ hℓ hℓQ) 1 (hfac1 ℓ hℓ hℓQ)
    have h1' : A i ≡ T ℓ i [ZMOD (ℓ : ℤ)] := by simpa using h1
    have h2 := (hT ℓ hℓ hℓQ).2.1 hℓ2 i
    constructor
    · intro hd
      apply h2.1
      have := dvd_transfer (ℓ : ℤ) (A i) (T ℓ i) 0 h1' (by simpa using hd)
      simpa using this
    · intro hd
      exact h2.2 (dvd_transfer (ℓ : ℤ) (A i) (T ℓ i) 1 h1' hd)
  refine ⟨A, fun i => ⟨?_, hmod4 i, fun ℓ hℓ hℓ2 => ?_⟩, ?_⟩
  · -- gcd with Q
    have hcop : Nat.Coprime (A i).natAbs Q := by
      refine Nat.coprime_of_dvd fun p hp hpA hpQ => ?_
      have hpA' : (p : ℤ) ∣ A i := Int.natCast_dvd.2 hpA
      have hpq : p ∣ q * 4 := dvd_trans hpQ (Nat.lcm_dvd_mul q 4)
      rcases hp.dvd_mul.1 hpq with hpq | hp4
      · by_cases hp2 : p = 2
        · subst hp2
          have := hmod4 i
          unfold Int.ModEq at this
          omega
        · exact (hodd i p hp hpq hp2).1 hpA'
      · have : p = 2 := by
          have hp4' : p ∣ 2 ^ 2 := by simpa using hp4
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hp4')
        subst this
        have := hmod4 i
        unfold Int.ModEq at this
        omega
    simpa [Int.gcd] using hcop
  · exact (hodd i ℓ (Nat.prime_of_mem_primeFactors hℓ) (Nat.dvd_of_mem_primeFactors hℓ) hℓ2).2
  · -- the product
    have hnat : (q : ℤ) ∣ a - ∏ i, A i := by
      rw [Int.natCast_dvd]
      refine (Nat.dvd_iff_prime_pow_dvd_dvd _ q).2 ?_
      intro p j hp hpj
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      have hpq : p ∣ q := dvd_trans (dvd_pow_self p hj.ne') hpj
      have hpQ : p ∣ Q := dvd_trans hpq (Nat.dvd_lcm_left q 4)
      have hjle : j ≤ Q.factorization p := by
        have : p ^ j ∣ Q := dvd_trans hpj (Nat.dvd_lcm_left q 4)
        exact (hp.pow_dvd_iff_le_factorization hQ0).1 this
      have hprod1 : (∏ i, A i) ≡ ∏ i, T p i [ZMOD (p : ℤ) ^ j] :=
        prod_modEq_int _ _ _ _ fun i _ => hweak i p (hmem p hp hpQ) j hjle
      have hprod2 := (hT p hp hpQ).2.2 j hpj
      have h5 : ((p : ℤ) ^ j) ∣ a - ∏ i, A i := Int.modEq_iff_dvd.1 (hprod1.trans hprod2)
      exact Int.natCast_dvd.1 (by exact_mod_cast h5)
    exact Int.modEq_iff_dvd.2 hnat

private theorem cop_of_gcd (q : ℕ) (a : ℤ) (ha : Int.gcd a q = 1) (p : ℕ) (hp : p.Prime) (hpq : p ∣ q) :
    ¬ (p : ℤ) ∣ a := by
  intro h
  have h1 : (p : ℤ) ∣ (Int.gcd a q : ℤ) := Int.dvd_coe_gcd h (by exact_mod_cast hpq)
  rw [ha] at h1
  have : p ∣ 1 := by exact_mod_cast h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

/-- Two units modulo a prime power `ℓ^e`, both `≢ 0, 1` modulo `ℓ`, with a prescribed product (`ℓ ≥ 5`). -/
private theorem loc5 (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (e : ℕ) (he : 1 ≤ e) (a' : ℤ)
    (ha' : ¬ (ℓ : ℤ) ∣ a') :
    ∃ x y : ℤ, ¬ (ℓ : ℤ) ∣ x ∧ ¬ (ℓ : ℤ) ∣ x - 1 ∧ ¬ (ℓ : ℤ) ∣ y ∧ ¬ (ℓ : ℤ) ∣ y - 1 ∧
      x * y ≡ a' [ZMOD (ℓ : ℤ) ^ e] := by
  have hnd : ∀ m : ℤ, 0 < m → m < ℓ → ¬ (ℓ : ℤ) ∣ m := by
    intro m hm hml hd
    have := Int.le_of_dvd hm hd
    omega
  obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ x ∧ ¬ (ℓ : ℤ) ∣ x - 1 ∧ ¬ (ℓ : ℤ) ∣ x - a' := by
    by_cases h2 : (ℓ : ℤ) ∣ 2 - a'
    · refine ⟨3, hnd 3 (by norm_num) (by omega), by have := hnd 2 (by norm_num) (by omega); simpa using this, ?_⟩
      intro h3
      have := dvd_sub h3 h2
      have h1 : (ℓ : ℤ) ∣ 1 := by simpa using this
      exact hnd 1 (by norm_num) (by omega) h1
    · exact ⟨2, hnd 2 (by norm_num) (by omega), by simpa using hnd 1 (by norm_num) (by omega), h2⟩
  have hcop : IsCoprime (ℓ : ℤ) x :=
    ((Nat.prime_iff_prime_int.mp hℓ).irreducible.coprime_iff_not_dvd).2 hx1
  obtain ⟨u, v, huv⟩ := hcop.pow_left (m := e)
  have hxy : x * (a' * v) = a' - (ℓ : ℤ) ^ e * (a' * u) := by linear_combination a' * huv
  have hdℓe : (ℓ : ℤ) ∣ (ℓ : ℤ) ^ e := dvd_pow_self _ (by omega)
  refine ⟨x, a' * v, hx1, hx2, ?_, ?_, ?_⟩
  · intro hy
    apply ha'
    have h1 : (ℓ : ℤ) ∣ x * (a' * v) := dvd_mul_of_dvd_right hy x
    have h2 : a' = x * (a' * v) + (ℓ : ℤ) ^ e * (a' * u) := by rw [hxy]; ring
    rw [h2]
    exact dvd_add h1 (dvd_mul_of_dvd_left hdℓe _)
  · intro hy
    apply hx3
    have h1 : (ℓ : ℤ) ∣ x * (a' * v - 1) := dvd_mul_of_dvd_right hy x
    have h2 : x - a' = -(x * (a' * v - 1) + (ℓ : ℤ) ^ e * (a' * u)) := by
      have : x * (a' * v - 1) = x * (a' * v) - x := by ring
      rw [this, hxy]; ring
    rw [h2]
    exact (dvd_add h1 (dvd_mul_of_dvd_left hdℓe _)).neg_right
  · exact Int.modEq_iff_dvd.2 ⟨a' * u, by rw [hxy]; ring⟩

private theorem two_adic_odd (q : ℕ) (a : ℤ) (ha2 : 2 ∣ q → a % 2 = 1) (h4 : ¬ 4 ∣ q) (P : ℤ) (hP : P % 2 = 1) :
    ∀ j : ℕ, 2 ^ j ∣ q → P ≡ a [ZMOD ((2 : ℕ) : ℤ) ^ j] := by
  intro j hj
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · interval_cases j
    · simp [Int.modEq_one]
    · have := ha2 (by simpa using hj)
      simp only [pow_one, Nat.cast_ofNat]
      unfold Int.ModEq
      omega
  · exact absurd (dvd_trans (pow_dvd_pow 2 hj2) hj) (by simpa using h4)

private theorem prime_dvd_q (q ℓ : ℕ) (hℓ : ℓ.Prime) (hℓQ : ℓ ∣ Nat.lcm q 4) (h2 : ℓ ≠ 2) : ℓ ∣ q := by
  have hpq : ℓ ∣ q * 4 := dvd_trans hℓQ (Nat.lcm_dvd_mul q 4)
  rcases hℓ.dvd_mul.1 hpq with h | h
  · exact h
  · exfalso
    have hp4' : ℓ ∣ 2 ^ 2 := by simpa using h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 (hℓ.dvd_of_dvd_pow hp4'))

private theorem five_le (ℓ : ℕ) (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h3 : ℓ ≠ 3) : 5 ≤ ℓ := by
  have := hℓ.two_le
  by_contra hlt
  interval_cases ℓ
  · exact h2 rfl
  · exact h3 rfl
  · norm_num at hℓ

private theorem loc2 (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a q = 1)
    (hpar : (3 ∣ q → a % 3 = 1) ∧ (4 ∣ q → a % 4 = 1))
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓQ : ℓ ∣ Nat.lcm q 4) : ∃ t : Fin 2 → ℤ, Loc q a ℓ t := by
  have hcop := cop_of_gcd q a ha
  have ha2 : 2 ∣ q → a % 2 = 1 := by
    intro h2
    have : ¬ (2 : ℤ) ∣ a := by exact_mod_cast hcop 2 Nat.prime_two h2
    omega
  by_cases h2 : ℓ = 2
  · subst h2
    by_cases h4 : 4 ∣ q
    · have h4a := hpar.2 h4
      refine ⟨![-1, -a], ?_, fun h => absurd rfl h, ?_⟩
      · intro _ i
        fin_cases i <;> simp [Int.ModEq] <;> omega
      · intro j _
        simp [Fin.prod_univ_two, Int.ModEq.refl]
    · refine ⟨![3, 3], ?_, fun h => absurd rfl h, ?_⟩
      · intro _ i; fin_cases i <;> simp [Int.ModEq]
      · intro j hj
        have := two_adic_odd q a ha2 h4 (3 * 3) (by norm_num) j hj
        simpa [Fin.prod_univ_two] using this
  · have hℓq := prime_dvd_q q ℓ hℓ hℓQ h2
    by_cases h3 : ℓ = 3
    · subst h3
      have h3a := hpar.1 hℓq
      refine ⟨![-1, -a], fun h => absurd h (by norm_num), ?_, ?_⟩
      · intro _ i
        fin_cases i <;> simp <;> omega
      · intro j _
        simp [Fin.prod_univ_two, Int.ModEq.refl]
    · have h5 := five_le ℓ hℓ h2 h3
      have he : 1 ≤ q.factorization ℓ := (hℓ.dvd_iff_one_le_factorization hq.ne').1 hℓq
      obtain ⟨x, y, hx1, hx2, hy1, hy2, hxy⟩ :=
        loc5 ℓ hℓ h5 (q.factorization ℓ) he a (hcop ℓ hℓ hℓq)
      refine ⟨![x, y], fun h => absurd h h2, ?_, ?_⟩
      · intro _ i
        fin_cases i
        · exact ⟨hx1, hx2⟩
        · exact ⟨hy1, hy2⟩
      · intro j hj
        have hjle : j ≤ q.factorization ℓ := (hℓ.pow_dvd_iff_le_factorization hq.ne').1 hj
        simpa [Fin.prod_univ_two] using hxy.of_dvd (pow_dvd_pow _ hjle)

private theorem loc3 (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a q = 1)
    (hpar : (3 ∣ q → a % 3 = 2) ∧ (4 ∣ q → a % 4 = 3))
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓQ : ℓ ∣ Nat.lcm q 4) : ∃ t : Fin 3 → ℤ, Loc q a ℓ t := by
  have hcop := cop_of_gcd q a ha
  have ha2 : 2 ∣ q → a % 2 = 1 := by
    intro h2
    have : ¬ (2 : ℤ) ∣ a := by exact_mod_cast hcop 2 Nat.prime_two h2
    omega
  by_cases h2 : ℓ = 2
  · subst h2
    by_cases h4 : 4 ∣ q
    · have h4a := hpar.2 h4
      refine ⟨![-1, -1, a], ?_, fun h => absurd rfl h, ?_⟩
      · intro _ i
        fin_cases i <;> simp [Int.ModEq] <;> omega
      · intro j _
        simp [Fin.prod_univ_three, Int.ModEq.refl]
    · refine ⟨![3, 3, 3], ?_, fun h => absurd rfl h, ?_⟩
      · intro _ i; fin_cases i <;> simp [Int.ModEq]
      · intro j hj
        have := two_adic_odd q a ha2 h4 (3 * 3 * 3) (by norm_num) j hj
        simpa [Fin.prod_univ_three] using this
  · have hℓq := prime_dvd_q q ℓ hℓ hℓQ h2
    by_cases h3 : ℓ = 3
    · subst h3
      have h3a := hpar.1 hℓq
      refine ⟨![-1, -1, a], fun h => absurd h (by norm_num), ?_, ?_⟩
      · intro _ i
        fin_cases i <;> simp <;> omega
      · intro j _
        simp [Fin.prod_univ_three, Int.ModEq.refl]
    · have h5 := five_le ℓ hℓ h2 h3
      have he : 1 ≤ q.factorization ℓ := (hℓ.dvd_iff_one_le_factorization hq.ne').1 hℓq
      set e := q.factorization ℓ with he'
      obtain ⟨w, hw⟩ : Odd (ℓ ^ e) := (hℓ.odd_of_ne_two h2).pow
      have hu : 2 * ((w : ℤ) + 1) = (ℓ : ℤ) ^ e + 1 := by
        have : ((ℓ ^ e : ℕ) : ℤ) = 2 * (w : ℤ) + 1 := by exact_mod_cast hw
        push_cast at this
        linarith
      have hdℓe : (ℓ : ℤ) ∣ (ℓ : ℤ) ^ e := dvd_pow_self _ (by omega)
      have hna : ¬ (ℓ : ℤ) ∣ a * ((w : ℤ) + 1) := by
        intro hd
        apply hcop ℓ hℓ hℓq
        have h1 : (ℓ : ℤ) ∣ 2 * (a * ((w : ℤ) + 1)) := dvd_mul_of_dvd_right hd 2
        have h2' : a = 2 * (a * ((w : ℤ) + 1)) - a * (ℓ : ℤ) ^ e := by
          linear_combination (-a) * hu
        rw [h2']
        exact dvd_sub h1 (dvd_mul_of_dvd_right hdℓe a)
      obtain ⟨x, y, hx1, hx2, hy1, hy2, hxy⟩ := loc5 ℓ hℓ h5 e he _ hna
      have hnd : ∀ m : ℤ, 0 < m → m < ℓ → ¬ (ℓ : ℤ) ∣ m := by
        intro m hm hml hd
        have := Int.le_of_dvd hm hd
        omega
      refine ⟨![2, x, y], fun h => absurd h h2, ?_, ?_⟩
      · intro _ i
        fin_cases i
        · exact ⟨hnd 2 (by norm_num) (by omega), by simpa using hnd 1 (by norm_num) (by omega)⟩
        · exact ⟨hx1, hx2⟩
        · exact ⟨hy1, hy2⟩
      · intro j hj
        have hjle : j ≤ e := (hℓ.pow_dvd_iff_le_factorization hq.ne').1 hj
        have h1 : 2 * (x * y) ≡ 2 * (a * ((w : ℤ) + 1)) [ZMOD (ℓ : ℤ) ^ e] := hxy.mul_left 2
        have h2' : 2 * (a * ((w : ℤ) + 1)) ≡ a [ZMOD (ℓ : ℤ) ^ e] := by
          refine Int.modEq_iff_dvd.2 ⟨-a, ?_⟩
          linear_combination (-a) * hu
        have h3' := (h1.trans h2').of_dvd (pow_dvd_pow (ℓ : ℤ) hjle)
        simpa [Fin.prod_univ_three, mul_assoc] using h3'

end P257E1

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_4_residues (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a q = 1)
    (h12 : ∃ n : ℤ, n ≡ a [ZMOD q] ∧ (n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12])) :
    ∃ k : ℕ, (k = 2 ∨ k = 3) ∧ ∃ as : Fin k → ℤ,
      (∀ i, Int.gcd (as i) (Nat.lcm q 4) = 1 ∧ as i ≡ 3 [ZMOD 4] ∧
        ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as i - 1) ∧
      (∏ i, as i) ≡ a [ZMOD q] := by
  have hcop := P257E1.cop_of_gcd q a ha
  obtain ⟨n, hn, hn12⟩ := h12
  have F2 : 2 ∣ q → a % 2 = 1 := by
    intro h
    have : ¬ (2 : ℤ) ∣ a := by exact_mod_cast hcop 2 Nat.prime_two h
    omega
  have F3 : 3 ∣ q → a % 3 ≠ 0 := by
    intro h
    have : ¬ (3 : ℤ) ∣ a := by exact_mod_cast hcop 3 Nat.prime_three h
    omega
  have F12 : 12 ∣ q → a % 12 = 1 ∨ a % 12 = 11 := by
    intro h
    have h1 : (q : ℤ) ∣ a - n := Int.modEq_iff_dvd.1 hn
    have h2 : (12 : ℤ) ∣ a - n := dvd_trans (by exact_mod_cast h) h1
    unfold Int.ModEq at hn12
    omega
  have hpar : ((3 ∣ q → a % 3 = 1) ∧ (4 ∣ q → a % 4 = 1)) ∨
      ((3 ∣ q → a % 3 = 2) ∧ (4 ∣ q → a % 4 = 3)) := by omega
  rcases hpar with h | h
  · exact ⟨2, Or.inl rfl, P257E1.assemble q hq a 2
      (fun ℓ hℓ hℓQ => P257E1.loc2 q hq a ha h ℓ hℓ hℓQ)⟩
  · exact ⟨3, Or.inr rfl, P257E1.assemble q hq a 3
      (fun ℓ hℓ hℓQ => P257E1.loc3 q hq a ha h ℓ hℓ hℓQ)⟩
