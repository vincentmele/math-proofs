/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `ShuniaWilliams_G2b5_P02_SignClass`, Prove2Me definition 22d7917d-4501-5a6a-94b4-e67f4492f4f2
  https://prove2.me/api/v1/definitions/22d7917d-4501-5a6a-94b4-e67f4492f4f2
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-22 01:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-22 01:21 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaAssemblyIn
import Definitions.Def_ShuniaWilliams_G2b5_P01_FiniteGlue



/-!
# G2b finite glue, part 2: the sign class `g` modulo `L_*` of (6.2) and its
combination with `35 (mod 48)` and `t (mod m)`.

Clean-room: written from J. M. Shunia, *Infinitely many Williams numbers*
(revised 20 December 2026), Sections 6 and 6.7, and the project's
statement files only.
-/

open scoped BigOperators
open Classical

namespace ShuniaWilliams.G2b2.Sign

noncomputable section

/-! ## 1. Finite CRT and prime-power factorization helpers -/

/-- CRT for a finite family of pairwise coprime moduli. -/
lemma exists_crt_finset {ι : Type*} (s : Finset ι) (m : ι → ℕ) (r : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ x : ℕ, ∀ i ∈ s, x % m i = r i % m i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp⟩
  | insert a s ha ih =>
      have hm_a : 0 < m a := hm a (Finset.mem_insert_self a s)
      have hm_s : ∀ i ∈ s, 0 < m i :=
        fun i hi => hm i (Finset.mem_insert_of_mem hi)
      have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j) :=
        fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      obtain ⟨x, hx⟩ := ih hm_s hcop_s
      -- M = product of the remaining moduli is coprime to m a
      let M : ℕ := ∏ i ∈ s, m i
      have hMpos : 0 < M := by
        apply Finset.prod_pos
        intro i hi
        exact hm_s i hi
      have hcop_M_a : Nat.Coprime M (m a) := by
        unfold M
        apply Nat.Coprime.prod_left
        intro i hi
        exact hcop i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s) (by
          intro h; apply ha; rw [← h]; exact hi)
      obtain ⟨y, hy⟩ := Nat.chineseRemainder (n := m a) (m := M) hcop_M_a.symm (r a) x
      refine ⟨y, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hy.1
      · have hMmod : y % M = x % M := hy.2
        have hmi : m i ∣ M := by
          unfold M
          exact Finset.dvd_prod_of_mem (fun j => m j) his
        have hmod : y ≡ x [MOD m i] := by
          have hyM : y ≡ x [MOD M] := by rw [Nat.ModEq]; exact hMmod
          exact Nat.ModEq.of_dvd hmi hyM
        have hyi : y % m i = x % m i := hmod
        rw [hyi]
        exact hx i his

/-- Every positive integer is the product of its prime powers. -/
lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  simpa [Nat.factorization, Finsupp.prod, Finsupp.support] using h

lemma primeFactors_mem_factorization_pos {n p : ℕ} (hp : p.Prime) :
    p ∈ n.primeFactors ↔ 0 < n.factorization p := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [Nat.factorization_zero]
  · rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨_, hdvd, _⟩
      exact (hp.dvd_iff_one_le_factorization hn0).mp hdvd
    · intro hpos
      exact ⟨hp, (hp.dvd_iff_one_le_factorization hn0).mpr hpos, hn0⟩

lemma coprime_prime_pows {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime (p ^ e) (q ^ f) := by
  have hpq : Nat.Coprime p q := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp h
    exact hne heq
  exact hpq.pow e f

/-- If `a ≡ b` modulo every prime power of `L`, then modulo `L`. -/
lemma modEq_of_forall_prime_pow {L a b : ℕ} (hL : L ≠ 0)
    (h : ∀ p : ℕ, p.Prime → a ≡ b [MOD p ^ L.factorization p]) :
    a ≡ b [MOD L] := by
  have hprod := prod_primeFactors_pow_factorization hL
  rw [← hprod]
  have hmain : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
      a ≡ b [MOD ∏ q ∈ s, q ^ L.factorization q] := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.prod_empty, Nat.ModEq, Nat.mod_one, Nat.mod_one]
    | insert p s hp ih =>
        rw [Finset.prod_insert hp]
        have hp_prime : p.Prime := hs p (Finset.mem_insert_self p s)
        have hs' : ∀ q ∈ s, q.Prime :=
          fun q hq => hs q (Finset.mem_insert_of_mem hq)
        have hs_cop : Nat.Coprime (p ^ L.factorization p)
            (∏ q ∈ s, q ^ L.factorization q) := by
          apply Nat.Coprime.prod_right
          intro q hq
          have hq_prime : q.Prime := hs' q hq
          have hpne : p ≠ q := by
            intro hpq
            rw [hpq] at hp
            exact hp hq
          exact coprime_prime_pows hp_prime hq_prime hpne
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hs_cop]
        exact ⟨h p hp_prime, ih hs'⟩
  exact hmain L.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq)

/-- If `a ≡ b` modulo all prime powers of `L`, then modulo any divisor of `L`. -/
lemma modEq_of_dvd_of_forall_prime_pow {d L a b : ℕ} (hd : d ∣ L) (hdne : d ≠ 0) (hL : L ≠ 0)
    (h : ∀ p : ℕ, p.Prime → a ≡ b [MOD p ^ L.factorization p]) :
    a ≡ b [MOD d] := by
  have hprime : ∀ p : ℕ, p.Prime → a ≡ b [MOD p ^ d.factorization p] := by
    intro p hp
    have hdvd : p ^ d.factorization p ∣ p ^ L.factorization p := by
      apply Nat.pow_dvd_pow
      have hle : d.factorization ≤ L.factorization :=
        (Nat.factorization_le_iff_dvd hdne hL).mpr hd
      exact hle p
    exact Nat.ModEq.of_dvd hdvd (h p hp)
  exact modEq_of_forall_prime_pow hdne hprime

/-! ## 2. Elementary arithmetic of primes `u ≡ 11 (mod 24)` -/

lemma mod8_of_mod24_eq11 {u : ℕ} (h : u % 24 = 11) : u % 8 = 3 := by
  have h1 := Nat.mod_mod_of_dvd u (show 8 ∣ 24 by norm_num)
  rw [h] at h1
  norm_num at h1
  exact h1.symm

lemma mod3_of_mod24_eq11 {u : ℕ} (h : u % 24 = 11) : u % 3 = 2 := by
  have h1 := Nat.mod_mod_of_dvd u (show 3 ∣ 24 by norm_num)
  rw [h] at h1
  norm_num at h1
  exact h1.symm

lemma ge_thirteen_of_mod24_eq11 {u : ℕ} (h : u % 24 = 11) : 11 ≤ u := by
  have hdecomp := Nat.div_add_mod u 24
  rw [h] at hdecomp
  omega

lemma sq_sub_one_mod16_of_mod24_eq11 {u : ℕ} (h : u % 24 = 11) :
    (u ^ 2 - 1) % 16 = 8 := by
  have h8 : u % 8 = 3 := mod8_of_mod24_eq11 h
  have hu16 : u % 16 = 3 ∨ u % 16 = 11 := by
    have hlt : u % 16 < 16 := Nat.mod_lt u (by norm_num)
    have hmod8 : (u % 16) % 8 = 3 := by
      have hdm := Nat.mod_mod_of_dvd u (show 8 ∣ 16 by norm_num)
      rw [hdm, h8]
    omega
  have hsq : u ^ 2 % 16 = 9 := by
    rw [Nat.pow_mod]
    rcases hu16 with h16 | h16 <;> rw [h16]
  have hge : 1 ≤ u ^ 2 := by
    have hu := ge_thirteen_of_mod24_eq11 h
    nlinarith
  have hdecomp := Nat.div_add_mod (u ^ 2) 16
  rw [hsq] at hdecomp
  have hsub : u ^ 2 - 1 = 16 * (u ^ 2 / 16) + 8 := by omega
  rw [hsub]
  omega

/-! ## 3. Factorization of a finite `lcm` and consequences -/

lemma factorization_finset_lcm_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h0 : ∀ i ∈ s, f i ≠ 0) (p : ℕ) :
    (s.lcm f).factorization p = s.sup (fun i => (f i).factorization p) := by
  induction s using Finset.induction_on with
  | empty =>
      simp [Finset.lcm_empty]
  | insert a s ha ih =>
      have hfa : f a ≠ 0 := h0 a (Finset.mem_insert_self a s)
      have hs0 : s.lcm f ≠ 0 := by
        by_cases hs : s = ∅
        · subst hs
          simp [Finset.lcm_empty]
        · intro hzero
          obtain ⟨i, hi, hfi⟩ := Finset.lcm_eq_zero_iff.mp hzero
          exact h0 i (Finset.mem_insert_of_mem hi) hfi
      rw [Finset.lcm_insert, Finset.sup_insert]
      have hlcm := Nat.factorization_lcm hfa hs0
      have happly := congrArg (fun g : ℕ →₀ ℕ => g p) hlcm
      rw [Finsupp.sup_apply] at happly
      have hfactor : (lcm (f a) (s.lcm f)).factorization p =
          max ((f a).factorization p) ((s.lcm f).factorization p) := by
        rw [show lcm (f a) (s.lcm f) = (f a).lcm (s.lcm f) from rfl]
        exact happly
      rw [hfactor, ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))]

lemma exists_of_prime_pow_dvd_finset_lcm {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hne : s.Nonempty) (h0 : ∀ i ∈ s, f i ≠ 0) {p k : ℕ} (hp : p.Prime)
    (hdvd : p ^ k ∣ s.lcm f) : ∃ i ∈ s, p ^ k ∣ f i := by
  obtain ⟨i0, hi0⟩ := hne
  have hlcm0 : s.lcm f ≠ 0 := by
    intro hzero
    obtain ⟨j, hj, hfj⟩ := Finset.lcm_eq_zero_iff.mp hzero
    exact h0 j hj hfj
  have hk : k ≤ (s.lcm f).factorization p :=
    (hp.pow_dvd_iff_le_factorization hlcm0).mp hdvd
  rw [factorization_finset_lcm_apply s f h0 p] at hk
  have hex : ∃ i ∈ s, k ≤ (f i).factorization p := by
    by_cases hk0 : k = 0
    · subst k
      exact ⟨i0, hi0, Nat.zero_le _⟩
    · by_contra hcon
      push Not at hcon
      have hsup : s.sup (fun i => (f i).factorization p) ≤ k - 1 := by
        apply Finset.sup_le
        intro i hi
        have hlt := hcon i hi
        omega
      omega
  obtain ⟨i, hi, hki⟩ := hex
  exact ⟨i, hi, (hp.pow_dvd_iff_le_factorization (h0 i hi)).mpr hki⟩

/-! ## 4. Arithmetic of `u² - 1` for `u ≡ 11 (mod 24)` -/

lemma eight_dvd_sq_sub_one {u : ℕ} (h : u % 24 = 11) : 8 ∣ u ^ 2 - 1 := by
  have h16 := sq_sub_one_mod16_of_mod24_eq11 h
  have hmod8 : (u ^ 2 - 1) % 8 = 0 := by
    have hd := Nat.mod_mod_of_dvd (u ^ 2 - 1) (show 8 ∣ 16 by norm_num)
    rw [h16] at hd
    norm_num at hd
    exact hd.symm
  exact Nat.dvd_of_mod_eq_zero hmod8

lemma not_sixteen_dvd_sq_sub_one {u : ℕ} (h : u % 24 = 11) : ¬ 16 ∣ u ^ 2 - 1 := by
  intro hdvd
  have hmod := Nat.mod_eq_zero_of_dvd hdvd
  rw [sq_sub_one_mod16_of_mod24_eq11 h] at hmod
  norm_num at hmod

lemma three_dvd_sq_sub_one {u : ℕ} (h : u % 24 = 11) : 3 ∣ u ^ 2 - 1 := by
  have h3 := mod3_of_mod24_eq11 h
  have hsq : u ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, h3]
  have hu := ge_thirteen_of_mod24_eq11 h
  have hdecomp := Nat.div_add_mod (u ^ 2) 3
  rw [hsq] at hdecomp
  have hsub : u ^ 2 - 1 = (u ^ 2 / 3) * 3 := by omega
  rw [hsub]
  exact dvd_mul_left 3 (u ^ 2 / 3)

lemma sq_sub_one_pos_of_mod24_eq11 {u : ℕ} (h : u % 24 = 11) : 0 < u ^ 2 - 1 := by
  have hu := ge_thirteen_of_mod24_eq11 h
  have hpos : 1 < u ^ 2 := by
    calc (1 : ℕ) < 11 ^ 2 := by norm_num
      _ ≤ u ^ 2 := by gcongr
  omega

lemma factorization_two_eq_three_of_mod24_eq11 {u : ℕ} (h : u % 24 = 11) :
    (u ^ 2 - 1).factorization 2 = 3 := by
  have hn : u ^ 2 - 1 ≠ 0 := (sq_sub_one_pos_of_mod24_eq11 h).ne'
  have h8 : 2 ^ 3 ∣ u ^ 2 - 1 := by simpa using eight_dvd_sq_sub_one h
  have h16 : ¬ 2 ^ 4 ∣ u ^ 2 - 1 := by
    simpa using not_sixteen_dvd_sq_sub_one h
  have hle : 3 ≤ (u ^ 2 - 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp h8
  have hlt : (u ^ 2 - 1).factorization 2 < 4 := by
    by_contra hge
    push Not at hge
    exact h16 ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr hge)
  omega

lemma mul_succ_pred_eq_sq_sub_one {u : ℕ} (hu : 1 ≤ u) :
    (u + 1) * (u - 1) = u ^ 2 - 1 := by
  obtain ⟨v, rfl⟩ : ∃ v : ℕ, u = v + 1 := ⟨u - 1, by omega⟩
  have h1 : (v + 1 + 1) * (v + 1 - 1) = (v + 2) * v := by
    rw [show v + 1 - 1 = v by omega]
  rw [h1]
  have h2 : (v + 1) ^ 2 = v ^ 2 + 2 * v + 1 := by ring
  rw [h2]
  have h4 : v ^ 2 + 2 * v + 1 - 1 = v ^ 2 + 2 * v := by omega
  rw [h4]
  ring

/-! ## 5. Properties of `d u = (u² - 1) / q u` -/

lemma q_pos_of_spec {u q : ℕ}
    (hq : q = 1 ∨ (q.Prime ∧ 3 < q ∧ q ∣ u + 1 ∧ ¬ q ^ 2 ∣ u + 1)) : 0 < q := by
  rcases hq with rfl | h
  · norm_num
  · exact h.1.pos

lemma q_dvd_sq_sub_one_of_spec {u q : ℕ} (hmod : u % 24 = 11)
    (hq : q = 1 ∨ (q.Prime ∧ 3 < q ∧ q ∣ u + 1 ∧ ¬ q ^ 2 ∣ u + 1)) :
    q ∣ u ^ 2 - 1 := by
  rcases hq with rfl | h
  · exact one_dvd _
  · have hu1 : 1 ≤ u := by have := ge_thirteen_of_mod24_eq11 hmod; omega
    have hfac : (u + 1) * (u - 1) = u ^ 2 - 1 := mul_succ_pred_eq_sq_sub_one hu1
    rw [← hfac]
    exact dvd_mul_of_dvd_left h.2.2.1 (u - 1)

lemma q_coprime_24_of_spec {u q : ℕ}
    (hq : q = 1 ∨ (q.Prime ∧ 3 < q ∧ q ∣ u + 1 ∧ ¬ q ^ 2 ∣ u + 1)) :
    Nat.Coprime q 24 := by
  rcases hq with rfl | h
  · norm_num
  · rcases h with ⟨hp, hgt, _⟩
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h24
    have hfac : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
    rw [hfac] at h24
    rcases hp.dvd_mul.mp h24 with h2 | h3
    · have h2dvd : q ∣ 2 := hp.dvd_of_dvd_pow h2
      have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) h2dvd
      omega
    · have hle : q ≤ 3 := Nat.le_of_dvd (by norm_num) h3
      omega

lemma q_not_two_dvd_of_spec {u q : ℕ}
    (hq : q = 1 ∨ (q.Prime ∧ 3 < q ∧ q ∣ u + 1 ∧ ¬ q ^ 2 ∣ u + 1)) :
    ¬ 2 ∣ q := by
  rcases hq with rfl | h
  · simp
  · intro h2
    have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two h.1).mp h2).symm
    have := h.2.1
    omega

lemma d_pos_of_spec {u q : ℕ} (hmod : u % 24 = 11)
    (hq : q = 1 ∨ (q.Prime ∧ 3 < q ∧ q ∣ u + 1 ∧ ¬ q ^ 2 ∣ u + 1)) :
    0 < (u ^ 2 - 1) / q := by
  have hN : 0 < u ^ 2 - 1 := sq_sub_one_pos_of_mod24_eq11 hmod
  have hdvd : q ∣ u ^ 2 - 1 := q_dvd_sq_sub_one_of_spec hmod hq
  have hle : q ≤ u ^ 2 - 1 := Nat.le_of_dvd hN hdvd
  exact Nat.div_pos hle (q_pos_of_spec hq)

lemma d_dvd_sq_sub_one_of_spec {u q : ℕ} (hmod : u % 24 = 11)
    (hq : q = 1 ∨ (q.Prime ∧ 3 < q ∧ q ∣ u + 1 ∧ ¬ q ^ 2 ∣ u + 1)) :
    (u ^ 2 - 1) / q ∣ u ^ 2 - 1 :=
  Nat.div_dvd_of_dvd (q_dvd_sq_sub_one_of_spec hmod hq)

lemma twentyfour_dvd_sq_sub_one {u : ℕ} (hmod : u % 24 = 11) : 24 ∣ u ^ 2 - 1 := by
  have h8 := eight_dvd_sq_sub_one hmod
  have h3 := three_dvd_sq_sub_one hmod
  obtain ⟨k, hk⟩ := h8
  have h3k : 3 ∣ k := by
    have hcop : Nat.Coprime 3 8 := by norm_num
    have h3N : 3 ∣ 8 * k := by rw [← hk]; exact h3
    exact hcop.dvd_of_dvd_mul_left h3N
  obtain ⟨j, hj⟩ := h3k
  exact ⟨j, by rw [hk, hj]; ring⟩

lemma d_24_dvd_of_spec {u q : ℕ} (hmod : u % 24 = 11)
    (hq : q = 1 ∨ (q.Prime ∧ 3 < q ∧ q ∣ u + 1 ∧ ¬ q ^ 2 ∣ u + 1)) :
    24 ∣ (u ^ 2 - 1) / q := by
  have hdvd : q ∣ u ^ 2 - 1 := q_dvd_sq_sub_one_of_spec hmod hq
  have h24N : (24 : ℕ) ∣ u ^ 2 - 1 := twentyfour_dvd_sq_sub_one hmod
  have hqcop24 : Nat.Coprime q 24 := q_coprime_24_of_spec hq
  have hNd : q * ((u ^ 2 - 1) / q) = u ^ 2 - 1 := Nat.mul_div_cancel' hdvd
  have h24qd : 24 ∣ q * ((u ^ 2 - 1) / q) := by rw [hNd]; exact h24N
  exact (hqcop24.symm).dvd_of_dvd_mul_left h24qd

lemma d_not_16_dvd_of_spec {u q : ℕ} (hmod : u % 24 = 11)
    (hq : q = 1 ∨ (q.Prime ∧ 3 < q ∧ q ∣ u + 1 ∧ ¬ q ^ 2 ∣ u + 1)) :
    ¬ 16 ∣ (u ^ 2 - 1) / q := by
  intro h16d
  have hdvd : (u ^ 2 - 1) / q ∣ u ^ 2 - 1 := d_dvd_sq_sub_one_of_spec hmod hq
  exact not_sixteen_dvd_sq_sub_one hmod (dvd_trans h16d hdvd)

lemma d_factorization_two_of_spec {u q : ℕ} (hmod : u % 24 = 11)
    (hq : q = 1 ∨ (q.Prime ∧ 3 < q ∧ q ∣ u + 1 ∧ ¬ q ^ 2 ∣ u + 1)) :
    ((u ^ 2 - 1) / q).factorization 2 = 3 := by
  have hdvd : q ∣ u ^ 2 - 1 := q_dvd_sq_sub_one_of_spec hmod hq
  have hq0 : q ≠ 0 := (q_pos_of_spec hq).ne'
  have hd0 : (u ^ 2 - 1) / q ≠ 0 := (d_pos_of_spec hmod hq).ne'
  have hNmul : q * ((u ^ 2 - 1) / q) = u ^ 2 - 1 := Nat.mul_div_cancel' hdvd
  have hfac := Nat.factorization_mul hq0 hd0
  have hqnot : ¬ 2 ∣ q := q_not_two_dvd_of_spec hq
  have hqf : q.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hqnot
  have h2N : (u ^ 2 - 1).factorization 2 = 3 := factorization_two_eq_three_of_mod24_eq11 hmod
  have happly := congrArg (fun g : ℕ →₀ ℕ => g 2) hfac
  rw [hNmul, h2N] at happly
  rw [Finsupp.add_apply, hqf] at happly
  omega

/-! ## 6. Modular congruences from divisibility -/

lemma gcd_eq_24_of_24_dvd_of_not16 {L : ℕ} (h24 : 24 ∣ L) (h16 : ¬ 16 ∣ L) :
    Nat.gcd L 48 = 24 := by
  let g := Nat.gcd L 48
  have hgL : g ∣ L := Nat.gcd_dvd_left L 48
  have hg48 : g ∣ 48 := Nat.gcd_dvd_right L 48
  have h24g : 24 ∣ g := Nat.dvd_gcd h24 (by norm_num)
  have hg24 : g ∣ 24 := by
    obtain ⟨k, hk⟩ := hg48
    rcases Nat.even_or_odd k with he | ho
    · have h2k : 2 ∣ k := even_iff_two_dvd.mp he
      obtain ⟨j, hj⟩ := h2k
      have hk2 : 48 = 2 * (g * j) := by
        rw [hk, hj]
        ring
      have hgj : g * j = 24 := by omega
      exact ⟨j, by omega⟩
    · have hk2 : Nat.Coprime 2 k := Nat.coprime_two_left.mpr ho
      have hcop16 : Nat.Coprime 16 k := hk2.pow_left 4
      have h16g : 16 ∣ g := by
        have hdiv : 16 ∣ g * k := by rw [← hk]; norm_num
        have hcomm : 16 ∣ k * g := by simpa [mul_comm] using hdiv
        exact hcop16.dvd_of_dvd_mul_left hcomm
      exact absurd (dvd_trans h16g hgL) h16
  exact Nat.dvd_antisymm hg24 h24g

lemma mul_sub_one_mod {q m : ℕ} (hm : 0 < m) (hq : 0 < q) :
    (q * m - 1) % m = m - 1 := by
  have hq1 : q = (q - 1) + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hdecomp : q * m - 1 = (m - 1) + (q - 1) * m := by
    calc
      q * m - 1 = ((q - 1) + 1) * m - 1 := congrArg (fun z => z * m - 1) hq1
      _ = ((q - 1) * m + m) - 1 := by rw [add_mul, one_mul]
      _ = (q - 1) * m + (m - 1) := by rw [Nat.add_sub_assoc hm1]
      _ = (m - 1) + (q - 1) * m := by ring
  rw [hdecomp, mul_comm (q - 1) m, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

lemma sub_one_mod_of_dvd {m n : ℕ} (hm : 0 < m) (hdvd : m ∣ n) (hn : 0 < n) :
    (n - 1) % m = m - 1 := by
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    rw [mul_zero] at hq
    omega
  rw [hq, mul_comm m q]
  exact mul_sub_one_mod hm hqpos

lemma pow_sub_one_mod_sub_one {p E e : ℕ} (hp : 0 < p) (hEp : e ≤ E) :
    (p ^ E - 1) % p ^ e = p ^ e - 1 := by
  have hpe : 0 < p ^ e := pow_pos hp e
  obtain ⟨k, hk⟩ : ∃ k, E = e + k := Nat.exists_eq_add_of_le hEp
  rw [hk, pow_add]
  have hq : 0 < p ^ k := pow_pos hp k
  have hmul : p ^ e * p ^ k = p ^ k * p ^ e := by ring
  rw [hmul]
  exact mul_sub_one_mod hpe hq

lemma modEq_one_of_dvd_pred {m u : ℕ} (hu : 1 ≤ u) (h : m ∣ u - 1) :
    u ≡ 1 [MOD m] := by
  have hd : (u - 1) ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr h
  have hu_eq : u = 1 + (u - 1) := by omega
  rw [hu_eq]
  simpa using Nat.ModEq.add_left 1 hd

lemma modEq_pred_of_dvd_succ {m u : ℕ} (hm : 0 < m) (h : m ∣ u + 1) :
    u ≡ m - 1 [MOD m] := by
  have hmod : (u + 1 - 1) % m = m - 1 :=
    sub_one_mod_of_dvd hm h (by omega)
  have hu : u + 1 - 1 = u := Nat.add_sub_cancel u 1
  rw [hu] at hmod
  rw [Nat.ModEq, hmod]
  exact (Nat.mod_eq_of_lt (by omega)).symm

lemma pow_sub_one_sq_modEq_one {m : ℕ} (hm : 1 < m) :
    (m - 1) ^ 2 ≡ 1 [MOD m] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hdecomp : (k + 2 - 1) ^ 2 = (k + 2) * k + 1 := by
    rw [show k + 2 - 1 = k + 1 by omega]
    ring
  rw [Nat.ModEq, hdecomp]
  have hmod : ((k + 2) * k + 1) % (k + 2) = 1 % (k + 2) := by
    rw [show (k + 2) * k + 1 = 1 + k * (k + 2) by ring]
    rw [mul_comm k (k + 2), Nat.add_mul_mod_self_left]
  exact hmod

lemma not_dvd_pow_sub_one {p E : ℕ} (hp : p.Prime) (hE : 1 ≤ E) :
    ¬ p ∣ p ^ E - 1 := by
  intro hpred
  have hpE : p ∣ p ^ E := by
    obtain ⟨k, hk⟩ : ∃ k, E = k + 1 := ⟨E - 1, by omega⟩
    rw [hk, pow_succ]
    exact dvd_mul_left p (p ^ k)
  have h1 : p ∣ p ^ E - (p ^ E - 1) := Nat.dvd_sub hpE hpred
  have hsub : p ^ E - (p ^ E - 1) = 1 := by
    have hpos : 0 < p ^ E := pow_pos hp.pos E
    omega
  rw [hsub] at h1
  exact hp.not_dvd_one h1

/-! ## 7. The sign class `g` of (6.2) -/

lemma three_not_dvd_pred_of_mod24_eq11 {u : ℕ} (h : u % 24 = 11) : ¬ 3 ∣ u - 1 := by
  intro h3
  have hmod := mod3_of_mod24_eq11 h
  have hu := ge_thirteen_of_mod24_eq11 h
  have hu_eq : u = (u - 1) + 1 := by omega
  have hmod1 : ((u - 1) + 1) % 3 = 1 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h3]
  rw [← hu_eq] at hmod1
  omega

theorem exists_sign_class
    (U : Finset ℕ) (q : ℕ → ℕ)
    (hne : U.Nonempty)
    (hmod : ∀ u ∈ U, u % 24 = 11)
    (hq : ∀ u ∈ U, q u = 1 ∨ ((q u).Prime ∧ 3 < q u ∧ q u ∣ u + 1 ∧ ¬ (q u) ^ 2 ∣ u + 1))
    (hsign : ∀ u ∈ U, ∀ v ∈ U, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      ¬ (ℓ ∣ u - 1 ∧ ℓ ∣ v + 1)) :
    let d : ℕ → ℕ := fun u => (u ^ 2 - 1) / q u
    let L : ℕ := U.lcm d
    ∃ g : ℕ,
      g % 24 = 11 ∧
      (∀ u ∈ U, g ≡ u [MOD d u]) ∧
      g ^ 2 ≡ 1 [MOD L] ∧
      Nat.Coprime g L ∧
      24 ∣ L ∧ ¬ 16 ∣ L ∧ Nat.gcd L 48 = 24 := by
  classical
  dsimp only
  let d : ℕ → ℕ := fun u => (u ^ 2 - 1) / q u
  let L : ℕ := U.lcm d
  let I : Finset ℕ := L.primeFactors
  let f : ℕ → ℕ := fun p => p ^ L.factorization p
  let pos : ℕ → Prop := fun p => ∃ u ∈ U, p ∣ u - 1
  let res : ℕ → ℕ := fun p => if p = 2 then 3 else if pos p then 1 else f p - 1
  have hdu_pos : ∀ u ∈ U, 0 < d u := fun u hu =>
    d_pos_of_spec (hmod u hu) (hq u hu)
  have hdu_ne : ∀ u ∈ U, d u ≠ 0 := fun u hu => (hdu_pos u hu).ne'
  have hdu24 : ∀ u ∈ U, 24 ∣ d u := fun u hu =>
    d_24_dvd_of_spec (hmod u hu) (hq u hu)
  have hdu_not16 : ∀ u ∈ U, ¬ 16 ∣ d u := fun u hu =>
    d_not_16_dvd_of_spec (hmod u hu) (hq u hu)
  have hdu_fac2 : ∀ u ∈ U, (d u).factorization 2 = 3 := fun u hu =>
    d_factorization_two_of_spec (hmod u hu) (hq u hu)
  have hL0 : L ≠ 0 := by
    intro hLzero
    obtain ⟨u, hu, hdu0⟩ := Finset.lcm_eq_zero_iff.mp hLzero
    exact hdu_ne u hu hdu0
  have hL24 : 24 ∣ L := by
    obtain ⟨u0, hu0⟩ := hne
    exact dvd_trans (hdu24 u0 hu0) (Finset.dvd_lcm hu0)
  have hLnot16 : ¬ 16 ∣ L := by
    intro h16
    have h16' : 2 ^ 4 ∣ L := by simpa using h16
    obtain ⟨u, hu, hdu16⟩ :=
      exists_of_prime_pow_dvd_finset_lcm U d hne hdu_ne Nat.prime_two h16'
    exact hdu_not16 u hu (by simpa using hdu16)
  have hgcd24 : Nat.gcd L 48 = 24 := gcd_eq_24_of_24_dvd_of_not16 hL24 hLnot16
  have hE2 : L.factorization 2 = 3 := by
    have h8L : 2 ^ 3 ∣ L := by
      have : (8 : ℕ) ∣ L := dvd_trans (by norm_num : (8 : ℕ) ∣ 24) hL24
      simpa using this
    have h16L : ¬ 2 ^ 4 ∣ L := by simpa using hLnot16
    have hle : 3 ≤ L.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hL0).mp h8L
    have hlt : L.factorization 2 < 4 := by
      by_contra hge
      push Not at hge
      exact h16L ((Nat.prime_two.pow_dvd_iff_le_factorization hL0).mpr hge)
    omega
  have hIprime : ∀ p ∈ I, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hIdvd : ∀ p ∈ I, p ∣ L := fun p hp => Nat.dvd_of_mem_primeFactors hp
  have hIEpos : ∀ p ∈ I, 1 ≤ L.factorization p := fun p hp =>
    (hIprime p hp).dvd_iff_one_le_factorization hL0 |>.mp (hIdvd p hp)
  have hIpospow : ∀ p ∈ I, 0 < f p := fun p hp =>
    pow_pos (hIprime p hp).pos _
  have hIcopf : ∀ p ∈ I, ∀ p' ∈ I, p ≠ p' → Nat.Coprime (f p) (f p') := by
    intro p hp p' hp' hne'
    exact coprime_prime_pows (hIprime p hp) (hIprime p' hp') hne'
  obtain ⟨g, hgmod⟩ := exists_crt_finset I f res hIpospow hIcopf
  have hgModEq : ∀ p ∈ I, g ≡ res p [MOD f p] := by
    intro p hp
    rw [Nat.ModEq]
    exact hgmod p hp
  -- Key congruence of `res p` with `u` modulo `p ^ (d u).factorization p`
  have key_res : ∀ u ∈ U, ∀ p : ℕ, p.Prime → p ∣ d u →
      res p ≡ u [MOD p ^ (d u).factorization p] := by
    intro u hu p hp hpdu
    have hpI : p ∈ I := by
      rw [Nat.mem_primeFactors]
      exact ⟨hp, dvd_trans hpdu (Finset.dvd_lcm hu), hL0⟩
    have hdu_dvd_N : d u ∣ u ^ 2 - 1 := d_dvd_sq_sub_one_of_spec (hmod u hu) (hq u hu)
    have hpN : p ∣ u ^ 2 - 1 := dvd_trans hpdu hdu_dvd_N
    have hu1 : 1 ≤ u := by
      have := ge_thirteen_of_mod24_eq11 (hmod u hu); omega
    have hfacN : u ^ 2 - 1 = (u - 1) * (u + 1) := by
      have h := mul_succ_pred_eq_sq_sub_one hu1
      rw [mul_comm] at h
      exact h.symm
    have hNne : u ^ 2 - 1 ≠ 0 := (sq_sub_one_pos_of_mod24_eq11 (hmod u hu)).ne'
    have hum1ne : u - 1 ≠ 0 := by
      have hu2 : 1 < u := by
        have := ge_thirteen_of_mod24_eq11 (hmod u hu); omega
      exact (Nat.sub_pos_of_lt hu2).ne'
    have hup1ne : u + 1 ≠ 0 := Nat.succ_ne_zero u
    have hE := hIEpos p hpI
    have hfac_le_fun : (d u).factorization ≤ L.factorization :=
      (Nat.factorization_le_iff_dvd (hdu_ne u hu) hL0).mpr (Finset.dvd_lcm hu)
    have hfac_le : (d u).factorization p ≤ L.factorization p := hfac_le_fun p
    by_cases hp2 : p = 2
    · subst p
      have he : (d u).factorization 2 = 3 := hdu_fac2 u hu
      have hu8 : u % 8 = 3 := mod8_of_mod24_eq11 (hmod u hu)
      have hres2 : res 2 = 3 := by simp [res]
      rw [Nat.ModEq, hres2, he]
      have h23 : (2 : ℕ) ^ 3 = 8 := by norm_num
      rw [h23]
      norm_num
      exact hu8.symm
    · have hres_odd : res p = if pos p then 1 else f p - 1 := by
        simp [res, hp2]
      have hp_not_div_succ : ¬ p ∣ u + 1 ∨ True := Or.inr trivial
      by_cases hpos : pos p
      · -- positive sign: p divides u - 1, g-res = 1
        have hres1 : res p = 1 := by
          rw [hres_odd]; simp [hpos]
        have hp_not_u1 : ¬ p ∣ u + 1 := by
          rintro hp_u1
          obtain ⟨v, hv, hvp⟩ := hpos
          exact hsign v hv u hu p hp hp2 ⟨hvp, hp_u1⟩
        have hp_u1 : ¬ p ∣ u + 1 := hp_not_u1
        have hsplit : p ∣ u - 1 ∨ p ∣ u + 1 := by
          rw [hfacN] at hpN
          exact hp.dvd_mul.mp hpN
        have hp_um1 : p ∣ u - 1 := hsplit.resolve_right hp_u1
        have hNfac : (u ^ 2 - 1).factorization p =
            (u - 1).factorization p + (u + 1).factorization p := by
          rw [hfacN]
          have hfacmul := Nat.factorization_mul hum1ne hup1ne
          have happly := congrArg (fun z : ℕ →₀ ℕ => z p) hfacmul
          simpa [Finsupp.add_apply] using happly
        have hfacle_fun : (d u).factorization ≤ (u ^ 2 - 1).factorization :=
          (Nat.factorization_le_iff_dvd (hdu_ne u hu) hNne).mpr hdu_dvd_N
        have hfacle : (d u).factorization p ≤ (u ^ 2 - 1).factorization p := hfacle_fun p
        have hfac_u1_zero : (u + 1).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hp_not_u1
        have hfac_um1 : (d u).factorization p ≤ (u - 1).factorization p := by
          rw [hNfac, hfac_u1_zero] at hfacle
          simpa using hfacle
        have hdiv : p ^ (d u).factorization p ∣ u - 1 :=
          (hp.pow_dvd_iff_le_factorization hum1ne).mpr hfac_um1
        have hmod : u ≡ 1 [MOD p ^ (d u).factorization p] :=
          modEq_one_of_dvd_pred hu1 hdiv
        rw [hres1]
        exact hmod.symm
      · -- negative sign: p divides u + 1, g-res = p^{v_p(L)} - 1
        have hres_neg : res p = f p - 1 := by
          rw [hres_odd]; simp [hpos]
        have hp_not_um1 : ¬ p ∣ u - 1 := by
          intro hdiv
          exact hpos ⟨u, hu, hdiv⟩
        have hp_u1 : p ∣ u + 1 := by
          have hsplit : p ∣ u - 1 ∨ p ∣ u + 1 := by
            rw [hfacN] at hpN
            exact hp.dvd_mul.mp hpN
          exact hsplit.resolve_left hp_not_um1
        have hNfac : (u ^ 2 - 1).factorization p =
            (u - 1).factorization p + (u + 1).factorization p := by
          rw [hfacN]
          have hfacmul := Nat.factorization_mul hum1ne hup1ne
          have happly := congrArg (fun z : ℕ →₀ ℕ => z p) hfacmul
          simpa [Finsupp.add_apply] using happly
        have hfacle_fun : (d u).factorization ≤ (u ^ 2 - 1).factorization :=
          (Nat.factorization_le_iff_dvd (hdu_ne u hu) hNne).mpr hdu_dvd_N
        have hfacle : (d u).factorization p ≤ (u ^ 2 - 1).factorization p := hfacle_fun p
        have hfac_um1_zero : (u - 1).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hp_not_um1
        have hfac_up1 : (d u).factorization p ≤ (u + 1).factorization p := by
          rw [hNfac, hfac_um1_zero] at hfacle
          simpa using hfacle
        have hdiv : p ^ (d u).factorization p ∣ u + 1 :=
          (hp.pow_dvd_iff_le_factorization hup1ne).mpr hfac_up1
        have hp_pos : 0 < p := hp.pos
        have hmod_u : u ≡ p ^ (d u).factorization p - 1 [MOD p ^ (d u).factorization p] :=
          modEq_pred_of_dvd_succ (pow_pos hp_pos _) hdiv
        have hres_mod : res p ≡ p ^ (d u).factorization p - 1
            [MOD p ^ (d u).factorization p] := by
          rw [hres_neg]
          rw [Nat.ModEq]
          have hpowmod := pow_sub_one_mod_sub_one (p := p) hp_pos hfac_le
          rw [hpowmod]
          have hlt : p ^ (d u).factorization p - 1 < p ^ (d u).factorization p := by
            have := pow_pos hp_pos ((d u).factorization p)
            omega
          exact (Nat.mod_eq_of_lt hlt).symm
        exact hres_mod.trans hmod_u.symm
  -- g ≡ u mod d u
  have hg_du : ∀ u ∈ U, g ≡ u [MOD d u] := by
    intro u hu
    apply modEq_of_forall_prime_pow (hdu_ne u hu)
    intro p hp
    by_cases hpdu : p ∣ d u
    · have hpI : p ∈ I := by
        rw [Nat.mem_primeFactors]
        exact ⟨hp, dvd_trans hpdu (Finset.dvd_lcm hu), hL0⟩
      have hfac_le_fun : (d u).factorization ≤ L.factorization :=
        (Nat.factorization_le_iff_dvd (hdu_ne u hu) hL0).mpr (Finset.dvd_lcm hu)
      have hfac_le : (d u).factorization p ≤ L.factorization p := hfac_le_fun p
      have hg_p : g ≡ res p [MOD p ^ L.factorization p] := by
        simpa [f] using hgModEq p hpI
      have hg_e : g ≡ res p [MOD p ^ (d u).factorization p] :=
        Nat.ModEq.of_dvd (Nat.pow_dvd_pow p hfac_le) hg_p
      exact hg_e.trans (key_res u hu p hp hpdu)
    · have hfac0 : (d u).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hpdu
      rw [hfac0, pow_zero, Nat.ModEq, Nat.mod_one, Nat.mod_one]
  -- g² ≡ 1 mod L
  have hg_sq_L : g ^ 2 ≡ 1 [MOD L] := by
    apply modEq_of_forall_prime_pow hL0
    intro p hp
    by_cases hpI : p ∈ L.primeFactors
    · have hgm := hgModEq p hpI
      have hres_sq : res p ^ 2 ≡ 1 [MOD f p] := by
        by_cases hp2 : p = 2
        · subst p
          have hf2 : f 2 = 8 := by
            simp [f, hE2]
          have hres2 : res 2 = 3 := by simp [res]
          rw [hf2, hres2]
          norm_num
        · by_cases hpos : pos p
          · have hres1 : res p = 1 := by
              simp [res, hp2, hpos]
            rw [hres1]
            simp [Nat.ModEq]
          · have hres_neg : res p = f p - 1 := by
              simp [res, hp2, hpos]
            rw [hres_neg]
            have hE := hIEpos p hpI |> fun h => h
            have hpgt : 1 < p ^ L.factorization p := by
              have hp1 : 1 < p := hp.one_lt
              calc 1 < p := hp1
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ L.factorization p := by
                  exact Nat.pow_le_pow_right hp.pos hE
            simpa [f] using pow_sub_one_sq_modEq_one hpgt
      have hg2 : g ^ 2 ≡ res p ^ 2 [MOD f p] := Nat.ModEq.pow 2 hgm
      simpa [f] using hg2.trans hres_sq
    · have hfac0 : L.factorization p = 0 := by
        by_contra hne0
        exact hpI (Nat.mem_primeFactors.mpr
          ⟨hp, (hp.dvd_iff_one_le_factorization hL0).mpr (by omega), hL0⟩)
      rw [hfac0, pow_zero, Nat.ModEq, Nat.mod_one, Nat.mod_one]
  -- g is coprime to L
  have hg_coprime : Nat.Coprime g L := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hgcdne
    have hgne1 : Nat.gcd g L ≠ 1 := hgcdne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hgne1
    have hpg_g : p ∣ g := dvd_trans hpg (Nat.gcd_dvd_left g L)
    have hpg_L : p ∣ L := dvd_trans hpg (Nat.gcd_dvd_right g L)
    have hpI : p ∈ L.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hp, hpg_L, hL0⟩
    have hE := hIEpos p hpI
    have hp_f : p ∣ f p := by
      have hpow : p ^ 1 ∣ p ^ L.factorization p := Nat.pow_dvd_pow p hE
      simpa [f] using hpow
    have hmodp : g ≡ res p [MOD p] := by
      have h := hgModEq p hpI
      simpa [f] using Nat.ModEq.of_dvd hp_f h
    have hgmod0 : g % p = 0 := Nat.mod_eq_zero_of_dvd hpg_g
    have hresmod0 : res p % p = 0 := by
      have := hmodp
      rw [Nat.ModEq] at this
      rw [← this, hgmod0]
    have hp_not_res : ¬ p ∣ res p := by
      intro hdiv
      have hres0 := Nat.mod_eq_zero_of_dvd hdiv
      have hpos := hp.pos
      by_cases hp2 : p = 2
      · subst p
        simp [res] at hresmod0
      · by_cases hpos' : pos p
        · have hres1 : res p = 1 := by simp [res, hp2, hpos']
          rw [hres1] at hres0
          exact hp.not_dvd_one (Nat.dvd_of_mod_eq_zero hres0)
        · have hresneg : res p = f p - 1 := by simp [res, hp2, hpos']
          rw [hresneg] at hresmod0
          have hf : p ^ L.factorization p = f p := rfl
          rw [← hf] at hresmod0
          exact not_dvd_pow_sub_one hp hE (Nat.dvd_of_mod_eq_zero hresmod0)
    exact hp_not_res (Nat.dvd_of_mod_eq_zero hresmod0)
  -- g ≡ 11 mod 24
  have hg24 : g % 24 = 11 := by
    have h2I : 2 ∈ I := by
      rw [Nat.mem_primeFactors]
      exact ⟨Nat.prime_two, dvd_trans (by norm_num : (2 : ℕ) ∣ 24) hL24, hL0⟩
    have h3I : 3 ∈ I := by
      rw [Nat.mem_primeFactors]
      exact ⟨Nat.prime_three, dvd_trans (by norm_num : (3 : ℕ) ∣ 24) hL24, hL0⟩
    have hg8 : g % 8 = 3 := by
      have h := hgmod 2 h2I
      have hf2 : f 2 = 8 := by
        simp [f, hE2]
      have hres2 : res 2 = 3 := by simp [res]
      rw [hf2, hres2] at h
      norm_num at h
      exact h
    have hpos3_false : ¬ pos 3 := by
      rintro ⟨u, hu, hdiv⟩
      exact three_not_dvd_pred_of_mod24_eq11 (hmod u hu) hdiv
    have hres3 : res 3 = f 3 - 1 := by
      simp [res, hpos3_false]
    have hE3 : 1 ≤ L.factorization 3 := hIEpos 3 h3I
    have hf3_dvd : 3 ∣ f 3 := by
      have hpow : 3 ^ 1 ∣ 3 ^ L.factorization 3 := Nat.pow_dvd_pow 3 hE3
      simpa [f] using hpow
    have hg3mod : g % 3 = res 3 % 3 := by
      have h := Nat.ModEq.of_dvd hf3_dvd (hgModEq 3 h3I)
      rw [Nat.ModEq] at h
      simpa [f] using h
    have hres3mod : res 3 % 3 = 2 := by
      rw [hres3]
      have hpow := pow_sub_one_mod_sub_one (p := 3) (by norm_num) (E := L.factorization 3) (e := 1) hE3
      simpa using hpow
    have hg3 : g % 3 = 2 := by rw [hg3mod, hres3mod]
    have hg8' : g ≡ 11 [MOD 8] := by
      rw [Nat.ModEq]
      rw [hg8]
    have hg3' : g ≡ 11 [MOD 3] := by
      rw [Nat.ModEq]
      rw [hg3]
    have hcomb := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 8 3)).mp ⟨hg8', hg3'⟩
    rw [Nat.ModEq] at hcomb
    norm_num at hcomb
    exact hcomb
  exact ⟨g, hg24, hg_du, hg_sq_L, hg_coprime, hL24, hLnot16, hgcd24⟩

/-! ## 8. Coprimality helpers and combining `g` with `35 mod 48`, `t mod m` -/

lemma prime_dvd_finset_lcm_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h0 : ∀ i ∈ s, f i ≠ 0) {p : ℕ} (hp : p.Prime) :
    p ∣ s.lcm f ↔ ∃ i ∈ s, p ∣ f i := by
  have hlcm0 : s.lcm f ≠ 0 := by
    intro hzero
    obtain ⟨j, hj, hfj⟩ := Finset.lcm_eq_zero_iff.mp hzero
    exact h0 j hj hfj
  rw [hp.dvd_iff_one_le_factorization hlcm0]
  rw [factorization_finset_lcm_apply s f h0 p]
  constructor
  · intro hle
    by_contra hcon
    push Not at hcon
    have hsup : s.sup (fun i => (f i).factorization p) ≤ 0 := by
      apply Finset.sup_le
      intro i hi
      have hnot : ¬ p ∣ f i := hcon i hi
      have hzero : (f i).factorization p = 0 := by
        by_contra hne0
        have hpos : 1 ≤ (f i).factorization p := by omega
        exact hnot ((hp.dvd_iff_one_le_factorization (h0 i hi)).mpr hpos)
      omega
    omega
  · rintro ⟨i, hi, hdiv⟩
    have h1 : 1 ≤ (f i).factorization p :=
      (hp.dvd_iff_one_le_factorization (h0 i hi)).mp hdiv
    exact le_trans h1 (Finset.le_sup (f := fun i => (f i).factorization p) hi)

lemma coprime_of_modEq' {a b n : ℕ} (h : a ≡ b [MOD n]) (hb : Nat.Coprime b n) :
    Nat.Coprime a n := by
  have hmod : a % n = b % n := h
  rw [Nat.coprime_iff_gcd_eq_one] at hb ⊢
  calc
    Nat.gcd a n = Nat.gcd n a := Nat.gcd_comm a n
    _ = Nat.gcd (a % n) n := Nat.gcd_rec n a
    _ = Nat.gcd (b % n) n := by rw [hmod]
    _ = Nat.gcd n b := (Nat.gcd_rec n b).symm
    _ = Nat.gcd b n := Nat.gcd_comm n b
    _ = 1 := hb

lemma coprime_lcm_right {a b m : ℕ} (ha : Nat.Coprime a m) (hb : Nat.Coprime b m) :
    Nat.Coprime (a.lcm b) m := by
  rw [Nat.coprime_iff_gcd_eq_one] at ha hb ⊢
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hplcm : p ∣ a.lcm b := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpm : p ∣ m := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  rcases (Nat.Prime.dvd_lcm hp).mp hplcm with hpa | hpb
  · have hpgcd : p ∣ Nat.gcd a m := Nat.dvd_gcd hpa hpm
    rw [ha] at hpgcd
    exact hp.not_dvd_one hpgcd
  · have hpgcd : p ∣ Nat.gcd b m := Nat.dvd_gcd hpb hpm
    rw [hb] at hpgcd
    exact hp.not_dvd_one hpgcd

lemma coprime_48_of_odd_sq_add_one' {m t : ℕ} (hodd : Odd m)
    (ht : (t ^ 2 + 1) % m = 0) : Nat.Coprime m 48 := by
  have hm2 : Nat.Coprime m 2 := Nat.coprime_two_right.mpr hodd
  have ht_dvd : m ∣ t ^ 2 + 1 := Nat.dvd_of_mod_eq_zero ht
  have hm3 : Nat.Coprime m 3 := by
    rw [Nat.coprime_comm]
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3t
    have h3t2 : 3 ∣ t ^ 2 + 1 := dvd_trans h3t ht_dvd
    have htmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    have hmod : (t ^ 2 + 1) % 3 = ((t % 3) ^ 2 + 1) % 3 := by
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    rw [Nat.mod_eq_zero_of_dvd h3t2] at hmod
    rcases htmod with h | h | h <;> rw [h] at hmod <;> norm_num at hmod
  have h24 : Nat.Coprime m (2 ^ 4) := hm2.pow_right 4
  have h48 : m.Coprime (2 ^ 4 * 3) := Nat.Coprime.mul_right h24 hm3
  simpa using h48

lemma coprime_t_m_of_sq_add_one' {m t : ℕ} (ht : (t ^ 2 + 1) % m = 0) :
    Nat.Coprime t m := by
  have hdvd : m ∣ t ^ 2 + 1 := Nat.dvd_of_mod_eq_zero ht
  have hg : Nat.gcd t m = 1 := by
    let d := Nat.gcd t m
    have hdt : d ∣ t := Nat.gcd_dvd_left t m
    have hdm : d ∣ m := Nat.gcd_dvd_right t m
    have hd1 : d ∣ (t ^ 2 + 1) := dvd_trans hdm hdvd
    have hdt2 : d ∣ t ^ 2 := by
      obtain ⟨k, hk⟩ := hdt
      exact ⟨d * k ^ 2, by rw [hk]; ring⟩
    have hsub : d ∣ (t ^ 2 + 1) - t ^ 2 := Nat.dvd_sub hd1 hdt2
    have hone : (t ^ 2 + 1) - t ^ 2 = 1 := by omega
    rw [hone] at hsub
    exact Nat.dvd_one.mp hsub
  exact Nat.coprime_iff_gcd_eq_one.mpr hg

/-- If `u ≡ t (mod m)` and `t² ≡ -1 (mod m)` with `m` odd, then
`gcd(u² - 1, m) = 1`. -/
lemma coprime_sq_sub_one_of_modEq {u t m : ℕ} (hu1 : 1 ≤ u) (hodd : Odd m)
    (ht : (t ^ 2 + 1) % m = 0) (hum : u % m = t % m) :
    Nat.Coprime (u ^ 2 - 1) m := by
  have hm2 : Nat.Coprime m 2 := Nat.coprime_two_right.mpr hodd
  have hmdvd : m ∣ u ^ 2 + 1 := by
    have ht_dvd : m ∣ t ^ 2 + 1 := Nat.dvd_of_mod_eq_zero ht
    have hmodEq : u ≡ t [MOD m] := by rw [Nat.ModEq]; exact hum
    have hsq : u ^ 2 ≡ t ^ 2 [MOD m] := Nat.ModEq.pow 2 hmodEq
    have hadd : u ^ 2 + 1 ≡ t ^ 2 + 1 [MOD m] :=
      Nat.ModEq.add hsq (Nat.ModEq.refl 1)
    have hzero : t ^ 2 + 1 ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr ht_dvd
    have := hadd.trans hzero
    exact Nat.modEq_zero_iff_dvd.mp this
  rw [Nat.coprime_iff_gcd_eq_one] at hm2 ⊢
  let d := Nat.gcd (u ^ 2 - 1) m
  have hdum : d ∣ u ^ 2 - 1 := Nat.gcd_dvd_left _ _
  have hdm : d ∣ m := Nat.gcd_dvd_right _ _
  have hdu1 : d ∣ u ^ 2 + 1 := dvd_trans hdm hmdvd
  have hd2 : d ∣ 2 := by
    have hsub : d ∣ (u ^ 2 + 1) - (u ^ 2 - 1) := Nat.dvd_sub hdu1 hdum
    have hdiff : (u ^ 2 + 1) - (u ^ 2 - 1) = 2 := by
      have hu2 : 1 ≤ u ^ 2 := by
        calc (1 : ℕ) = 1 ^ 2 := by norm_num
          _ ≤ u ^ 2 := by gcongr
      omega
    rw [hdiff] at hsub
    exact hsub
  have hd2cop : Nat.Coprime d 2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdiv : Nat.gcd d 2 ∣ Nat.gcd m 2 := Nat.dvd_gcd
      (dvd_trans (Nat.gcd_dvd_left d 2) hdm) (Nat.gcd_dvd_right d 2)
    rw [hm2] at hdiv
    exact Nat.dvd_one.mp hdiv
  have hd1 : d ∣ 1 := by
    have hgdvd : d ∣ Nat.gcd d 2 := Nat.dvd_gcd (dvd_refl d) hd2
    rw [Nat.coprime_iff_gcd_eq_one.mp hd2cop] at hgdvd
    exact hgdvd
  exact Nat.dvd_one.mp hd1

theorem exists_class_g'_combining
    (U : Finset ℕ) (q : ℕ → ℕ) (m t : ℕ)
    (hne : U.Nonempty)
    (hmod : ∀ u ∈ U, u % 24 = 11)
    (hq : ∀ u ∈ U, q u = 1 ∨ ((q u).Prime ∧ 3 < q u ∧ q u ∣ u + 1 ∧ ¬ (q u) ^ 2 ∣ u + 1))
    (hsign : ∀ u ∈ U, ∀ v ∈ U, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      ¬ (ℓ ∣ u - 1 ∧ ℓ ∣ v + 1))
    (hm : 1 < m) (hodd : Odd m) (ht : (t ^ 2 + 1) % m = 0)
    (hum : ∀ u ∈ U, u % m = t % m) :
    let d : ℕ → ℕ := fun u => (u ^ 2 - 1) / q u
    let L : ℕ := U.lcm d
    ∃ g' : ℕ,
      g' % 48 = 35 ∧
      g' % m = t % m ∧
      (∀ u ∈ U, g' ≡ u [MOD d u]) ∧
      g' ^ 2 ≡ 1 [MOD L] ∧
      Nat.Coprime g' (2 * m * L) ∧
      Nat.Coprime L m := by
  classical
  dsimp only
  let d : ℕ → ℕ := fun u => (u ^ 2 - 1) / q u
  let L : ℕ := U.lcm d
  obtain ⟨g, hg24, hgdu, hg2, hgcopL, hL24, hLnot16, hgcd24⟩ :=
    exists_sign_class U q hne hmod hq hsign
  have hL0 : L ≠ 0 := by
    intro hLzero
    obtain ⟨u, hu, hdu0⟩ := Finset.lcm_eq_zero_iff.mp hLzero
    exact (d_pos_of_spec (hmod u hu) (hq u hu)).ne' hdu0
  have hdu_ne : ∀ u ∈ U, d u ≠ 0 := fun u hu =>
    (d_pos_of_spec (hmod u hu) (hq u hu)).ne'
  -- L is coprime to m
  have hLcopm : Nat.Coprime L m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hpL : p ∣ L := dvd_trans hpg (Nat.gcd_dvd_left L m)
    have hpm : p ∣ m := dvd_trans hpg (Nat.gcd_dvd_right L m)
    obtain ⟨u, hu, hpdu⟩ :=
      (prime_dvd_finset_lcm_iff U d hdu_ne hp).mp hpL
    have hcop_sq : Nat.Coprime (u ^ 2 - 1) m :=
      coprime_sq_sub_one_of_modEq (by have := ge_thirteen_of_mod24_eq11 (hmod u hu); omega) hodd ht (hum u hu)
    have hdu_dvd : d u ∣ u ^ 2 - 1 := d_dvd_sq_sub_one_of_spec (hmod u hu) (hq u hu)
    have hp_sq : p ∣ u ^ 2 - 1 := dvd_trans hpdu hdu_dvd
    have hpgcd : p ∣ Nat.gcd (u ^ 2 - 1) m := Nat.dvd_gcd hp_sq hpm
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop_sq] at hpgcd
    exact hp.not_dvd_one hpgcd
  -- combine g mod L with 35 mod 48
  have hg35 : g ≡ 35 [MOD Nat.gcd L 48] := by
    rw [hgcd24, Nat.ModEq, hg24]
  obtain ⟨x, hx⟩ := Nat.chineseRemainder' (m := 48) (n := L) (a := g) (b := 35) hg35
  -- x ≡ g mod L, x ≡ 35 mod 48.
  have hxL : x % L = g % L := hx.1
  have hx48 : x % 48 = 35 % 48 := hx.2
  have hx48' : x % 48 = 35 := by simpa using hx48
  -- combine x mod lcm(L,48) with t mod m
  have hm48 : Nat.Coprime m 48 := coprime_48_of_odd_sq_add_one' hodd ht
  have hlcopm : Nat.Coprime (L.lcm 48) m :=
    coprime_lcm_right hLcopm hm48.symm
  obtain ⟨y, hy⟩ := Nat.chineseRemainder (n := L.lcm 48) (m := m) hlcopm x t
  have hyLcm : y ≡ x [MOD L.lcm 48] := hy.1
  have hym : y % m = t % m := hy.2
  have hyL_mod : y ≡ x [MOD L] := Nat.ModEq.of_dvd (Nat.dvd_lcm_left L 48) hyLcm
  have hy48_mod : y ≡ x [MOD 48] := Nat.ModEq.of_dvd (Nat.dvd_lcm_right L 48) hyLcm
  have hy48 : y % 48 = 35 := by
    have hx35 : x ≡ 35 [MOD 48] := by rw [Nat.ModEq]; exact hx48'
    have h := hy48_mod.trans hx35
    rw [Nat.ModEq] at h
    simpa using h
  have hyg : y ≡ g [MOD L] := by
    have hxg : x ≡ g [MOD L] := by rw [Nat.ModEq]; exact hxL
    exact hyL_mod.trans hxg
  have hy_du : ∀ u ∈ U, y ≡ u [MOD d u] := by
    intro u hu
    have hduL : d u ∣ L := Finset.dvd_lcm hu
    exact (Nat.ModEq.of_dvd hduL hyg).trans (hgdu u hu)
  have hy_sq : y ^ 2 ≡ 1 [MOD L] := by
    exact (Nat.ModEq.pow 2 hyg).trans hg2
  have hy_copL : Nat.Coprime y L := by
    apply coprime_of_modEq' (n := L) (b := g)
    · exact hyg
    · exact hgcopL
  have hy_copm : Nat.Coprime y m := by
    apply coprime_of_modEq' (n := m) (b := t)
    · rw [Nat.ModEq]; exact hym
    · exact coprime_t_m_of_sq_add_one' ht
  have hy_cop2 : Nat.Coprime y 2 := by
    apply coprime_of_modEq' (n := 2) (b := 35)
    · rw [Nat.ModEq]
      have hdm := Nat.mod_mod_of_dvd y (show 2 ∣ 48 by norm_num)
      rw [hy48] at hdm
      rw [← hdm]
    · norm_num
  have hy_cop2m : Nat.Coprime y (2 * m) := Nat.Coprime.mul_right hy_cop2 hy_copm
  have hy_copall : Nat.Coprime y (2 * m * L) :=
    Nat.Coprime.mul_right hy_cop2m hy_copL
  exact ⟨y, hy48, hym, hy_du, hy_sq, hy_copall, hLcopm⟩

end

end ShuniaWilliams.G2b2.Sign
