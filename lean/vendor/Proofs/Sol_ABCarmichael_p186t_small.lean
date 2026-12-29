/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186t_small`, Prove2Me theorem ab044b55-64e0-5faa-a896-bde0437baf34
  https://prove2.me/theorems/ab044b55-64e0-5faa-a896-bde0437baf34
Submission e9de367f-1098-45c7-b750-f291516645dc by vincentmele,
  submitted 2026-12-23 09:07 UTC, accepted 2026-12-23 09:08 UTC.
Statement by vincentmele, published 2026-12-23 09:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 09:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186t_small`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace ABCarmichael
private lemma p186t_small_key (u : ℝ) (h1 : 1 ≤ u) (h2 : u ≤ 200) :
    (u / 3 + 4) * Real.log u ≤ 2 * u := by
  have hu : 0 < u := by linarith
  have tang : ∀ c : ℝ, 0 < c → Real.log u ≤ Real.log c + u / c - 1 := by
    intro c hc
    have := Real.log_le_sub_one_of_pos (div_pos hu hc)
    rw [Real.log_div hu.ne' hc.ne'] at this
    linarith
  have hpos : (0:ℝ) ≤ u / 3 + 4 := by positivity
  have l2 := Real.log_two_lt_d9
  have l3 := Real.log_three_lt_d9
  have l5 := Real.log_five_lt_d9
  rcases le_total u 4.75 with h | h
  · have t := tang 3 (by norm_num)
    have := mul_le_mul_of_nonneg_left t hpos
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  rcases le_total u 22 with h' | h'
  · have t := tang 8 (by norm_num)
    have e : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := mul_le_mul_of_nonneg_left t hpos
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  · have t := tang 100 (by norm_num)
    have e : Real.log 100 = 2 * Real.log 2 + 2 * Real.log 5 := by
      rw [show (100:ℝ) = 2 ^ 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; norm_num
    have := mul_le_mul_of_nonneg_left t hpos
    nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h2)]

private lemma p186t_small_cnt (m : ℕ) (hm : 0 < m) (v : ℤ) (t z : ℝ) (hz : 0 ≤ z) (B : Finset ℕ)
    (hB : ∀ n ∈ B, t < n ∧ (n:ℝ) ≤ t + z ∧ (n:ℤ) ≡ v [ZMOD m]) :
    (B.card : ℝ) ≤ z / m + 1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm'' : (m:ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : B.card ≤ (Finset.Ioc ⌊(t - v) / m⌋ ⌊(t - v) / m + z / m⌋).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => ((n:ℤ) - v) / m)
    · intro n hn
      obtain ⟨h1, h2, h3⟩ := hB n hn
      obtain ⟨k, hk⟩ := h3.symm.dvd
      have hd : ((n:ℤ) - v) / m = k := by
        rw [hk]; exact Int.mul_ediv_cancel_left _ hm''
      have hkr : (n:ℝ) - v = m * k := by exact_mod_cast hk
      simp only [Finset.coe_Ioc, Set.mem_Ioc, hd, Int.floor_lt, Int.le_floor]
      constructor
      · rw [div_lt_iff₀ hm']; linarith
      · rw [← add_div, le_div_iff₀ hm']
        nlinarith
    · intro a ha b hb hab
      obtain ⟨_, _, h3⟩ := hB a ha
      obtain ⟨_, _, h3'⟩ := hB b hb
      obtain ⟨k, hk⟩ := h3.symm.dvd
      obtain ⟨k', hk'⟩ := h3'.symm.dvd
      have hd : ((a:ℤ) - v) / m = k := by rw [hk]; exact Int.mul_ediv_cancel_left _ hm''
      have hd' : ((b:ℤ) - v) / m = k' := by rw [hk']; exact Int.mul_ediv_cancel_left _ hm''
      simp only at hab
      rw [hd, hd'] at hab
      subst hab
      exact_mod_cast (by linarith : (a:ℤ) = b)
  rw [Int.card_Ioc] at key
  have key' : (B.card:ℝ) ≤ (((⌊(t - v) / m + z / m⌋ - ⌊(t - v) / m⌋).toNat : ℕ) : ℝ) := by
    exact_mod_cast key
  refine key'.trans ?_
  have f1 := Int.floor_le ((t - v) / m + z / m)
  have f2 := Int.lt_floor_add_one ((t - v) / m)
  by_cases hba : 0 ≤ ⌊(t - v) / m + z / m⌋ - ⌊(t - v) / m⌋
  · have e : (((⌊(t - v) / m + z / m⌋ - ⌊(t - v) / m⌋).toNat : ℕ) : ℝ)
        = ((⌊(t - v) / m + z / m⌋ - ⌊(t - v) / m⌋ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hba
    rw [e]; push_cast; linarith
  · rw [Int.toNat_eq_zero.2 (by omega)]
    have : 0 ≤ z / m := by positivity
    simp; linarith

private lemma p186t_small_phi (q : ℕ) (hq : 0 < q) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ∣ q) :
    (Nat.totient q : ℝ) ≤ q * ∏ p ∈ T, (1 - 1 / (p:ℝ)) := by
  have h := Nat.totient_eq_mul_prod_factors q
  have hR : (Nat.totient q : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → ℝ) h
    push_cast at this
    exact this
  have hsub : T ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨h1, h2⟩ := hT p hp
    exact Nat.mem_primeFactors.2 ⟨h1, h2, hq.ne'⟩
  have hsplit := Finset.prod_sdiff (f := fun p : ℕ => (1 - (p:ℝ)⁻¹)) hsub
  have h1 : ∏ p ∈ q.primeFactors \ T, (1 - (p:ℝ)⁻¹) ≤ 1 := by
    apply Finset.prod_le_one
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hp).1
      have : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hpp.one_lt.le)
      linarith
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hp).1
      have : 0 ≤ (p:ℝ)⁻¹ := by positivity
      linarith
  have h2 : 0 ≤ ∏ p ∈ T, (1 - (p:ℝ)⁻¹) := by
    apply Finset.prod_nonneg
    intro p hp
    have hpp := (hT p hp).1
    have : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hpp.one_lt.le)
    linarith
  have hq' : (0:ℝ) ≤ q := by positivity
  rw [hR]
  apply mul_le_mul_of_nonneg_left _ hq'
  simp only [one_div]
  rw [← hsplit]
  nlinarith

private lemma p186t_small_phi2 (q : ℕ) (hq : 0 < q) (h2 : 2 ∣ q) : (Nat.totient q : ℝ) ≤ q * (1 / 2) := by
  have := p186t_small_phi q hq {2} (by simpa using ⟨Nat.prime_two, h2⟩)
  simpa using this.trans_eq (by norm_num)

private lemma p186t_small_phi3 (q : ℕ) (hq : 0 < q) (h3 : 3 ∣ q) : (Nat.totient q : ℝ) ≤ q * (2 / 3) := by
  have := p186t_small_phi q hq {3} (by simpa using ⟨Nat.prime_three, h3⟩)
  simpa using this.trans_eq (by norm_num)

private lemma p186t_small_phi6 (q : ℕ) (hq : 0 < q) (h2 : 2 ∣ q) (h3 : 3 ∣ q) :
    (Nat.totient q : ℝ) ≤ q * (1 / 3) := by
  have := p186t_small_phi q hq {2, 3} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨Nat.prime_two, h2⟩
    · exact ⟨Nat.prime_three, h3⟩)
  rw [Finset.prod_pair (by norm_num)] at this
  refine this.trans_eq ?_
  norm_num

private lemma p186t_small_cls (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (hco : Nat.Coprime q m) (j r : ℤ)
    (t z : ℝ) (hz : 0 ≤ z) (B : Finset ℕ)
    (hB : ∀ n ∈ B, t < n ∧ (n:ℝ) ≤ t + z ∧ (n:ℤ) ≡ j [ZMOD q] ∧ (n:ℤ) ≡ r [ZMOD m]) :
    (B.card : ℝ) ≤ z / ((q:ℝ) * m) + 1 := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ z / ((q:ℝ) * m) := by positivity
    linarith
  have := p186t_small_cnt (q * m) (Nat.mul_pos hq hm) (x:ℤ) t z hz B (by
    intro n hn
    obtain ⟨h1, h2, h3, h4⟩ := hB n hn
    obtain ⟨_, _, h3', h4'⟩ := hB x hx
    refine ⟨h1, h2, ?_⟩
    have hco' : (q:ℤ).natAbs.Coprime (m:ℤ).natAbs := by simpa using hco
    have := (Int.modEq_and_modEq_iff_modEq_mul hco').1 ⟨h3.trans h3'.symm, h4.trans h4'.symm⟩
    push_cast
    exact this)
  push_cast at this
  exact this

private lemma p186t_small_cls' (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (hco : Nat.Coprime q m) (j r : ℤ)
    (t u : ℝ) (hu : 0 ≤ u) (B : Finset ℕ)
    (hB : ∀ n ∈ B, t < n ∧ (n:ℝ) ≤ t + u * q ∧ (n:ℤ) ≡ j [ZMOD q] ∧ (n:ℤ) ≡ r [ZMOD m]) :
    (B.card : ℝ) ≤ u / m + 1 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have := p186t_small_cls q m hq hm hco j r t (u * q) (by positivity) B hB
  have e : u * q / ((q:ℝ) * m) = u / m := by field_simp
  rwa [e] at this

private lemma p186t_small_sieve_a (n : ℕ) (hp : n.Prime) (h3 : 3 < n) : n % 6 = 1 ∨ n % 6 = 5 := by
  have h2 : ¬ 2 ∣ n := fun h => by
    rcases (Nat.dvd_prime hp).1 h with h | h <;> omega
  have h3' : ¬ 3 ∣ n := fun h => by
    rcases (Nat.dvd_prime hp).1 h with h | h <;> omega
  omega

private lemma p186t_small_sieve_b (n : ℕ) (hp : n.Prime) (h3 : n ≠ 3) : n % 3 = 1 ∨ n % 3 = 2 := by
  have h3' : ¬ 3 ∣ n := fun h => by
    rcases (Nat.dvd_prime hp).1 h with h | h <;> omega
  omega

private lemma p186t_small_sieve_c (n : ℕ) (hp : n.Prime) (h3 : n ≠ 2) : n % 2 = 1 := by
  have h2 : ¬ 2 ∣ n := fun h => by
    rcases (Nat.dvd_prime hp).1 h with h | h <;> omega
  omega

private theorem p186t_small (q : ℕ) (j : ℤ) (t z : ℝ) (hq : 1 ≤ q) (hqz : (q : ℝ) < z)
    (hj : IsCoprime j (q : ℤ)) (ht : 0 ≤ t) (hz : z ≤ 200 * q) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log (z / q)) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hqpos : 0 < q := hq
  obtain ⟨u, rfl⟩ : ∃ u, z = u * q := ⟨z / q, by field_simp⟩
  have hu1 : 1 < u := by nlinarith
  have hu200 : u ≤ 200 := by nlinarith
  have hz0 : 0 ≤ u * q := by positivity
  have hdiv : u * q / q = u := mul_div_cancel_right₀ _ hq0.ne'
  rw [hdiv]
  -- the finset
  set A : Finset ℕ := (Finset.Ioc ⌊t⌋₊ ⌊t + u * q⌋₊).filter
    (fun p => p.Prime ∧ (p:ℤ) ≡ j [ZMOD q]) with hAdef
  have hA : ∀ n ∈ A, t < n ∧ (n:ℝ) ≤ t + u * q ∧ n.Prime ∧ (n:ℤ) ≡ j [ZMOD q] := by
    intro n hn
    simp only [hAdef, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hn
    exact ⟨(Nat.floor_lt ht).1 h1, (Nat.le_floor_iff (by linarith)).1 h2, h3, h4⟩
  have hS : {p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + u * q ∧ (p : ℤ) ≡ j [ZMOD q]} = ↑A := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.mem_coe, hAdef, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨h3, h1, h2, h4⟩
      exact ⟨⟨(Nat.floor_lt ht).2 h1, (Nat.le_floor_iff (by linarith)).2 h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h3, (Nat.floor_lt ht).1 h1, (Nat.le_floor_iff (by linarith)).1 h2, h4⟩
  rw [hS, Set.ncard_coe_finset]
  have hφ0 : (0:ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hqpos
  have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hlog : 0 < Real.log u := Real.log_pos hu1
  have hcp : (A.card : ℝ) * Nat.totient q ≤ (u / 3 + 4) * q := by
    have hc0 : (0:ℝ) ≤ A.card := by positivity
    have hu0 : (0:ℝ) < u := by linarith
    by_cases h2 : 2 ∣ q <;> by_cases h3 : 3 ∣ q
    · -- 6 ∣ q
      have hc : (A.card : ℝ) ≤ u + 1 := by
        have := p186t_small_cnt q hqpos (j) t (u * q) hz0 A (fun n hn =>
          ⟨(hA n hn).1, (hA n hn).2.1, (hA n hn).2.2.2⟩)
        have e : u * q / q = u := hdiv
        rw [e] at this; exact this
      have hφ := p186t_small_phi6 q hqpos h2 h3
      have := mul_le_mul hc hφ hφ0.le (by linarith)
      nlinarith
    · -- 2 ∣ q, 3 ∤ q
      have hco : Nat.Coprime q 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm
      have hsub : A ⊆ (A.filter (fun n => n = 3)) ∪ (A.filter (fun n => n % 3 = 1)) ∪
          (A.filter (fun n => n % 3 = 2)) := by
        intro n hn
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : n = 3
        · tauto
        · rcases p186t_small_sieve_b n (hA n hn).2.2.1 h with h' | h' <;> tauto
      have hn : A.card ≤ (A.filter (fun n => n = 3)).card + (A.filter (fun n => n % 3 = 1)).card +
          (A.filter (fun n => n % 3 = 2)).card :=
        (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have c1 : (A.filter (fun n => n = 3)).card ≤ 1 :=
        Finset.card_le_one.2 (fun a ha b hb => by
          have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; omega)
      have c2 := p186t_small_cls' q 3 hqpos (by norm_num) hco j 1 t u hu0.le
        (A.filter (fun n => n % 3 = 1)) (fun n hn => by
          obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
          obtain ⟨a1, a2, _, a4⟩ := hA n hn1
          refine ⟨a1, a2, a4, ?_⟩
          unfold Int.ModEq; push_cast; omega)
      have c3 := p186t_small_cls' q 3 hqpos (by norm_num) hco j 2 t u hu0.le
        (A.filter (fun n => n % 3 = 2)) (fun n hn => by
          obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
          obtain ⟨a1, a2, _, a4⟩ := hA n hn1
          refine ⟨a1, a2, a4, ?_⟩
          unfold Int.ModEq; push_cast; omega)
      have hc : (A.card : ℝ) ≤ 2 * u / 3 + 3 := by
        have : (A.card : ℝ) ≤ ((A.filter (fun n => n = 3)).card : ℝ) +
            ((A.filter (fun n => n % 3 = 1)).card : ℝ) + ((A.filter (fun n => n % 3 = 2)).card : ℝ) := by
          exact_mod_cast hn
        have c1' : ((A.filter (fun n => n = 3)).card : ℝ) ≤ 1 := by exact_mod_cast c1
        push_cast at c2 c3
        linarith
      have hφ := p186t_small_phi2 q hqpos h2
      have := mul_le_mul hc hφ hφ0.le (by linarith)
      nlinarith
    · -- 2 ∤ q, 3 ∣ q
      have hco : Nat.Coprime q 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2).symm
      have hsub : A ⊆ (A.filter (fun n => n = 2)) ∪ (A.filter (fun n => n % 2 = 1)) := by
        intro n hn
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : n = 2
        · tauto
        · have := p186t_small_sieve_c n (hA n hn).2.2.1 h; tauto
      have hn : A.card ≤ (A.filter (fun n => n = 2)).card + (A.filter (fun n => n % 2 = 1)).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have c1 : (A.filter (fun n => n = 2)).card ≤ 1 :=
        Finset.card_le_one.2 (fun a ha b hb => by
          have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; omega)
      have c2 := p186t_small_cls' q 2 hqpos (by norm_num) hco j 1 t u hu0.le
        (A.filter (fun n => n % 2 = 1)) (fun n hn => by
          obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
          obtain ⟨a1, a2, _, a4⟩ := hA n hn1
          refine ⟨a1, a2, a4, ?_⟩
          unfold Int.ModEq; push_cast; omega)
      have hc : (A.card : ℝ) ≤ u / 2 + 2 := by
        have : (A.card : ℝ) ≤ ((A.filter (fun n => n = 2)).card : ℝ) +
            ((A.filter (fun n => n % 2 = 1)).card : ℝ) := by
          exact_mod_cast hn
        have c1' : ((A.filter (fun n => n = 2)).card : ℝ) ≤ 1 := by exact_mod_cast c1
        push_cast at c2
        linarith
      have hφ := p186t_small_phi3 q hqpos h3
      have := mul_le_mul hc hφ hφ0.le (by linarith)
      nlinarith
    · -- 2 ∤ q, 3 ∤ q
      have hco2 : Nat.Coprime q 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2).symm
      have hco3 : Nat.Coprime q 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm
      have hco : Nat.Coprime q 6 := Nat.Coprime.mul_right hco2 hco3
      have hsub : A ⊆ (A.filter (fun n => n ≤ 3)) ∪ (A.filter (fun n => n % 6 = 1)) ∪
          (A.filter (fun n => n % 6 = 5)) := by
        intro n hn
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : n ≤ 3
        · tauto
        · rcases p186t_small_sieve_a n (hA n hn).2.2.1 (by omega) with h' | h' <;> tauto
      have hn : A.card ≤ (A.filter (fun n => n ≤ 3)).card + (A.filter (fun n => n % 6 = 1)).card +
          (A.filter (fun n => n % 6 = 5)).card :=
        (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have c1 : (A.filter (fun n => n ≤ 3)).card ≤ 2 := by
        refine (Finset.card_le_card (t := {2, 3}) ?_).trans Finset.card_le_two
        intro n hn
        obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
        have := (hA n hn1).2.2.1.two_le
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have c2 := p186t_small_cls' q 6 hqpos (by norm_num) hco j 1 t u hu0.le
        (A.filter (fun n => n % 6 = 1)) (fun n hn => by
          obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
          obtain ⟨a1, a2, _, a4⟩ := hA n hn1
          refine ⟨a1, a2, a4, ?_⟩
          unfold Int.ModEq; push_cast; omega)
      have c3 := p186t_small_cls' q 6 hqpos (by norm_num) hco j 5 t u hu0.le
        (A.filter (fun n => n % 6 = 5)) (fun n hn => by
          obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
          obtain ⟨a1, a2, _, a4⟩ := hA n hn1
          refine ⟨a1, a2, a4, ?_⟩
          unfold Int.ModEq; push_cast; omega)
      have hc : (A.card : ℝ) ≤ u / 3 + 4 := by
        have : (A.card : ℝ) ≤ ((A.filter (fun n => n ≤ 3)).card : ℝ) +
            ((A.filter (fun n => n % 6 = 1)).card : ℝ) + ((A.filter (fun n => n % 6 = 5)).card : ℝ) := by
          exact_mod_cast hn
        have c1' : ((A.filter (fun n => n ≤ 3)).card : ℝ) ≤ 2 := by exact_mod_cast c1
        push_cast at c2 c3
        linarith
      have := mul_le_mul hc hφq hφ0.le (by linarith)
      nlinarith
  have hpos : 0 < (Nat.totient q : ℝ) * Real.log u := mul_pos hφ0 hlog
  rw [le_div_iff₀ hpos]
  have k := p186t_small_key u hu1.le hu200
  nlinarith [mul_le_mul_of_nonneg_right hcp hlog.le, mul_le_mul_of_nonneg_left k hq0.le]

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186t_small (q : ℕ) (j : ℤ) (t z : ℝ) (hq : 1 ≤ q) (hqz : (q : ℝ) < z)
    (hj : IsCoprime j (q : ℤ)) (ht : 0 ≤ t) (hz : z ≤ 200 * q) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log (z / q)) :=
  ABCarmichael.p186t_small q j t z hq hqz hj ht hz
