import Mathlib
import PWExist2aStatement

namespace PW2a

/-! ### Proofs: Lemma Z+, the mod 12 table, Lemma 7.9' (the notes on existence section 2, and its review) -/

/-- If `x` is a root of `1 + x + ... + x^{k-1}` in `ZMod p` (`k` prime) and not (`p = k` and `x = 1`),
then `x` has order `k`. -/
lemma order_of_geom_zero {p k : ℕ} [Fact p.Prime] (hp : p.Prime) (hk : k.Prime) (x : ZMod p)
    (hsum : ∑ i ∈ Finset.range k, x ^ i = 0) (hne : ¬ (p = k ∧ x = 1)) : orderOf x = k := by
  haveI : Fact k.Prime := ⟨hk⟩
  have hpow : x ^ k = 1 := by
    have := geom_sum_mul x k
    rw [hsum, zero_mul] at this
    exact (sub_eq_zero.mp this.symm)
  have hx1 : x ≠ 1 := by
    intro h
    subst h
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    have : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hsum
    exact hne ⟨(Nat.prime_dvd_prime_iff_eq hp hk).mp this, rfl⟩
  exact orderOf_eq_prime hpow hx1

lemma mod_eq_one_of_dvd_pred {p m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) (h : m ∣ p - 1) : p % m = 1 := by
  obtain ⟨c, hc⟩ := h
  have : p = m * c + 1 := by omega
  rw [this, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

lemma zplus_one {b k p : ℕ} (hb : 2 ≤ b) (hk : k.Prime) (hk5 : 5 ≤ k) (hp : p.Prime)
    (hkb : ¬ k ∣ b - 1) (hd : p ∣ ∑ i ∈ Finset.range k, b ^ i) :
    orderOf (b : ZMod p) = k ∧ p % k = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsum : ∑ i ∈ Finset.range k, (b : ZMod p) ^ i = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at this
    exact this
  have hord : orderOf (b : ZMod p) = k := by
    apply order_of_geom_zero hp hk _ hsum
    rintro ⟨rfl, h1⟩
    apply hkb
    have h2 : (b : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h1
    have h3 : b ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
    exact (Nat.modEq_iff_dvd' (by omega)).mp h3.symm
  refine ⟨hord, ?_⟩
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hord
    simp at hord
    omega
  have hdvd : k ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hb0
  exact mod_eq_one_of_dvd_pred hp.two_le (by omega) hdvd

lemma zplus_two {b k p : ℕ} (hb : 2 ≤ b) (hk : k.Prime) (hk5 : 5 ≤ k) (hp : p.Prime)
    (hkb : ¬ k ∣ b + 1) (hd : (p : ℤ) ∣ ∑ i ∈ Finset.range k, (-(b : ℤ)) ^ i) :
    orderOf (b : ZMod p) = 2 * k ∧ p % (2 * k) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsum : ∑ i ∈ Finset.range k, (-(b : ZMod p)) ^ i = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at this
    exact this
  have hord : orderOf (-(b : ZMod p)) = k := by
    apply order_of_geom_zero hp hk _ hsum
    rintro ⟨rfl, h1⟩
    apply hkb
    have h2 : ((b + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [← sub_eq_zero.mpr h1.symm]
      ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp h2
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hord
    simp at hord
    omega
  have hnb0 : (-(b : ZMod p)) ≠ 0 := neg_ne_zero.mpr hb0
  have hdvd : k ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hnb0
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hneg : orderOf (-1 : ZMod p) = 2 := by
    rw [orderOf_neg_one, ZMod.ringChar_zmod_n]
    simp [hp2]
  have hb : (b : ZMod p) = (-1) * (-(b : ZMod p)) := by ring
  have hcop : (orderOf (-1 : ZMod p)).Coprime (orderOf (-(b : ZMod p))) := by
    rw [hneg, hord]
    exact (Nat.coprime_primes Nat.prime_two hk).mpr (by omega)
  have hord2 : orderOf (b : ZMod p) = 2 * k := by
    rw [hb, (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hneg, hord]
  refine ⟨hord2, ?_⟩
  have hdvd2 : 2 * k ∣ p - 1 := hord2 ▸ ZMod.orderOf_dvd_card_sub_one hb0
  exact mod_eq_one_of_dvd_pred hp.two_le (by omega) hdvd2

theorem lemmaZPlus : LemmaZPlus := by
  intro b k p hb hk hk5 hp
  exact ⟨fun h1 h2 => zplus_one hb hk hk5 hp h1 h2, fun h1 h2 => zplus_two hb hk hk5 hp h1 h2⟩

/-! ### The mod 12 table -/

lemma geom12_shift (B : ZMod 12) (k : ℕ) (hk : 2 ≤ k) :
    ∑ i ∈ Finset.range (k + 12), B ^ i = ∑ i ∈ Finset.range k, B ^ i := by
  have h0 : ∀ B : ZMod 12, B ^ 2 * (∑ i ∈ Finset.range 12, B ^ i) = 0 := by decide +kernel
  have h1 : ∑ i ∈ Finset.range (k + 12), B ^ i =
      ∑ i ∈ Finset.range k, B ^ i + B ^ k * ∑ i ∈ Finset.range 12, B ^ i := by
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
  have h2 : B ^ k * ∑ i ∈ Finset.range 12, B ^ i = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have := h0 B
    calc B ^ (j + 2) * ∑ i ∈ Finset.range 12, B ^ i
        = B ^ j * (B ^ 2 * ∑ i ∈ Finset.range 12, B ^ i) := by ring
      _ = 0 := by rw [this, mul_zero]
  rw [h1, h2, add_zero]

lemma geom12_congr (B : ZMod 12) (κ k : ℕ) (hκ : 2 ≤ κ) (h : κ ≤ k) (hmod : k % 12 = κ % 12) :
    ∑ i ∈ Finset.range k, B ^ i = ∑ i ∈ Finset.range κ, B ^ i := by
  obtain ⟨j, hj⟩ : ∃ j, k = κ + 12 * j := ⟨(k - κ) / 12, by omega⟩
  subst hj
  clear hmod h
  induction j with
  | zero => simp
  | succ j ih =>
    have : κ + 12 * (j + 1) = (κ + 12 * j) + 12 := by ring
    rw [this, geom12_shift B _ (by omega), ih]

/-- The table of the notes on existence, section 2.2, in `ZMod 12`: for every good `B` some `κ ∈ {13, 5, 7, 11}` has
`Φ_κ(B) ∈ {5, 7}`. -/
lemma table12 : ∀ B : ZMod 12, (B = 0 ∨ B = 3 ∨ B = 8 ∨ B = 11) ∨
    (∃ κ ∈ ({13, 5, 7, 11} : Finset ℕ), (∑ i ∈ Finset.range κ, B ^ i = 5 ∨
      ∑ i ∈ Finset.range κ, B ^ i = 7)) := by
  decide +kernel

lemma exists_k_V (B : ℤ) (hB : B % 12 ≠ 0 ∧ B % 12 ≠ 3 ∧ B % 12 ≠ 8 ∧ B % 12 ≠ 11) (N : ℕ) :
    ∃ k : ℕ, k.Prime ∧ N < k ∧ 5 ≤ k ∧
      ((∑ i ∈ Finset.range k, B ^ i) % 12 = 5 ∨ (∑ i ∈ Finset.range k, B ^ i) % 12 = 7) := by
  have hcases := table12 (B : ZMod 12)
  have hB' : ¬ ((B : ZMod 12) = 0 ∨ (B : ZMod 12) = 3 ∨ (B : ZMod 12) = 8 ∨ (B : ZMod 12) = 11) := by
    have key : ∀ c : ℤ, ((c : ZMod 12) = 0 ∨ (c : ZMod 12) = 3 ∨ (c : ZMod 12) = 8 ∨ (c : ZMod 12) = 11) →
        (c % 12 = 0 ∨ c % 12 = 3 ∨ c % 12 = 8 ∨ c % 12 = 11) := by
      intro c hc
      have h : ∀ v : ℤ, (c : ZMod 12) = (v : ZMod 12) → c % 12 = v % 12 := by
        intro v hv
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hv
      rcases hc with hc | hc | hc | hc
      · have := h 0 (by simpa using hc); omega
      · have := h 3 (by simpa using hc); omega
      · have := h 8 (by simpa using hc); omega
      · have := h 11 (by simpa using hc); omega
    intro hc
    have := key B hc
    omega
  obtain ⟨κ, hκ, hval⟩ := hcases.resolve_left hB'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hκ
  have hκ12 : Nat.Coprime (κ % 12) 12 := by
    rcases hκ with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨k, hkN, hkp, hkmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max N 13) (q := 12) (by norm_num)
    hκ12
  have hkmod' : k % 12 = κ % 12 := by
    have := hkmod
    unfold Nat.ModEq at this
    omega
  have hκ13 : κ ≤ 13 := by rcases hκ with rfl | rfl | rfl | rfl <;> norm_num
  have hκ2 : 2 ≤ κ := by rcases hκ with rfl | rfl | rfl | rfl <;> norm_num
  have hkN' : N < k := lt_of_le_of_lt (le_max_left _ _) hkN
  have hk13 : 13 < k := lt_of_le_of_lt (le_max_right _ _) hkN
  refine ⟨k, hkp, hkN', by omega, ?_⟩
  have hsum : ∑ i ∈ Finset.range k, (B : ZMod 12) ^ i = ∑ i ∈ Finset.range κ, (B : ZMod 12) ^ i :=
    geom12_congr _ κ k hκ2 (by omega) hkmod'
  have hcast : (((∑ i ∈ Finset.range k, B ^ i : ℤ)) : ZMod 12) =
      ∑ i ∈ Finset.range κ, (B : ZMod 12) ^ i := by
    rw [← hsum]; push_cast; rfl
  have h : ∀ v : ℤ, (((∑ i ∈ Finset.range k, B ^ i : ℤ)) : ZMod 12) = (v : ZMod 12) →
      (∑ i ∈ Finset.range k, B ^ i) % 12 = v % 12 := by
    intro v hv
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hv
  rcases hval with hv | hv
  · left
    have := h 5 (by rw [hcast, hv]; norm_num)
    omega
  · right
    have := h 7 (by rw [hcast, hv]; norm_num)
    omega

/-- A natural number `≡ 5 or 7 (mod 12)` has a prime factor `≡ 5 or 7 (mod 12)` (`χ₁₂` is multiplicative). -/
lemma exists_prime_5_7 : ∀ n : ℕ, (n % 12 = 5 ∨ n % 12 = 7) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p % 12 = 5 ∨ p % 12 = 7) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hn1 : n ≠ 1 := by omega
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hp2 : p % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
      subst this
      omega
    have hp3 : p % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
      subst this
      omega
    by_cases hp57 : p % 12 = 5 ∨ p % 12 = 7
    · exact ⟨p, hp, hpn, hp57⟩
    · obtain ⟨c, hc⟩ := hpn
      have hc0 : c ≠ 0 := by rintro rfl; omega
      have hpc : 2 ≤ p := hp.two_le
      have hclt : c < n := by
        rw [hc]
        have : 2 ≤ p := hp.two_le
        nlinarith [Nat.pos_of_ne_zero hc0]
      have hmul : n % 12 = ((p % 12) * (c % 12)) % 12 := by rw [hc, Nat.mul_mod]
      have hp12 : p % 12 = 1 ∨ p % 12 = 11 := by omega
      have hc57 : c % 12 = 5 ∨ c % 12 = 7 := by
        rcases hp12 with h | h
        · rw [h] at hmul; omega
        · rw [h] at hmul; omega
      obtain ⟨q, hq, hqc, hq57⟩ := ih c hclt hc57
      exact ⟨q, hq, hqc.trans ⟨p, by rw [hc]; ring⟩, hq57⟩

/-! ### Lemma 7.9' -/

lemma ord_pow {b e k : ℕ} {p : ℕ} [Fact p.Prime] (he : 0 < e) (hk : k.Prime) (hke : ¬ k ∣ e)
    (hord : orderOf (b : ZMod p) = k) : orderOf ((b ^ e : ℕ) : ZMod p) = k := by
  push_cast
  rw [orderOf_pow' _ he.ne', hord]
  have : Nat.Coprime k e := (Nat.Prime.coprime_iff_not_dvd hk).mpr hke
  rw [this.gcd_eq_one, Nat.div_one]

lemma ord_pow_two {b e k : ℕ} {p : ℕ} [Fact p.Prime] (he : 0 < e) (hk : k.Prime) (hk5 : 5 ≤ k)
    (hke : ¬ k ∣ e) (hord : orderOf (b : ZMod p) = 2 * k) :
    (orderOf ((b ^ e : ℕ) : ZMod p) = k ∨ orderOf ((b ^ e : ℕ) : ZMod p) = 2 * k) ∧
      (Even e → orderOf ((b ^ e : ℕ) : ZMod p) = k) := by
  push_cast
  rw [orderOf_pow' _ he.ne', hord]
  have hcop : Nat.Coprime k e := (Nat.Prime.coprime_iff_not_dvd hk).mpr hke
  rcases Nat.even_or_odd e with hev | hodd
  · obtain ⟨e', rfl⟩ := hev
    have he' : ¬ k ∣ e' := fun h => hke (h.trans ⟨2, by ring⟩)
    have hc' : Nat.Coprime k e' := (Nat.Prime.coprime_iff_not_dvd hk).mpr he'
    have : Nat.gcd (2 * k) (e' + e') = 2 := by
      rw [← two_mul, Nat.gcd_mul_left, hc'.gcd_eq_one]
    rw [this]
    have h2 : 2 * k / 2 = k := by omega
    rw [h2]
    exact ⟨Or.inl rfl, fun _ => rfl⟩
  · have hc2 : Nat.Coprime 2 e := Nat.coprime_two_left.mpr hodd
    have : Nat.gcd (2 * k) e = 1 := (Nat.Coprime.mul_left hc2 hcop).gcd_eq_one
    rw [this, Nat.div_one]
    exact ⟨Or.inr rfl, fun h => absurd h (Nat.not_even_iff_odd.mpr hodd)⟩

lemma lt_of_mod_eq_one {p k : ℕ} (hp : 2 ≤ p) (hpk : p % k = 1) : k < p := by
  by_contra h
  push_neg at h
  rcases Nat.lt_or_ge p k with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hpk; omega
  · have : p = k := le_antisymm h h1
    subst this
    simp at hpk

lemma not_dvd_six_mul {b e k p : ℕ} [Fact p.Prime] (hp : p.Prime) (hk12 : 12 < k) (hpk : p % k = 1)
    (hord : orderOf (b : ZMod p) = k ∨ orderOf (b : ZMod p) = 2 * k) : ¬ p ∣ 6 * b ^ e := by
  intro hd
  have hpk' : k < p := lt_of_mod_eq_one hp.two_le hpk
  rcases (Nat.Prime.dvd_mul hp).mp hd with h6 | hbe
  · have := Nat.le_of_dvd (by norm_num) h6
    omega
  · have hb : p ∣ b := hp.dvd_of_dvd_pow hbe
    have : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hb
    rw [this, orderOf_zero] at hord
    omega

theorem lemma79Prime : Lemma79Prime := by
  intro b e a N hb he ha hb12
  subst ha
  set N' : ℕ := N + b + e + 12 with hN'
  by_cases hgood : (b % 12 ≠ 0 ∧ b % 12 ≠ 3 ∧ b % 12 ≠ 8 ∧ b % 12 ≠ 11)
  · -- s = 1
    obtain ⟨k, hk, hkN, hk5, hV⟩ := exists_k_V (b : ℤ) (by omega) N'
    obtain ⟨V, hVdef⟩ : ∃ V : ℕ, V = ∑ i ∈ Finset.range k, b ^ i := ⟨_, rfl⟩
    have hVz : (V : ℤ) = ∑ i ∈ Finset.range k, (b : ℤ) ^ i := by rw [hVdef]; push_cast; rfl
    have hV' : V % 12 = 5 ∨ V % 12 = 7 := by rw [← hVz] at hV; omega
    obtain ⟨p, hp, hpV, hp57⟩ := exists_prime_5_7 V hV'
    haveI : Fact p.Prime := ⟨hp⟩
    have hkb : ¬ k ∣ b - 1 := by
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    obtain ⟨hord, hpk⟩ := zplus_one hb hk hk5 hp hkb (hVdef ▸ hpV)
    have hke : ¬ k ∣ e := by
      intro h
      have := Nat.le_of_dvd he h
      omega
    refine ⟨k, p, hk, hp, by omega, hk5, hp57, hpk, ?_, Or.inl ?_, fun _ => ?_⟩
    · exact not_dvd_six_mul hp (by omega) hpk (Or.inl hord)
    · exact ord_pow he hk hke hord
    · exact ord_pow he hk hke hord
  · -- s = 2: -b is good
    have hgood2 : ((-(b : ℤ)) % 12 ≠ 0 ∧ (-(b : ℤ)) % 12 ≠ 3 ∧ (-(b : ℤ)) % 12 ≠ 8 ∧
        (-(b : ℤ)) % 12 ≠ 11) := by omega
    obtain ⟨k, hk, hkN, hk5, hV⟩ := exists_k_V (-(b : ℤ)) hgood2 N'
    set V : ℤ := ∑ i ∈ Finset.range k, (-(b : ℤ)) ^ i with hVdef
    have hkodd : Odd k := hk.odd_of_ne_two (by omega)
    have hVpos : 0 < V := by
      have h1 := geom_sum_mul (-(b : ℤ)) k
      rw [← hVdef, hkodd.neg_pow] at h1
      have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
      have h2 : (0 : ℤ) < (b : ℤ) ^ k := by positivity
      by_contra hneg
      push_neg at hneg
      nlinarith
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = V := ⟨V.toNat, Int.toNat_of_nonneg hVpos.le⟩
    have hn' : n % 12 = 5 ∨ n % 12 = 7 := by
      have : V % 12 = 5 ∨ V % 12 = 7 := hV
      rw [← hn] at this; omega
    obtain ⟨p, hp, hpn, hp57⟩ := exists_prime_5_7 n hn'
    haveI : Fact p.Prime := ⟨hp⟩
    have hkb : ¬ k ∣ b + 1 := by
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    have hpd : (p : ℤ) ∣ V := by rw [← hn]; exact_mod_cast hpn
    obtain ⟨hord, hpk2⟩ := zplus_two hb hk hk5 hp hkb hpd
    have hpk : p % k = 1 := by
      have hp2 : p = 2 * k * (p / (2 * k)) + 1 := by
        have := Nat.div_add_mod p (2 * k)
        omega
      rw [hp2, show 2 * k * (p / (2 * k)) = k * (2 * (p / (2 * k))) by ring, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hke : ¬ k ∣ e := by
      intro h
      have := Nat.le_of_dvd he h
      omega
    obtain ⟨hor, hev⟩ := ord_pow_two he hk hk5 hke hord
    refine ⟨k, p, hk, hp, by omega, hk5, hp57, hpk, ?_, hor, fun h => ?_⟩
    · exact not_dvd_six_mul hp (by omega) hpk (Or.inr hord)
    · rcases h with h | ⟨hev', _⟩
      · exfalso; omega
      · exact hev hev'

end PW2a
