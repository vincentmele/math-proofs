/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.s_number_properties`, Prove2Me theorem a222efb7-9a73-5177-8adf-3d9b7b1d29c2
  https://prove2.me/theorems/a222efb7-9a73-5177-8adf-3d9b7b1d29c2
Submission 99451a6c-6a03-479c-975e-58e7977c33e6 by vincentmele,
  submitted 2026-12-24 20:08 UTC, accepted 2026-12-24 20:09 UTC.
Statement by vincentmele, published 2026-12-24 16:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 20:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_s_number_properties`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Theorems.Thm_ShuniaWilliams_howe_criterion_order_two
import Theorems.Thm_WilliamsVariants_williams_basic

private lemma sn_exists_prime_ne {n : ℕ} (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime) (q : ℕ) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p ≠ q := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨m, rfl⟩ := hpn
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hnp (by simpa using hp)
    obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
    refine ⟨r, hr, Dvd.dvd.mul_left hrm _, ?_⟩
    rintro rfl
    exact hr.not_isUnit (hsq r (Nat.mul_dvd_mul_left r hrm))
  · exact ⟨p, hp, hpn, hpq⟩

private lemma sn_sqsub (p : ℕ) (hp : 1 ≤ p) : p ^ 2 - 1 = (p - 1) * (p + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have : (q + 1) ^ 2 = q * (q + 1 + 1) + 1 := by ring
  simp only [Nat.add_sub_cancel]
  omega

private lemma sn_fermat (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) (h : p - 1 ∣ n - 1) (a : ℤ) :
    (p : ℤ) ∣ a ^ n - a := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  generalize (a : ZMod p) = x
  obtain ⟨k, hk⟩ := h
  have hnk : n = 1 + (p - 1) * k := by omega
  by_cases hx : x = 0
  · rw [hx]; exact zero_pow (by omega)
  · rw [hnk, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]; simp

private lemma sn_korselt {n : ℕ} (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hd : ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1) : ShuniaWilliams.IsCarmichael n := by
  refine ⟨h1, hnp, fun a => ?_⟩
  have hprod : (∏ p ∈ n.primeFactors, p) = n := Nat.prod_primeFactors_of_squarefree hsq
  have : ((∏ p ∈ n.primeFactors, p : ℕ) : ℤ) ∣ a ^ n - a := by
    push_cast
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro p hp q hq hpq
      exact Nat.isCoprime_iff_coprime.mpr
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
    · intro p hp
      exact sn_fermat p (Nat.prime_of_mem_primeFactors hp) n (by omega) (hd p hp) a
  rwa [hprod] at this

private lemma sn_dvd_sq (p : ℕ) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) : p ^ r - 1 ∣ p ^ 2 - 1 := by
  interval_cases r
  · rw [pow_one]; exact Nat.sub_one_dvd_pow_sub_one p 2
  · exact dvd_refl _

/-- exact power of two dividing a nonzero integer -/
private lemma sn_exact_val (D : ℤ) (hD : D ≠ 0) : ∃ f : ℕ, (2 : ℤ) ^ f ∣ D ∧ ¬ (2 : ℤ) ^ (f + 1) ∣ D := by
  refine ⟨padicValInt 2 D, ?_, ?_⟩
  · exact_mod_cast padicValInt_dvd (p := 2) D
  · intro h
    have := (padicValInt_dvd_iff (p := 2) (padicValInt 2 D + 1) D).mp (by exact_mod_cast h)
    omega

/-- the level of a prime factor equals the level of `n` -/
private lemma sn_level {s P N : ℤ} (hs : s = 1 ∨ s = -1) (f : ℕ) (hNf : (2 : ℤ) ^ f ∣ N - s)
    (hNf' : ¬ (2 : ℤ) ^ (f + 1) ∣ N - s) (hPs : P - s ≠ 0) (hPodd : P % 2 = 1)
    (hdiv : P ^ 2 - 1 ∣ N - P) :
    (2 : ℤ) ^ (f + 1) ∣ (P - s - 2 ^ f) ∧ (2 : ℤ) ^ (f + 1) ∣ N - P := by
  obtain ⟨e, he, he'⟩ := sn_exact_val (P - s) hPs
  obtain ⟨u, hu⟩ := he
  obtain ⟨w, hw⟩ : ∃ w, P + s = 2 * w := ⟨(P + s) / 2, by rcases hs with rfl | rfl <;> omega⟩
  have hP2 : P ^ 2 - 1 = 2 ^ (e + 1) * (u * w) := by
    have : P ^ 2 - 1 = (P - s) * (P + s) := by rcases hs with rfl | rfl <;> ring
    rw [this, hu, hw]; ring
  have h2 : (2 : ℤ) ^ (e + 1) ∣ N - P := by
    refine dvd_trans ⟨u * w, hP2⟩ hdiv
  have h3 : (2 : ℤ) ^ e ∣ N - s := by
    have : N - s = (N - P) + (P - s) := by ring
    rw [this]
    exact dvd_add (dvd_trans (pow_dvd_pow 2 (Nat.le_succ e)) h2) ⟨u, hu⟩
  have h4 : ¬ (2 : ℤ) ^ (e + 1) ∣ N - s := by
    intro h
    apply he'
    have : P - s = (N - s) - (N - P) := by ring
    rw [this]
    exact dvd_sub h h2
  have hef : e = f := by
    rcases lt_trichotomy e f with h | h | h
    · exact absurd (dvd_trans (pow_dvd_pow 2 h) hNf) h4
    · exact h
    · exact absurd (dvd_trans (pow_dvd_pow 2 h) h3) hNf'
  subst hef
  refine ⟨?_, h2⟩
  have hu_odd : u % 2 = 1 := by
    by_contra hh
    apply he'
    obtain ⟨v, hv⟩ : ∃ v, u = 2 * v := ⟨u / 2, by omega⟩
    exact ⟨v, by rw [hu, hv]; ring⟩
  obtain ⟨v, hv⟩ : ∃ v, u = 2 * v + 1 := ⟨u / 2, by omega⟩
  exact ⟨v, by rw [show P - s - 2 ^ e = (P - s) - 2 ^ e by ring, hu, hv]; ring⟩

/-- the final parity argument in `ZMod (2 ^ (f + 1))` -/
private lemma sn_main (s : ℤ) (hs : s = 1 ∨ s = -1) (g : ℕ) (ω : ℕ) (t : ℤ) (ht : t = s + 2 ^ (g + 2))
    (hT : (t : ZMod (2 ^ (g + 3))) = (t : ZMod (2 ^ (g + 3))) ^ ω) : Odd ω := by
  by_contra hodd
  obtain ⟨k, hk⟩ : ∃ k, ω = 2 * k := by
    rcases Nat.even_or_odd' ω with ⟨k, h | h⟩
    · exact ⟨k, h⟩
    · exact absurd ⟨k, h⟩ hodd
  have hsq : ((2 ^ (g + 3) : ℕ) : ℤ) ∣ t ^ 2 - 1 := by
    have : t ^ 2 - 1 = 2 ^ (g + 3) * (s + 2 ^ (g + 1)) := by
      rw [ht]; rcases hs with rfl | rfl <;> ring
    push_cast
    exact ⟨_, this⟩
  have hsq' : (t : ZMod (2 ^ (g + 3))) ^ 2 = 1 := by
    have : ((t ^ 2 - 1 : ℤ) : ZMod (2 ^ (g + 3))) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hsq
    push_cast at this
    exact sub_eq_zero.mp this
  have h1 : (t : ZMod (2 ^ (g + 3))) = 1 := by
    rw [hT, hk, pow_mul, hsq', one_pow]
  have h2 : ((t - 1 : ℤ) : ZMod (2 ^ (g + 3))) = 0 := by
    push_cast; rw [h1]; simp
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  push_cast at h2
  have hy : (2 : ℤ) ^ (g + 2) = 4 * 2 ^ g := by ring
  have hM : (2 : ℤ) ^ (g + 3) = 8 * 2 ^ g := by ring
  have hpos : (0 : ℤ) < 2 ^ g := by positivity
  rcases hs with rfl | rfl
  · have : t - 1 = 4 * 2 ^ g := by rw [ht, hy]; ring
    rw [this, hM] at h2
    have := Int.le_of_dvd (by positivity) h2
    omega
  · have : t - 1 = 4 * 2 ^ g - 2 := by rw [ht, hy]; ring
    rw [this, hM] at h2
    obtain ⟨c, hc⟩ := h2
    have hc' : 4 * 2 ^ g - 2 = 8 * (2 ^ g * c) := by rw [hc]; ring
    generalize 2 ^ g * c = z at hc'
    omega

open WilliamsVariants in
theorem _root_.P2MRelease.sol_WilliamsVariants_s_number_properties (n : ℕ) (hn : IsSNumber n) :
    ShuniaWilliams.IsWilliamsNumber n ∧ ShuniaWilliams.IsCarmichael n ∧
    ShuniaWilliams.IsCarmichaelOfOrder 2 n ∧ Odd n.primeFactors.card ∧ IsQTwo n := by
  obtain ⟨hsq, h1, hnp, hd⟩ := hn
  have hn0 : n ≠ 0 := by omega
  have hmem : ∀ p, p.Prime → p ∣ n → p ∈ n.primeFactors := fun p hp hpn => by
    simp [Nat.mem_primeFactors, hp, hpn, hn0]
  have hdp : ∀ p ∈ n.primeFactors, p ≤ n := fun p hp => Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
  -- cofactor divisibilities
  have hd1 : ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1 := by
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have h := dvd_trans (show p - 1 ∣ p ^ 2 - 1 by
      rw [sn_sqsub p hp1]; exact Dvd.intro _ rfl) (hd p hp)
    have h' : p - 1 ∣ (n - p) + (p - 1) := dvd_add h (dvd_refl _)
    have e : (n - p) + (p - 1) = n - 1 := by have := hdp p hp; omega
    rwa [e] at h'
  have hd2 : ∀ p ∈ n.primeFactors, p + 1 ∣ n + 1 := by
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have h := dvd_trans (show p + 1 ∣ p ^ 2 - 1 by
      rw [sn_sqsub p hp1]; exact Dvd.intro_left _ rfl) (hd p hp)
    have h' : p + 1 ∣ (n - p) + (p + 1) := dvd_add h (dvd_refl _)
    have e : (n - p) + (p + 1) = n + 1 := by have := hdp p hp; omega
    rwa [e] at h'
  -- n is odd
  have hnodd : n % 2 = 1 := by
    by_contra hev
    obtain ⟨q, hq, hqn, hq2⟩ := sn_exists_prime_ne hsq h1 hnp 2
    have hqo : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h | h
      · exact absurd h hq2
      · exact h
    have h := hd1 q (hmem q hq hqn)
    have h3 : 2 ∣ n - 1 := dvd_trans (show 2 ∣ q - 1 by omega) h
    omega
  have hW : ShuniaWilliams.IsWilliamsNumber n :=
    ⟨Nat.odd_iff.mpr hnodd, hsq, h1, hnp, fun p hp => ⟨hd1 p hp, hd2 p hp⟩⟩
  have hcar := sn_korselt hsq h1 hnp hd1
  have hO2 : ShuniaWilliams.IsCarmichaelOfOrder 2 n := by
    refine (ShuniaWilliams.howe_criterion_order_two n h1 hnp).mpr ⟨hsq, fun p hp r hr1 hr2 => ⟨1, ?_⟩⟩
    have hdr : p ^ r - 1 ∣ n - p := dvd_trans (sn_dvd_sq p r hr1 hr2) (hd p hp)
    have : p ≡ n [MOD p ^ r - 1] := (Nat.modEq_iff_dvd' (hdp p hp)).mpr hdr
    rw [pow_one]; exact this.symm
  have hQ : IsQTwo n := by
    refine ⟨hsq, h1, hnp, fun p hp => ?_⟩
    obtain ⟨c, hc⟩ := hd p hp
    obtain ⟨m, hm⟩ : ∃ m, p ^ 2 = m + 1 := ⟨p ^ 2 - 1, by
      have := Nat.one_le_pow 2 p (Nat.prime_of_mem_primeFactors hp).pos; omega⟩
    have hmm : p ^ 2 - 1 = m := by omega
    rw [hmm] at hc
    have hnc : n = p + m * c := by have := hdp p hp; omega
    have : n ^ 2 = m * (1 + 2 * p * c + m * c ^ 2) + 1 := by
      rw [hnc]
      have e : (p + m * c) ^ 2 = p ^ 2 + 2 * p * (m * c) + (m * c) ^ 2 := by ring
      rw [e, hm]; ring
    rw [hmm]
    exact ⟨1 + 2 * p * c + m * c ^ 2, by omega⟩
  refine ⟨hW, hcar, hO2, ?_, hQ⟩
  -- the number of prime factors is odd
  obtain ⟨hn3, hpf⟩ := (williams_basic n).2 hW
  -- s = ±1 with n ≡ s mod 4
  obtain ⟨s, hs, hns⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (n : ℤ) % 4 = s % 4 := by
    by_cases h : n % 4 = 1
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  have h4 : (2 : ℤ) ^ 2 ∣ (n : ℤ) - s := by norm_num; omega
  have hD : (n : ℤ) - s ≠ 0 := by rcases hs with rfl | rfl <;> omega
  obtain ⟨f, hNf, hNf'⟩ := sn_exact_val _ hD
  have hf2 : 2 ≤ f := by
    by_contra hh
    exact hNf' (dvd_trans (pow_dvd_pow 2 (by omega : f + 1 ≤ 2)) h4)
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  -- every prime factor is congruent to s + 2^f modulo 2^(f+1)
  have hlev : ∀ p ∈ n.primeFactors,
      (2 : ℤ) ^ (g + 2 + 1) ∣ ((p : ℤ) - s - 2 ^ (g + 2)) ∧ (2 : ℤ) ^ (g + 2 + 1) ∣ (n : ℤ) - p := by
    intro p hp
    obtain ⟨h5, h12⟩ := hpf p hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
    have e1 : (((p ^ 2 - 1 : ℕ)) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub hp1]; push_cast; ring
    have e2 : (((n - p : ℕ)) : ℤ) = (n : ℤ) - p := by have := hdp p hp; omega
    have hdiv : (p : ℤ) ^ 2 - 1 ∣ (n : ℤ) - p := by
      rw [← e1, ← e2]; exact Int.natCast_dvd_natCast.mpr (hd p hp)
    have hpodd : (p : ℤ) % 2 = 1 := by
      have : p % 2 = 1 := by
        rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd with h | h
        · omega
        · exact h
      omega
    exact sn_level hs (g + 2) hNf hNf' (by rcases hs with rfl | rfl <;> omega) hpodd hdiv
  -- reduce modulo 2^(f+1)
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = s + 2 ^ (g + 2) := ⟨_, rfl⟩
  have hcastp : ∀ p ∈ n.primeFactors, (p : ZMod (2 ^ (g + 3))) = (t : ZMod (2 ^ (g + 3))) := by
    intro p hp
    obtain ⟨hA, _⟩ := hlev p hp
    have h : (t : ZMod (2 ^ (g + 3))) = ((p : ℤ) : ZMod (2 ^ (g + 3))) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      push_cast
      have : (p : ℤ) - t = (p : ℤ) - s - 2 ^ (g + 2) := by rw [ht]; ring
      rw [this]; exact hA
    rw [Int.cast_natCast] at h
    exact h.symm
  have hcastn : (n : ZMod (2 ^ (g + 3))) = (t : ZMod (2 ^ (g + 3))) := by
    obtain ⟨p, hp, hpn, _⟩ := sn_exists_prime_ne hsq h1 hnp 0
    have hpm := hmem p hp hpn
    obtain ⟨hA, hB⟩ := hlev p hpm
    have h : (t : ZMod (2 ^ (g + 3))) = ((n : ℤ) : ZMod (2 ^ (g + 3))) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      push_cast
      have : (n : ℤ) - t = ((n : ℤ) - p) + ((p : ℤ) - s - 2 ^ (g + 2)) := by rw [ht]; ring
      rw [this]; exact dvd_add hB hA
    rw [Int.cast_natCast] at h
    exact h.symm
  have hprod : (t : ZMod (2 ^ (g + 3))) = (t : ZMod (2 ^ (g + 3))) ^ n.primeFactors.card := by
    conv_lhs => rw [← hcastn, ← Nat.prod_primeFactors_of_squarefree hsq]
    rw [Nat.cast_prod, Finset.prod_congr rfl hcastp, Finset.prod_const]
  exact sn_main s hs g _ t ht hprod
