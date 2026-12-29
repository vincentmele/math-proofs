/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.wright_question_4`, Prove2Me theorem 284b31c1-c8d8-5ea0-bfff-12c29b0ed794
  https://prove2.me/theorems/284b31c1-c8d8-5ea0-bfff-12c29b0ed794
Submission 79a8d9fd-eff5-43f3-aa9b-30e4d7992960 by vincentmele,
  submitted 2026-12-23 06:28 UTC, accepted 2026-12-23 08:05 UTC.
Statement by vincentmele, published 2026-12-22 20:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 08:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_wright_question_4`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_prescribed_factor
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186_one_le (T : ℝ) (e f : ℝ) (hef : e ≤ f) (hT : 1 ≤ T) : T ^ e ≤ T ^ f :=
  Real.rpow_le_rpow_of_exponent_le hT hef

private lemma p186_lich_lt : lichtmanExp < 3 / 10 := by
  have hs : (8 : ℝ) / 5 < Real.sqrt (Real.exp 1) := by
    apply Real.lt_sqrt_of_sq_lt
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  unfold lichtmanExp
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

private lemma p186_lich_pos : 0 < lichtmanExp := by
  unfold lichtmanExp; positivity

private lemma p186_odd_prime (n : ℕ) (h1 : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n) :
    ∃ p ∈ n.primeFactors, Odd p := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  set p := n.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime hn1
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hmne : m ≠ 1 := by
    rintro rfl
    apply hnp
    have : n = p := by rw [hm]; ring
    rw [this]; exact hpp
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
  set q := m.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime hmne
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hpq : p ≠ q := by
    intro h
    have h2 : p * p ∣ n := by
      rw [hm]; exact Nat.mul_dvd_mul_left p (h ▸ hqm)
    have := hsq p h2
    exact hpp.one_lt.ne' (Nat.isUnit_iff.mp this)
  have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, Nat.minFac_dvd n, hn0⟩
  have hqn : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, hqm.trans ⟨p, by rw [hm]; ring⟩, hn0⟩
  by_cases hp2 : p = 2
  · exact ⟨q, hqn, hqp.odd_of_ne_two (by omega)⟩
  · exact ⟨p, hpn, hpp.odd_of_ne_two hp2⟩

private lemma p186_dvd_iff (a b : ℤ) (n : ℕ) (hn : IsABCarmichael a b n) (p : ℕ) (hp : p ∈ n.primeFactors)
    (ℓ : ℕ) (hl : (ℓ : ℤ) ∣ (p : ℤ) - a) : ((ℓ : ℤ) ∣ b ↔ ℓ ∣ n) := by
  obtain ⟨_, _, _, _, hdiv⟩ := hn
  have h := hl.trans (hdiv p hp)
  rw [← Int.natCast_dvd_natCast]
  constructor
  · intro hb
    have := dvd_add h hb
    simpa using this
  · intro hn'
    have := dvd_sub hn' h
    simpa using this

private lemma p186_forced (a b : ℤ) (n : ℕ) (hn : IsABCarmichael a b n) :
    (∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → (ℓ : ℤ) ∣ b → ℓ ∣ n) ∧
    (∀ p ∈ n.primeFactors, Nat.Coprime n b.natAbs → Int.gcd ((p : ℤ) - a) b = 1) ∧
    (∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → ℓ ∣ n → (ℓ : ℤ) ∣ b) ∧
    (Odd a → (2 : ℤ) ∣ (n : ℤ) - b) ∧
    (Even a → Odd b → Odd n) ∧
    (Nat.Coprime n b.natAbs → (Even a ∨ Odd b) ∧ Odd n) := by
  have hn0 := hn
  obtain ⟨h1, hnp, hsq, hnb, hdiv⟩ := hn
  have hF1 : ∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → (ℓ : ℤ) ∣ b → ℓ ∣ n :=
    fun p hp ℓ _ hl hb => (p186_dvd_iff a b n hn0 p hp ℓ hl).mp hb
  have hF3 : ∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → ℓ ∣ n → (ℓ : ℤ) ∣ b :=
    fun p hp ℓ _ hl hb => (p186_dvd_iff a b n hn0 p hp ℓ hl).mpr hb
  have hF2 : ∀ p ∈ n.primeFactors, Nat.Coprime n b.natAbs → Int.gcd ((p : ℤ) - a) b = 1 := by
    intro p hp hcop
    by_contra hne
    obtain ⟨ℓ, hl, hld⟩ := Nat.exists_prime_and_dvd hne
    have h1' : (ℓ : ℤ) ∣ (p : ℤ) - a := (Int.natCast_dvd_natCast.mpr hld).trans (Int.gcd_dvd_left _ _)
    have h2' : (ℓ : ℤ) ∣ b := (Int.natCast_dvd_natCast.mpr hld).trans (Int.gcd_dvd_right _ _)
    have hln : ℓ ∣ n := hF1 p hp ℓ hl h1' h2'
    have hlb : ℓ ∣ b.natAbs := Int.natCast_dvd.mp h2'
    have := Nat.eq_one_of_dvd_coprimes hcop hln hlb
    exact hl.one_lt.ne' this
  obtain ⟨p, hp, hpodd⟩ := p186_odd_prime n h1 hnp hsq
  have hF4 : Odd a → (2 : ℤ) ∣ (n : ℤ) - b := by
    intro ha
    have h := hdiv p hp
    have hp' : (2 : ℤ) ∣ (p : ℤ) - a := by
      obtain ⟨k, hk⟩ := hpodd
      obtain ⟨j, hj⟩ := ha
      exact ⟨k - j, by push_cast [hk]; omega⟩
    exact hp'.trans h
  have hF5 : Even a → Odd b → Odd n := by
    intro ha hb
    by_contra hno
    have hne : Even n := Nat.not_odd_iff_even.mp hno
    have h2 : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hne, by omega⟩
    have h := hdiv 2 h2
    have h2a : (2 : ℤ) ∣ 2 - a := by
      obtain ⟨k, hk⟩ := ha
      exact ⟨1 - k, by omega⟩
    have h' := h2a.trans h
    obtain ⟨j, hj⟩ := hb
    obtain ⟨i, hi⟩ := hne
    obtain ⟨c, hc⟩ := h'
    push_cast at hc
    omega
  refine ⟨hF1, hF2, hF3, hF4, hF5, ?_⟩
  intro hcop
  have hodd : Odd n := by
    by_contra hno
    have hne : Even n := Nat.not_odd_iff_even.mp hno
    have h2n : 2 ∣ n := even_iff_two_dvd.mp hne
    rcases Int.even_or_odd b with hb | hb
    · have h2b : 2 ∣ b.natAbs := by
        have : (2 : ℤ) ∣ b := even_iff_two_dvd.mp hb
        exact Int.natCast_dvd.mp (by exact_mod_cast this)
      have := Nat.eq_one_of_dvd_coprimes hcop h2n h2b
      omega
    · rcases Int.even_or_odd a with ha | ha
      · exact hno (hF5 ha hb)
      · have h := hF4 ha
        obtain ⟨j, hj⟩ := hb
        obtain ⟨i, hi⟩ := hne
        obtain ⟨c, hc⟩ := h
        omega
  refine ⟨?_, hodd⟩
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hna, hnb'⟩ := hno
  have ha : Odd a := Int.not_even_iff_odd.mp hna
  have hb : Even b := Int.not_odd_iff_even.mp hnb'
  have h := hF4 ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨i, hi⟩ := hodd
  obtain ⟨c, hc⟩ := h
  omega



private theorem wright_question_4_part_ii : ∀ a : ℤ, a ≠ 0 → ∀ n : ℕ, IsABCarmichael a a n →
    Nat.Coprime n a.natAbs → ¬ Even n := by
  intro a _ n hn hcop he
  obtain ⟨_, _, _, _, _, hF6⟩ := p186_forced a a n hn
  exact (Nat.not_even_iff_odd.mpr (hF6 hcop).2) he


private theorem p186_wright_main :
    (GRHStatement → ∀ a : ℤ, a ≠ 0 → ∀ Q : ℕ, Q.Prime → Odd Q → ¬ (Q : ℤ) ∣ a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsABCarmichael a a n ∧ Nat.Coprime n a.natAbs ∧ Q ∣ n ∧
          (n : ℝ) ≤ T}.ncard : ℝ)) ∧
    (∀ a : ℤ, a ≠ 0 → ∀ n : ℕ, IsABCarmichael a a n → Nat.Coprime n a.natAbs → ¬ Even n) := by
  refine ⟨fun hGRH a ha Q hQ hQodd hQa ε hε => ?_, wright_question_4_part_ii⟩
  have hcop : Nat.Coprime Q a.natAbs :=
    (Nat.Prime.coprime_iff_not_dvd hQ).mpr (fun h => hQa (Int.natCast_dvd.mpr h))
  have hcopZ : IsCoprime (Q : ℤ) a := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    show Nat.gcd ((Q : ℤ).natAbs) a.natAbs = 1
    rw [Int.natAbs_natCast]
    exact hcop
  obtain ⟨u, v, huv⟩ := hcopZ
  have hg : ∀ ℓ ∈ Q.primeFactors, Int.gcd ((ℓ : ℤ) - a) (a * Q) = 1 := by
    intro ℓ hℓ
    rw [hQ.primeFactors, Finset.mem_singleton] at hℓ
    subst hℓ
    apply Int.isCoprime_iff_gcd_eq_one.mp
    apply IsCoprime.mul_right
    · exact ⟨u, v + u, by linear_combination huv⟩
    · exact ⟨-v, u + v, by linear_combination huv⟩
  exact (prescribed_factor a a ha ha (Int.even_or_odd a) Q hQ.pos hQ.squarefree).2.2 hGRH
    ⟨hQodd, hcop, hg⟩ ε hε

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_wright_question_4 :
    (ABCarmichael.GRHStatement → ∀ a : ℤ, a ≠ 0 → ∀ Q : ℕ, Q.Prime → Odd Q → ¬ (Q : ℤ) ∣ a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in Filter.atTop, T ^ (1 - ABCarmichael.beta0 - ε) ≤
        ({n : ℕ | ABCarmichael.IsABCarmichael a a n ∧ Nat.Coprime n a.natAbs ∧ Q ∣ n ∧
          (n : ℝ) ≤ T}.ncard : ℝ)) ∧
    (∀ a : ℤ, a ≠ 0 → ∀ n : ℕ, ABCarmichael.IsABCarmichael a a n → Nat.Coprime n a.natAbs →
      ¬ Even n) :=
  ABCarmichael.p186_wright_main
