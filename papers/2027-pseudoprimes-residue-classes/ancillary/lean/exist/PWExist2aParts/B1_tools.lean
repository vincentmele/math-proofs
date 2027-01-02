import Mathlib
import PWExist2aStatement
import PWExistStatement
import B0

namespace PW2a

/-! ### The local criterion for `a ^ n ≡ a (mod n)` (the paper, Lemma 2.1, the direction used) -/

lemma pseudo_of_local {a n : ℕ} (ha : 2 ≤ a) (hn : 2 ≤ n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n →
      (¬ p ∣ a → a ^ (n - 1) ≡ 1 [MOD p ^ n.factorization p]) ∧
      (p ∣ a → n.factorization p ≤ a.factorization p)) :
    a ^ n ≡ a [MOD n] := by
  have ha0 : a ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hle : a ≤ a ^ n := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : a < a ^ n := by
    calc a = a ^ 1 := (pow_one a).symm
      _ < a ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
  have hX : a ^ n - a ≠ 0 := by omega
  refine ((Nat.modEq_iff_dvd' hle).mpr ?_).symm
  refine (Nat.factorization_prime_le_iff_dvd hn0 hX).mp ?_
  intro p hp
  by_cases hpn : p ∣ n
  · obtain ⟨h1, h2⟩ := h p hp hpn
    rw [← hp.pow_dvd_iff_le_factorization hX]
    by_cases hpa : p ∣ a
    · have h3 : p ^ n.factorization p ∣ a :=
        (hp.pow_dvd_iff_le_factorization ha0).mpr (h2 hpa)
      have h4 : a ∣ a ^ n - a := by
        apply Nat.dvd_sub
        · exact dvd_pow_self a hn0
        · exact dvd_rfl
      exact h3.trans h4
    · have h3 := h1 hpa
      have h4 : p ^ n.factorization p ∣ a ^ (n - 1) - 1 := by
        have : 1 ≤ a ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
        exact (Nat.modEq_iff_dvd' this).mp h3.symm
      have h5 : a ^ n - a = a * (a ^ (n - 1) - 1) := by
        rw [Nat.mul_sub, mul_one, ← pow_succ']
        congr 2
        omega
      rw [h5]
      exact h4.mul_left a
  · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
    exact Nat.zero_le _

/-- `x ^ ω ≡ x ^ 2` when `ω ≡ 2 (mod φ n)` and `x` is prime to `n`. -/
lemma pow_modEq_of_modEq_totient {x n ω : ℕ} (hc : Nat.Coprime x n) (h : ω ≡ 2 [MOD Nat.totient n]) :
    x ^ ω ≡ x ^ 2 [MOD n] := by
  have key : ∀ k : ℕ, x ^ k ≡ x ^ (k % Nat.totient n) [MOD n] := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k (Nat.totient n), pow_add, pow_mul]
    have := (Nat.ModEq.pow_totient hc).pow (k / Nat.totient n)
    simpa using (Nat.ModEq.refl (x ^ (k % Nat.totient n))).mul this
  have h2 : ω % Nat.totient n = 2 % Nat.totient n := h
  calc x ^ ω ≡ x ^ (ω % Nat.totient n) [MOD n] := key ω
    _ = x ^ (2 % Nat.totient n) := by rw [h2]
    _ ≡ x ^ 2 [MOD n] := (key 2).symm

/-! ### Chinese remainder theorem and sign choices over `ℤ` -/

lemma int_crt {a b : ℕ} (h : Nat.Coprime a b) (x y : ℤ) :
    ∃ s : ℤ, s ≡ x [ZMOD a] ∧ s ≡ y [ZMOD b] := by
  obtain ⟨u, v, huv⟩ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  refine ⟨x * (v * b) + y * (u * a), ?_, ?_⟩
  · apply (Int.modEq_iff_dvd).mpr
    refine ⟨(x - y) * u, ?_⟩
    have : v * b = 1 - u * a := by linarith
    calc x - (x * (v * b) + y * (u * a)) = x - (x * (1 - u * a) + y * (u * a)) := by rw [this]
      _ = a * ((x - y) * u) := by ring
  · apply (Int.modEq_iff_dvd).mpr
    refine ⟨(y - x) * v, ?_⟩
    have : u * a = 1 - v * b := by linarith
    calc y - (x * (v * b) + y * (u * a)) = y - (x * (v * b) + y * (1 - v * b)) := by rw [this]
      _ = b * ((y - x) * v) := by ring

/-- For an odd modulus `L` and any `s₀`, there is `s` with `s² ≡ s₀² (mod L)` and `s ≢ 1` modulo every prime
divisor of `L` (at each prime power choose one of the two roots `±s₀`). -/
lemma sign_choice : ∀ L : ℕ, Odd L → ∀ s₀ : ℤ,
    ∃ s : ℤ, s ^ 2 ≡ s₀ ^ 2 [ZMOD L] ∧ ∀ p : ℕ, p.Prime → p ∣ L → ¬ (s ≡ 1 [ZMOD p]) := by
  intro L
  induction L using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd h (by decide)
  | one =>
    intro _ s₀
    exact ⟨s₀, Int.ModEq.refl _, fun p hp hd => absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)⟩
  | prime_pow p n hp hn =>
    intro hodd s₀
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
      rw [Nat.odd_iff] at hodd
      omega
    have hprime : ∀ q : ℕ, q.Prime → q ∣ p ^ n → q = p := fun q hq hd =>
      (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
    by_cases h1 : s₀ ≡ 1 [ZMOD p]
    · refine ⟨-s₀, by simp [neg_sq, Int.ModEq.refl], fun q hq hd h => ?_⟩
      have hqp := hprime q hq hd
      subst hqp
      have h2 : (-s₀) ≡ -1 [ZMOD q] := h1.neg
      have h3 : (1 : ℤ) ≡ -1 [ZMOD q] := h.symm.trans h2
      have h4 : (q : ℤ) ∣ 2 := by
        have := (Int.modEq_iff_dvd).mp h3
        simpa using this
      have h5 : q ∣ 2 := by exact_mod_cast h4
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h5)
    · refine ⟨s₀, Int.ModEq.refl _, fun q hq hd => ?_⟩
      have hqp := hprime q hq hd
      subst hqp
      exact h1
  | coprime a b ha hb hab iha ihb =>
    intro hodd s₀
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    obtain ⟨s1, hs1, hs1'⟩ := iha hoa s₀
    obtain ⟨s2, hs2, hs2'⟩ := ihb hob s₀
    obtain ⟨s, hsa, hsb⟩ := int_crt hab s1 s2
    refine ⟨s, ?_, fun p hp hd => ?_⟩
    · have h1 : s ^ 2 ≡ s₀ ^ 2 [ZMOD a] := (hsa.pow 2).trans hs1
      have h2 : s ^ 2 ≡ s₀ ^ 2 [ZMOD b] := (hsb.pow 2).trans hs2
      exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab)).mp ⟨h1, h2⟩
    · rcases (Nat.Prime.dvd_mul hp).mp hd with hpa | hpb
      · intro h
        apply hs1' p hp hpa
        exact (hsa.of_dvd (by exact_mod_cast hpa)).symm.trans h
      · intro h
        apply hs2' p hp hpb
        exact (hsb.of_dvd (by exact_mod_cast hpb)).symm.trans h

/-! ### `p - 1 ∣ λ(P)` for a prime `p ∣ P` -/

lemma carLam_dvd {P p : ℕ} (hp : p.Prime) (hpP : p ∣ P) (hP : P ≠ 0) :
    p - 1 ∣ PW.carmichaelLambda P := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero P := ⟨hP⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hpP g
  have h1 : orderOf g ∣ orderOf u := by
    rw [← hu]
    exact orderOf_map_dvd _ _
  unfold PW.carmichaelLambda
  rw [hg, hcard] at h1
  exact h1.trans (Monoid.order_dvd_exponent u)

end PW2a
