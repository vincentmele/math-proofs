/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_1_10_from_prop1`, Prove2Me theorem 4813a395-fc7b-5374-809f-87890ac6212a
  https://prove2.me/theorems/4813a395-fc7b-5374-809f-87890ac6212a
Submission 2053c7ed-76d5-4b21-9c4a-352f36bf37df by vincentmele,
  submitted 2026-12-29 20:15 UTC, accepted 2026-12-29 20:16 UTC.
Statement by vincentmele, published 2026-12-29 18:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 20:16 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_1_10_from_prop1`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_9_from_prop1

namespace P257E5
open LarsenShiftedCarmichael



private lemma carLam_eq {n : ℕ} (hn : n ≠ 0) : carLam n = ArithmeticFunction.carmichael n :=
  (ArithmeticFunction.carmichael_eq_exponent hn).symm

private lemma carLam_pos {n : ℕ} (hn : n ≠ 0) : 0 < carLam n := by
  have : NeZero n := ⟨hn⟩
  unfold carLam
  exact Monoid.exponent_pos.2 Monoid.ExponentExists.of_finite

private lemma carLam_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : carLam a ∣ carLam b := by
  have ha : a ≠ 0 := fun h0 => hb (by simpa [h0] using h)
  rw [carLam_eq ha, carLam_eq hb]; exact ArithmeticFunction.carmichael_dvd h

private lemma carLam_prime {p : ℕ} (hp : p.Prime) : carLam p = p - 1 := by
  rw [carLam_eq hp.ne_zero]
  by_cases h2 : p = 2
  · subst h2
    have := ArithmeticFunction.carmichael_two_pow_of_le_two_eq_totient (n := 1) (by norm_num)
    simpa [Nat.totient_prime Nat.prime_two] using this
  · have := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp h2
    simpa [Nat.totient_prime hp] using this

/-- For squarefree `M`, `λ(M) ∣ L` iff `p - 1 ∣ L` for every prime `p ∣ M`. -/
private lemma lam_dvd_iff {M : ℕ} (hM : Squarefree M) (L : ℕ) :
    carLam M ∣ L ↔ ∀ p ∈ M.primeFactors, p - 1 ∣ L := by
  have hM0 : M ≠ 0 := hM.ne_zero
  constructor
  · intro h p hp
    have hpM := Nat.dvd_of_mem_primeFactors hp
    have := carLam_dvd hpM hM0
    rw [carLam_prime (Nat.prime_of_mem_primeFactors hp)] at this
    exact this.trans h
  · intro h
    rw [carLam_eq hM0]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hM]
    rw [ArithmeticFunction.carmichael_finsetProd]
    · apply Finset.lcm_dvd
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      simp only [Function.comp]
      rw [← carLam_eq hpp.ne_zero, carLam_prime hpp]
      exact h p hp
    · intro x hx y hy hxy
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hx)
        (Nat.prime_of_mem_primeFactors hy)).2 hxy

private lemma abc_kor {n : ℕ} (h : ABCarmichael.IsABCarmichael 1 1 n) :
    ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1 := by
  intro p hp
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hn : 1 ≤ n := h.1.le
  have h1 := h.2.2.2.2 p hp
  have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have e2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [← e1, ← e2] at h1
  exact_mod_cast h1

private lemma abc_lam {n : ℕ} (h : ABCarmichael.IsABCarmichael 1 1 n) : carLam n ∣ n - 1 :=
  (lam_dvd_iff h.2.2.1 _).2 (abc_kor h)

private lemma abc_odd {n : ℕ} (h : ABCarmichael.IsABCarmichael 1 1 n) : Odd n := by
  by_contra hev
  have h2 : 2 ∣ n := by
    rcases Nat.even_or_odd n with he | ho
    · exact even_iff_two_dvd.1 he
    · exact absurd ho hev
  have hn1 : 1 < n := h.1
  have hnp : ¬ n.Prime := h.2.1
  have hsq : Squarefree n := h.2.2.1
  have hn4 : 4 ≤ n := by
    rcases h2 with ⟨k, hk⟩
    have : k ≠ 1 := by
      rintro rfl
      exact hnp (by rw [hk]; exact Nat.prime_two)
    omega
  obtain ⟨k, hk⟩ := h2
  have hk2 : 2 ≤ k := by omega
  set q := k.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqk : q ∣ k := Nat.minFac_dvd k
  have hqn : q ∣ n := by rw [hk]; exact Dvd.dvd.mul_left hqk 2
  have hq2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hqk
    obtain ⟨j, hj⟩ := hqk
    have : 2 * 2 ∣ n := ⟨j, by rw [hk, hj]; ring⟩
    have := hsq 2 this
    exact absurd this (by norm_num)
  have hmem : q ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]; exact ⟨hqp, hqn, by omega⟩
  have h3 := abc_kor h q hmem
  have hodd := hqp.odd_of_ne_two hq2
  have h4 : 2 ∣ q - 1 := by
    obtain ⟨j, hj⟩ := hodd
    exact ⟨j, by omega⟩
  have h5 := h4.trans h3
  omega

private lemma abc_cop {n : ℕ} (h : ABCarmichael.IsABCarmichael 1 1 n) : Nat.Coprime n (Nat.totient n) := by
  have hsq : Squarefree n := h.2.2.1
  have hn0 : n ≠ 0 := by have := h.1; omega
  have hform := Nat.totient_mul_prod_primeFactors n
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hform
  have htot : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    have : n * Nat.totient n = n * ∏ p ∈ n.primeFactors, (p - 1) := by
      rw [mul_comm]; exact hform
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn0) this
  apply Nat.coprime_of_dvd
  intro p hp hpn hpt
  rw [htot] at hpt
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpt
  have h1 := hpq.trans (abc_kor h q hq)
  have h2 : p ∣ n - (n - 1) := Nat.dvd_sub hpn h1
  have : n - (n - 1) = 1 := by have := h.1; omega
  rw [this] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)




private lemma gcd_congr {a b : ℤ} {m : ℕ} (h : a ≡ b [ZMOD m]) : Int.gcd a m = Int.gcd b m := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h
  have hb : b = a + m * c := by linarith
  have ha : a = b + m * (-c) := by linarith
  apply Nat.dvd_antisymm
  · have h1 : ((Int.gcd a m : ℕ) : ℤ) ∣ b := by
      rw [hb]
      exact dvd_add (Int.gcd_dvd_left a m) (dvd_mul_of_dvd_left (Int.gcd_dvd_right a m) c)
    exact_mod_cast Int.dvd_gcd h1 (Int.gcd_dvd_right a m)
  · have h1 : ((Int.gcd b m : ℕ) : ℤ) ∣ a := by
      rw [ha]
      exact dvd_add (Int.gcd_dvd_left b m) (dvd_mul_of_dvd_left (Int.gcd_dvd_right b m) (-c))
    exact_mod_cast Int.dvd_gcd h1 (Int.gcd_dvd_right b m)

private lemma wit_of_carm {m : ℕ} (hm : 0 < m) (r : ℤ) (n₁ : ℕ) (hn : ABCarmichael.IsABCarmichael 1 1 n₁)
    (hcong : (n₁ : ℤ) ≡ r [ZMOD m]) : OddOrderWitness r m n₁ := by
  have hn1 : 1 < n₁ := hn.1
  have hgcd : Nat.gcd n₁ m = Int.gcd r m := by
    rw [← gcd_congr hcong]; exact (Int.gcd_natCast_natCast n₁ m).symm
  refine ⟨⟨by omega, abc_odd hn, hn.2.2.1, abc_cop hn, hgcd⟩, 1, ⟨?_, ?_⟩, ?_⟩
  · have h1 := abc_lam hn
    have h2 : ((carLam n₁ : ℕ) : ℤ) ∣ (n₁ : ℤ) - 1 := by
      have := Int.natCast_dvd_natCast.2 h1
      have e : ((n₁ - 1 : ℕ) : ℤ) = (n₁ : ℤ) - 1 := by omega
      rwa [e] at this
    rw [one_mul]
    exact Int.modEq_iff_dvd.2 (dvd_sub_comm.1 h2)
  · have hgm : Int.gcd r m ∣ m := by rw [← hgcd]; exact Nat.gcd_dvd_right n₁ m
    have hgn : Int.gcd r m ∣ n₁ := by rw [← hgcd]; exact Nat.gcd_dvd_left n₁ m
    have hgpos : 0 < Int.gcd r m := Nat.pos_of_dvd_of_pos hgm hm
    have hgr : ((Int.gcd r m : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left r m
    obtain ⟨M', hM'⟩ := hgn
    obtain ⟨m', hm'⟩ := hgm
    obtain ⟨r', hr'⟩ := hgr
    set g := Int.gcd r m with hg
    have e1 : n₁ / g = M' := by rw [hM']; exact Nat.mul_div_cancel_left _ hgpos
    have e2 : m / g = m' := by rw [hm']; exact Nat.mul_div_cancel_left _ hgpos
    have e3 : r / (g : ℤ) = r' := by
      rw [hr']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')
    rw [e1, e2, e3, one_mul]
    have hd := Int.modEq_iff_dvd.1 hcong
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have e4 : (m : ℤ) = (g : ℤ) * (m' : ℤ) := by exact_mod_cast hm'
    have e6 : (n₁ : ℤ) = (g : ℤ) * (M' : ℤ) := by exact_mod_cast hM'
    have e5 : r - (n₁ : ℤ) = (g : ℤ) * (r' - M') := by linear_combination hr' - e6
    rw [e4, e5] at hd
    exact Int.modEq_iff_dvd.2 ((mul_dvd_mul_iff_left hg0).1 hd)
  · simp

private lemma count_mono (m : ℕ) (r : ℤ) (M : ℕ) (x : ℝ) :
    ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard) ≤
      carmichaelCountAP r m x := by
  unfold carmichaelCountAP
  apply Set.ncard_le_ncard
  · intro n hn; exact ⟨hn.1, hn.2.1, hn.2.2.2⟩
  · refine (Set.finite_Iic ⌊x⌋₊).subset ?_
    intro n hn
    exact Nat.le_floor hn.2.2



end P257E5

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_1_10_from_prop1 (h15 : Prop1Holds (1 / 108)) :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ), (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael 1 1 n₁ ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP r m x : ℝ)) ∧
    (∀ (d n₁ : ℕ), 0 < d → ABCarmichael.IsABCarmichael 1 1 n₁ → d ∣ n₁ →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP 0 d x : ℝ)) := by
  have key : ∀ (m : ℕ), 0 < m → ∀ (r : ℤ), (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael 1 1 n₁ ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP r m x : ℝ) := by
    intro m hm r ⟨n₁, hn, hcong⟩ ε hε
    obtain ⟨x₀, hx₀⟩ := (lemma_9_9_from_prop1 m hm r n₁).1 h15
      (P257E5.wit_of_carm hm r n₁ hn hcong) ε hε
    refine ⟨x₀, fun x hx => (hx₀ x hx).trans_le ?_⟩
    exact_mod_cast P257E5.count_mono m r n₁ x
  refine ⟨key, fun d n₁ hd hn hdn ε hε => ?_⟩
  exact key d hd 0 ⟨n₁, hn, Int.modEq_zero_iff_dvd.2 (by exact_mod_cast hdn)⟩ ε hε
