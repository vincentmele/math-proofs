/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_divisors`, Prove2Me theorem cceada12-b5f4-5947-9582-8defce9a4da2
  https://prove2.me/theorems/cceada12-b5f4-5947-9582-8defce9a4da2
Submission 612758a0-6c6a-4531-b292-a86eb73b7a3b by vincentmele,
  submitted 2026-12-30 02:33 UTC, accepted 2026-12-30 02:35 UTC.
Statement by vincentmele, published 2026-12-30 02:14 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:35 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_divisors`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# The divisor sets `𝒟 = {d ∣ ∏_{q ∈ Q} q : ω(d) = w}` for primes `q ∈ [√y, y]`

Every `d ∈ 𝒟` is the product of `w` distinct primes of `Q`; so `d ≤ y^w`, `d` is odd and prime to `q₀` (all primes
exceed `√y`), `φ(d)/d ≥ (1 − 1/√y)^w ≥ 1 − w/√y ≥ 1/2`, and `∏_{p ∣ dd'} (1 + 6/p) ≤ (1 + 6/√y)^{2w} ≤ e^{12w/√y} ≤ 3`
when `w ≤ y^{1/4}` and `y` is large. The `w`-subsets of `Q` give `|𝒟| ≥ C(|Q|, w) ≥ C(2w, w) ≥ 2^w`.
-/

namespace P246uDivisors

open Finset

private lemma pf_sub (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (d : ℕ) (hd : d ∣ ∏ q ∈ Q, q) : d.primeFactors ⊆ Q := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h1 : p ∣ ∏ q ∈ Q, q := (Nat.dvd_of_mem_primeFactors hp).trans hd
  rw [Prime.dvd_finsetProd_iff hpp.prime] at h1
  obtain ⟨q, hq, hpq⟩ := h1
  rwa [(Nat.prime_dvd_prime_iff_eq hpp (hQ q hq)).1 hpq]

private lemma sqf (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (d : ℕ) (hd : d ∣ ∏ q ∈ Q, q) : Squarefree d := by
  have hsq : Squarefree (∏ q ∈ Q, q) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      fun q hq => (hQ q hq).squarefree
    simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hQ p hp) (hQ q hq)).mpr hpq
  exact hsq.squarefree_of_dvd hd

private lemma prod_eq (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (d : ℕ) (hd : d ∣ ∏ q ∈ Q, q) :
    ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree (sqf Q hQ d hd)

private lemma choose_ge (n w : ℕ) (hw : 1 ≤ w) (hn : 2 * w ≤ n) : 2 ^ w ≤ n.choose w := by
  have h1 : (2 * w).choose w ≤ n.choose w := Nat.choose_le_choose w hn
  have h2 := Nat.four_pow_le_two_mul_self_mul_centralBinom w (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose] at h2
  have h3 : 2 * w ≤ 2 ^ w := by
    clear h1 h2 hn hw
    induction w with
    | zero => simp
    | succ n ih =>
      rcases n with _ | m
      · norm_num
      · have h2m : 1 < 2 ^ (m + 1) := Nat.one_lt_two_pow (by omega)
        rw [pow_succ]; omega
  have h5 : 4 ^ w = 2 ^ w * 2 ^ w := by rw [show 4 = 2 * 2 by rfl, mul_pow]
  have h6 : 2 ^ w * 2 ^ w ≤ 2 ^ w * (2 * w).choose w := by
    rw [h5] at h2
    calc 2 ^ w * 2 ^ w ≤ 2 * w * (2 * w).choose w := h2
      _ ≤ 2 ^ w * (2 * w).choose w := Nat.mul_le_mul_right _ h3
  have h7 : 2 ^ w ≤ (2 * w).choose w := Nat.le_of_mul_le_mul_left h6 (by positivity)
  exact h7.trans h1

end P246uDivisors

open P246uDivisors Finset in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_divisors (q₀ : ℕ) (hq₀ : 0 < q₀) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (Q : Finset ℕ),
      (∀ q ∈ Q, q.Prime ∧ Real.sqrt y ≤ q ∧ (q : ℝ) ≤ y) → 1 ≤ w → (w : ℝ) ≤ y ^ ((1 : ℝ) / 4) →
      2 * w < Q.card →
      (2 : ℝ) ^ w ≤ (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).card : ℝ) ∧
      ∀ d ∈ (Nat.divisors (∏ q ∈ Q, q)).filter (fun d => d.primeFactors.card = w),
        Odd d ∧ (d : ℝ) ≤ y ^ w ∧ d ≤ 2 * Nat.totient d ∧ Nat.Coprime d q₀ ∧ d.primeFactors ⊆ Q ∧
        ∀ d' ∈ (Nat.divisors (∏ q ∈ Q, q)).filter (fun d => d.primeFactors.card = w),
          ∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ)) ≤ 3 := by
  refine ⟨max (12 ^ 4 + 1) (((q₀ : ℝ) + 3) ^ 2), fun y hy w Q hQ hw1 hwy hQc => ?_⟩
  have hy1 : 12 ^ 4 + 1 ≤ y := le_trans (le_max_left _ _) hy
  have hy2 : ((q₀ : ℝ) + 3) ^ 2 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := by linarith
  set s := y ^ ((1 : ℝ) / 4) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hy0 _
  have hsqrt : Real.sqrt y = s * s := by
    rw [Real.sqrt_eq_rpow, hs, ← Real.rpow_add hy0]; norm_num
  have hs12 : 12 ≤ s := by
    have h := Real.rpow_le_rpow (by norm_num) hy1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have e : ((12 : ℝ) ^ 4 + 1) ^ ((1 : ℝ) / 4) ≥ ((12 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have e2 : ((12 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 12 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hs]; linarith
  have hsq_q : (q₀ : ℝ) + 3 ≤ Real.sqrt y := by
    rw [show (q₀ : ℝ) + 3 = Real.sqrt (((q₀ : ℝ) + 3) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hy2
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
  have hQbig : ∀ q ∈ Q, (q₀ : ℝ) + 3 ≤ q := fun q hq => le_trans hsq_q (hQ q hq).2.1
  have hQs : ∀ q ∈ Q, s * s ≤ (q : ℝ) := fun q hq => hsqrt ▸ (hQ q hq).2.1
  refine ⟨?_, ?_⟩
  · -- `|𝒟| ≥ C(|Q|, w) ≥ 2^w`
    have hmaps : ∀ S ∈ Q.powersetCard w, (∏ q ∈ S, q) ∈
        (Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Finset.prod_dvd_prod_of_subset _ _ _ hS.1, ?_⟩, ?_⟩
      · exact (Finset.prod_pos fun q hq => (hQp q hq).pos).ne'
      · rw [Nat.primeFactors_prod (fun q hq => hQp q (hS.1 hq)), hS.2]
    have hinj : Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) (Q.powersetCard w : Set (Finset ℕ)) := by
      intro S hS S' hS' he
      simp only at he
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hS'
      have h1 := Nat.primeFactors_prod (fun q hq => hQp q (hS.1 hq))
      have h2 := Nat.primeFactors_prod (fun q hq => hQp q (hS'.1 hq))
      rw [← h1, ← h2, he]
    have h1 := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Finset.card_powersetCard] at h1
    have h2 := choose_ge Q.card w hw1 (by omega)
    exact_mod_cast h2.trans h1
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, _⟩, hcard⟩ := hd
    have hpf := pf_sub Q hQp d hdvd
    have hprod := prod_eq Q hQp d hdvd
    have hpbig : ∀ p ∈ d.primeFactors, s * s ≤ (p : ℝ) := fun p hp => hQs p (hpf hp)
    have hd0 : d ≠ 0 := by rintro rfl; simp at hdvd; exact (Finset.prod_pos fun q hq => (hQp q hq).pos).ne' hdvd
    refine ⟨?_, ?_, ?_, ?_, hpf, ?_⟩
    · -- odd
      rw [Nat.odd_iff]
      by_contra h
      have h2 : 2 ∣ d := by omega
      have : 2 ∈ d.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, hd0⟩
      have h2' := hpbig 2 this
      have h144 : (144 : ℝ) ≤ s * s := by nlinarith [hs12]
      push_cast at h2'
      linarith
    · -- `d ≤ y^w`
      rw [← hprod]; push_cast
      calc ∏ p ∈ d.primeFactors, (p : ℝ) ≤ ∏ p ∈ d.primeFactors, y :=
            Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => (hQ p (hpf hp)).2.2)
        _ = y ^ w := by rw [Finset.prod_const, hcard]
    · -- `d ≤ 2 φ(d)`
      have htot := Nat.totient_mul_prod_primeFactors d
      rw [hprod] at htot
      have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hphi : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) :=
        Nat.eq_of_mul_eq_mul_right hdpos (htot.trans (mul_comm _ _))
      have hR : (d : ℝ) ≤ 2 * ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
        have hb : (1 - 1 / (s * s)) ^ w ≤ ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
          rw [← hcard, ← Finset.prod_const]
          apply Finset.prod_le_prod
          · intro p _; have : 1 / (s * s) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
            linarith
          · intro p hp
            have := hpbig p hp
            have : 1 / (p : ℝ) ≤ 1 / (s * s) := one_div_le_one_div_of_le (by positivity) this
            linarith
        have hbern : 1 + (w : ℝ) * (-(1 / (s * s))) ≤ (1 - 1 / (s * s)) ^ w := by
          have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (s * s)) by
            have : 1 / (s * s) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
            linarith) w
          rwa [sub_eq_add_neg]
        have hws : (w : ℝ) * (1 / (s * s)) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
        have hhalf : 1 / 2 ≤ ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by linarith
        have hsplit : ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) =
            (∏ p ∈ d.primeFactors, (p : ℝ)) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro p hp
          have : (p : ℝ) ≠ 0 := by have := hpbig p hp; nlinarith
          field_simp
        have hdR : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
          conv_lhs => rw [← hprod]
          push_cast; rfl
        rw [hsplit, ← hdR]
        nlinarith
      have hcast : ((∏ p ∈ d.primeFactors, (p - 1) : ℕ) : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
        push_cast
        apply Finset.prod_congr rfl; intro p hp
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
      have : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) := by rw [hphi, hcast]; exact hR
      exact_mod_cast this
    · -- coprime to `q₀`
      apply Nat.coprime_of_dvd
      intro p hp hpd hpq₀
      have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpd, hd0⟩
      have h1 := hQbig p (hpf hmem)
      have := Nat.le_of_dvd hq₀ hpq₀
      have : (p : ℝ) ≤ q₀ := by exact_mod_cast this
      linarith
    · -- the product over `dd'`
      intro d' hd'
      rw [Finset.mem_filter, Nat.mem_divisors] at hd'
      obtain ⟨⟨hdvd', _⟩, hcard'⟩ := hd'
      have hpf' := pf_sub Q hQp d' hdvd'
      have hd0' : d' ≠ 0 := by
        rintro rfl; simp at hdvd'; exact (Finset.prod_pos fun q hq => (hQp q hq).pos).ne' hdvd'
      rw [Nat.primeFactors_mul hd0 hd0']
      have hc : (d.primeFactors ∪ d'.primeFactors).card ≤ 2 * w := by
        have := Finset.card_union_le d.primeFactors d'.primeFactors; omega
      have ha0 : 0 ≤ 6 / (s * s) := by positivity
      have h1 : ∏ p ∈ d.primeFactors ∪ d'.primeFactors, (1 + 6 / (p : ℝ)) ≤
          (1 + 6 / (s * s)) ^ (d.primeFactors ∪ d'.primeFactors).card := by
        rw [← Finset.prod_const]
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro p hp
        have hp' : s * s ≤ (p : ℝ) := by
          rcases Finset.mem_union.1 hp with h | h
          · exact hpbig p h
          · exact hQs p (hpf' h)
        have : 6 / (p : ℝ) ≤ 6 / (s * s) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hp'
        linarith
      have h2 : (1 + 6 / (s * s)) ^ (d.primeFactors ∪ d'.primeFactors).card ≤ (1 + 6 / (s * s)) ^ (2 * w) :=
        pow_le_pow_right₀ (by linarith) hc
      have h3 : (1 + 6 / (s * s)) ^ (2 * w) ≤ Real.exp ((2 * w : ℕ) * (6 / (s * s))) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (6 / (s * s)); linarith) _
      have h4 : ((2 * w : ℕ) : ℝ) * (6 / (s * s)) ≤ 1 := by
        push_cast
        rw [show 2 * (w : ℝ) * (6 / (s * s)) = 12 * w / (s * s) by ring, div_le_one (by positivity)]
        nlinarith
      have h5 : Real.exp (((2 * w : ℕ) : ℝ) * (6 / (s * s))) ≤ 3 := by
        calc Real.exp (((2 * w : ℕ) : ℝ) * (6 / (s * s))) ≤ Real.exp 1 := Real.exp_le_exp.2 h4
          _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      linarith
