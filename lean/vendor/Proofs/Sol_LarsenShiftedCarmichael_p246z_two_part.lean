/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246z_two_part`, Prove2Me theorem 62388fbe-c644-56fd-9db8-a8884e8c4038
  https://prove2.me/theorems/62388fbe-c644-56fd-9db8-a8884e8c4038
Submission a5002e03-a419-4794-8196-e7c0ecf0b2e4 by vincentmele,
  submitted 2026-12-30 03:26 UTC, accepted 2026-12-30 03:27 UTC.
Statement by vincentmele, published 2026-12-30 03:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 03:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_two_part`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
`v₂(φ(k)) ≤ (T - 1) ω(k/2)` for `k ≡ 2 (4)` when no prime `p ∣ k/2` has `2^T ∣ p - 1`. Since `k = 2m`, `m` odd,
`φ(k) = φ(m)`. Induction on `m` through prime powers and coprime products: `φ(pⁿ) = p^{n-1}(p - 1)` has `v₂ = v₂(p - 1) < T`
for odd `p`, and `φ`, `v₂` and `ω` are additive/multiplicative over coprime factors.
-/

open Finset

namespace P246zTP

private lemma main (T : ℕ) : ∀ m : ℕ, Odd m → (∀ p : ℕ, p.Prime → p ∣ m → ¬ 2 ^ T ∣ p - 1) →
    padicValNat 2 (Nat.totient m) ≤ (T - 1) * m.primeFactors.card := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro hodd hT
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_pow.mpr ⟨even_two, hn.ne'⟩)
    have hpodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
    have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.totient_prime_pow hp hn, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hp1,
      Nat.primeFactors_prime_pow hn.ne' hp, Finset.card_singleton]
    have h0 : padicValNat 2 (p ^ (n - 1)) = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro h
      exact (Nat.not_even_iff_odd.mpr (hpodd.pow (n := n - 1))) (even_iff_two_dvd.mpr h)
    have h1 : padicValNat 2 (p - 1) < T := by
      by_contra hcon
      push Not at hcon
      exact hT p hp (dvd_pow_self p hn.ne') ((padicValNat_dvd_iff_le hp1).mpr hcon)
    rw [h0]; omega
  | zero => intro h; exact absurd h (by decide)
  | one => intro _ _; simp
  | coprime a b ha hb hab iha ihb =>
    intro hodd hT
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h1 := iha hoa (fun p hp hpa => hT p hp (hpa.trans (dvd_mul_right a b)))
    have h2 := ihb hob (fun p hp hpb => hT p hp (hpb.trans (dvd_mul_left b a)))
    rw [Nat.totient_mul hab, padicValNat.mul (Nat.totient_pos.mpr (by omega)).ne' (Nat.totient_pos.mpr (by omega)).ne',
      hab.primeFactors_mul, Finset.card_union_of_disjoint hab.disjoint_primeFactors]
    nlinarith

end P246zTP

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_two_part (k T : ℕ) (hk4 : k % 4 = 2)
    (hT : ∀ p : ℕ, p.Prime → p ∣ k / 2 → ¬ 2 ^ T ∣ p - 1) :
    padicValNat 2 (Nat.totient k) ≤ (T - 1) * (k / 2).primeFactors.card := by
  have hk : k = 2 * (k / 2) := by omega
  have hmodd : Odd (k / 2) := by rw [Nat.odd_iff]; omega
  have hcop : Nat.Coprime 2 (k / 2) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
      rintro ⟨c, hc⟩; rcases hmodd with ⟨d, hd⟩; omega)
  have hφ : Nat.totient k = Nat.totient (k / 2) := by
    conv_lhs => rw [hk]
    rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
  rw [hφ]
  exact P246zTP.main T (k / 2) hmodd hT
