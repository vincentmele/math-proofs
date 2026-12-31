/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_divcount`, Prove2Me theorem 7c8ffc61-b5ce-5cba-8c13-322f89113482
  https://prove2.me/theorems/7c8ffc61-b5ce-5cba-8c13-322f89113482
Submission e57cdb91-71df-4dd8-ad2d-20d9a7635550 by vincentmele,
  submitted 2026-12-30 05:12 UTC, accepted 2026-12-30 05:13 UTC.
Statement by vincentmele, published 2026-12-30 04:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_divcount`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
/-! Divisors of `∏_{q ∈ Q} q` with exactly `w` prime factors. The map `S ↦ ∏_{q ∈ S} q` sends the
`w`-subsets of `Q` injectively into that set of divisors (the prime factors of a product of distinct
primes are the primes themselves, `Nat.primeFactors_prod`), so the count is at least `C(|Q|, w)`.
Finally `C(n, w) ≥ (n / w)^w` for `1 ≤ w ≤ n`, from `n^w · w! ≤ w^w · n(n-1)⋯(n-w+1)`, which holds
termwise: `n (w - i) ≤ w (n - i)` for `i < w ≤ n`. -/

namespace P246fDivcount

/-- `n^w ≤ w^w * C(n, w)` for `w ≤ n`. -/
private lemma pow_le_pow_mul_choose (n w : ℕ) (hwn : w ≤ n) : n ^ w ≤ w ^ w * n.choose w := by
  have key : n ^ w * w.descFactorial w ≤ w ^ w * n.descFactorial w := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    have h1 : n ^ w * ∏ i ∈ Finset.range w, (w - i) = ∏ i ∈ Finset.range w, (n * (w - i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have h2 : w ^ w * ∏ i ∈ Finset.range w, (n - i) = ∏ i ∈ Finset.range w, (w * (n - i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [h1, h2]
    apply Finset.prod_le_prod'
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨a, ha⟩ : ∃ a, w = a + i := ⟨w - i, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, n = c + i := ⟨n - i, by omega⟩
    have hac : a ≤ c := by omega
    subst ha
    subst hc
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    nlinarith
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at key
  have hpos : 0 < w.factorial := Nat.factorial_pos w
  have h3 : n ^ w * w.factorial ≤ (w ^ w * n.choose w) * w.factorial := by
    calc n ^ w * w.factorial ≤ w ^ w * (w.factorial * n.choose w) := key
      _ = (w ^ w * n.choose w) * w.factorial := by ring
  exact Nat.le_of_mul_le_mul_right h3 hpos

/-- `(n / w)^w ≤ C(n, w)` for `1 ≤ w ≤ n`. -/
private lemma choose_ge (n w : ℕ) (hw : 1 ≤ w) (hwn : w ≤ n) : ((n : ℝ) / w) ^ w ≤ (n.choose w : ℝ) := by
  have h := pow_le_pow_mul_choose n w hwn
  have hw0 : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwpos : (0 : ℝ) < (w : ℝ) ^ w := pow_pos hw0 w
  rw [div_pow, div_le_iff₀ hwpos]
  have h' : ((n ^ w : ℕ) : ℝ) ≤ ((w ^ w * n.choose w : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [mul_comm]
  exact h'

end P246fDivcount

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_divcount (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (w : ℕ) (hw : 1 ≤ w) (hwQ : w ≤ Q.card) :
    ((Q.card : ℝ) / w) ^ w ≤
      (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).card : ℝ) := by
  have hcard : (Q.powersetCard w).card ≤
      ((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).card := by
    apply Finset.card_le_card_of_injOn (fun S => ∏ q ∈ S, q)
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      have hSp : ∀ p ∈ S, p.Prime := fun p hp => hQ p (hS.1 hp)
      rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Finset.prod_dvd_prod_of_subset _ _ _ hS.1, ?_⟩, ?_⟩
      · exact Finset.prod_ne_zero_iff.mpr fun p hp => (hQ p hp).ne_zero
      · dsimp only
        rw [Nat.primeFactors_prod hSp, hS.2]
    · intro S hS T hT hST
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hT
      have h := congrArg Nat.primeFactors hST
      dsimp only at h
      rwa [Nat.primeFactors_prod (fun p hp => hQ p (hS.1 hp)),
        Nat.primeFactors_prod (fun p hp => hQ p (hT.1 hp))] at h
  rw [Finset.card_powersetCard] at hcard
  calc ((Q.card : ℝ) / w) ^ w ≤ (Q.card.choose w : ℝ) := P246fDivcount.choose_ge _ _ hw hwQ
    _ ≤ _ := by exact_mod_cast hcard
