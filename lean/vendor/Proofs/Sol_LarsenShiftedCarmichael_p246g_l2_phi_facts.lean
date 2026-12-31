/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246g_l2_phi_facts`, Prove2Me theorem ae234f99-2293-50eb-9c04-30095db9a561
  https://prove2.me/theorems/ae234f99-2293-50eb-9c04-30095db9a561
Submission 5a22530d-6e88-4572-8f29-049b6215d73a by vincentmele,
  submitted 2026-12-29 17:51 UTC, accepted 2026-12-29 17:52 UTC.
Statement by vincentmele, published 2026-12-29 17:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:52 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_phi_facts`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib


namespace L2Aux

open Nat

/-- Multiplying by a prime `p` multiplies `φ` by `p` or by `p - 1`. -/
private lemma phi_mul_prime (p m : ℕ) (hp : p.Prime) :
    (φ (m * p) : ℝ) = if p ∣ m then (p : ℝ) * φ m else ((p : ℝ) - 1) * φ m := by
  rw [mul_comm m p]
  split_ifs with h
  · rw [Nat.totient_mul_of_prime_of_dvd hp h]; push_cast; ring
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
    have := hp.one_le
    push_cast [Nat.cast_sub this]; ring

private theorem phi_mul_le_aux (m n : ℕ) : φ (m * n) ≤ n * φ m := by
  induction n using Nat.recOnMul generalizing m with
  | zero => simp
  | one => simp
  | prime p hp =>
    have h := phi_mul_prime p m hp
    have : (φ (m * p) : ℝ) ≤ p * φ m := by
      rw [h]; split_ifs
      · exact le_rfl
      · nlinarith [(Nat.cast_nonneg (φ m) : (0 : ℝ) ≤ φ m)]
    exact_mod_cast this
  | mul a b iha ihb =>
    calc φ (m * (a * b)) = φ (m * a * b) := by rw [mul_assoc]
      _ ≤ b * φ (m * a) := ihb (m * a)
      _ ≤ b * (a * φ m) := Nat.mul_le_mul_left _ (iha m)
      _ = a * b * φ m := by ring

/-- `φ (m ∏ p) = φ m ∏ (φ (m p) / φ m)` for a finite set of primes. -/
private theorem phi_prod_aux (m : ℕ) (hm : 0 < m) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (φ (m * ∏ p ∈ s, p) : ℝ) = φ m * ∏ p ∈ s, ((φ (m * p) : ℝ) / φ m) := by
  have hφ : (0 : ℝ) < φ m := by exact_mod_cast Nat.totient_pos.mpr hm
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    have hqp : q.Prime := hs q (Finset.mem_insert_self _ _)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have hdiv : q ∣ m * ∏ p ∈ s, p ↔ q ∣ m := by
      constructor
      · intro h
        rcases (Nat.Prime.dvd_mul hqp).mp h with h | h
        · exact h
        · exfalso
          obtain ⟨p, hp, hqp'⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp h
          have := (Nat.prime_dvd_prime_iff_eq hqp (hs' p hp)).mp hqp'
          exact hq (this ▸ hp)
      · exact fun h => h.mul_right _
    have e1 : m * (q * ∏ p ∈ s, p) = (m * ∏ p ∈ s, p) * q := by ring
    rw [e1, phi_mul_prime q _ hqp, ih hs']
    have e2 := phi_mul_prime q m hqp
    by_cases h : q ∣ m
    · rw [if_pos (hdiv.mpr h)]; rw [if_pos h] at e2; rw [e2]; field_simp
    · rw [if_neg (fun h' => h (hdiv.mp h'))]; rw [if_neg h] at e2; rw [e2]; field_simp

end L2Aux

open L2Aux Filter
open Nat

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_phi_facts :
    (∀ m n : ℕ, Nat.totient (m * n) ≤ n * Nat.totient m) ∧
    (∀ m : ℕ, 0 < m → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (Nat.totient (m * ∏ p ∈ s, p) : ℝ) =
        Nat.totient m * ∏ p ∈ s, ((Nat.totient (m * p) : ℝ) / Nat.totient m)) :=
  ⟨phi_mul_le_aux, fun m hm s hs => phi_prod_aux m hm s hs⟩
