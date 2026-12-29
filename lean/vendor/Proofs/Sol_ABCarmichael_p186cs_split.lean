/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cs_split`, Prove2Me theorem ac14e10e-4937-58a4-9630-feb5df91c294
  https://prove2.me/theorems/ac14e10e-4937-58a4-9630-feb5df91c294
Submission c2eb9a4d-e298-41fa-9f49-7673842a42ab by vincentmele,
  submitted 2026-12-23 06:32 UTC, accepted 2026-12-23 06:33 UTC.
Statement by vincentmele, published 2026-12-23 06:30 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 06:33 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cs_split`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186cs_split_pt (c : ℕ) (a : ℤ) (r : ℤ) (k₁ : ℕ) (M : ℝ → ℝ) (β x : ℝ) (p : ℕ) :
    (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) ≤
      (if (∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β) then
        (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) else 0) +
      (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧ ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ)).card : ℝ) +
      (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧
              ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧
                (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℝ) := by
  have h1 := Nat.cast_nonneg (α := ℝ) (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧ ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ)).card)
  have h2 := Nat.cast_nonneg (α := ℝ) (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧
              ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧
                (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card)
  by_cases hs : (∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β)
  · rw [if_pos hs]; linarith
  · rw [if_neg hs]
    push_neg at hs
    obtain ⟨q, hq, hqx⟩ := hs
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : (q : ℤ) ∣ (c : ℤ) * p - a := by
      have := Nat.dvd_of_mem_primeFactors hq
      exact Int.natCast_dvd.mpr this
    have hsub : ((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)) ⊆
        ((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧ ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ)) ∪
        ((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧
              ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧
                (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨hmI, hmd⟩ := hm
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      obtain ⟨n, hn⟩ := hmd
      have hqmn : (q : ℤ) ∣ (m : ℤ) * n := hn ▸ hqd
      have hpq : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqp
      rcases hpq.dvd_or_dvd hqmn with h | h
      · left
        refine ⟨hmI, ⟨n, hn⟩, q, ?_, hqx⟩
        have hm0 : m ≠ 0 := by
          have := (Finset.mem_Ioc.mp hmI).1
          omega
        exact Nat.mem_primeFactors.mpr ⟨hqp, Int.natCast_dvd_natCast.mp h, hm0⟩
      · right
        refine ⟨hmI, ⟨n, hn⟩, q, hq, hqx, ?_⟩
        obtain ⟨t, ht⟩ := h
        exact ⟨t, by rw [hn, ht]; ring⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have : (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) ≤
        (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧ ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ)).card : ℝ) +
        (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧
              ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧
                (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℝ) := by
      exact_mod_cast hc
    linarith

private theorem p186cs_split_aux (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (r : ℤ) (k₁ : ℕ) (M : ℝ → ℝ) (β x : ℝ) :
    ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) ≤
      ∑ p ∈ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
            (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) +
        ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧ ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ)).card : ℝ) +
          ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧
              ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧
                (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℝ) := by
  generalize (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]) = P
  rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun p _ => p186cs_split_pt c a r k₁ M β x p)

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cs_split (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (r : ℤ) (k₁ : ℕ) (M : ℝ → ℝ) (β x : ℝ) :
    ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) ≤
      ∑ p ∈ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁])).filter
            (fun p : ℕ => ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ) +
        ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧ ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ)).card : ℝ) +
          ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧
              ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧
                (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℝ) :=
  p186cs_split_aux c hc a r k₁ M β x
