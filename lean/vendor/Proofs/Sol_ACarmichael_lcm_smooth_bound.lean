/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ACarmichael.lcm_smooth_bound`, Prove2Me theorem 0e24ee14-c535-5a7c-a38b-1fe733ab100d
  https://prove2.me/theorems/0e24ee14-c535-5a7c-a38b-1fe733ab100d
Submission 606ba88b-4f3f-415c-9cf9-11bb1c04c0be by vincentmele,
  submitted 2026-12-22 16:03 UTC, accepted 2026-12-22 16:03 UTC.
Statement by vincentmele, published 2026-12-22 15:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 16:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ACarmichael_lcm_smooth_bound`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology

private theorem lcmsb_fact (S : Finset ℕ) (u : ℕ → ℕ) (hu : ∀ s ∈ S, u s ≠ 0) (p : ℕ) :
    (S.lcm u).factorization p = S.sup (fun s => (u s).factorization p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hu' : ∀ s ∈ S, u s ≠ 0 := fun s hs => hu s (Finset.mem_insert_of_mem hs)
    have hua : u a ≠ 0 := hu a (Finset.mem_insert_self _ _)
    have hL : S.lcm u ≠ 0 := by
      intro h
      rw [Finset.lcm_eq_zero_iff] at h
      obtain ⟨s, hs, h0⟩ := by simpa using h
      exact hu' s hs h0
    rw [Finset.lcm_insert, Finset.sup_insert]
    have : (GCDMonoid.lcm (u a) (S.lcm u)) = Nat.lcm (u a) (S.lcm u) := rfl
    rw [this, Nat.factorization_lcm hua hL, Finsupp.sup_apply, ih hu']

theorem _root_.P2MRelease.sol_ACarmichael_lcm_smooth_bound (S : Finset ℕ) (u : ℕ → ℕ) (y B : ℝ) (hy : 0 ≤ y) (hB : 1 ≤ B)
    (hu : ∀ s ∈ S, u s ≠ 0 ∧ (u s : ℝ) ≤ B ∧ ∀ q ∈ (u s).primeFactors, (q : ℝ) ≤ y) :
    Real.log (S.lcm u : ℕ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log B := by
  have hB0 : (0:ℝ) < B := by linarith
  have hu0 : ∀ s ∈ S, u s ≠ 0 := fun s hs => (hu s hs).1
  set L := S.lcm u with hL
  have hL0 : L ≠ 0 := by
    rw [hL]
    intro h
    rw [Finset.lcm_eq_zero_iff] at h
    obtain ⟨s, hs, h0⟩ := by simpa using h
    exact hu0 s hs h0
  have hfact := lcmsb_fact S u hu0
  -- key: for each prime factor q of L, exists s with same valuation
  have key : ∀ q ∈ L.primeFactors, ∃ s ∈ S, L.factorization q = (u s).factorization q ∧ 0 < (u s).factorization q := by
    intro q hq
    have hpos : 0 < L.factorization q :=
      (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hL0 (Nat.dvd_of_mem_primeFactors hq)
    rw [hfact q] at hpos ⊢
    have hne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hpos
    obtain ⟨s, hs, hs2⟩ := Finset.exists_mem_eq_sup S hne (fun s => (u s).factorization q)
    refine ⟨s, hs, hs2, ?_⟩
    rw [← hs2]; exact hpos
  have hpf : L.primeFactors ⊆ Nat.primesBelow (⌊y⌋₊ + 1) := by
    intro q hq
    obtain ⟨s, hs, h1, h2⟩ := key q hq
    rw [Nat.mem_primesBelow]
    refine ⟨?_, Nat.prime_of_mem_primeFactors hq⟩
    have : q ∈ (u s).primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h2.ne'
    have h3 := (hu s hs).2.2 q this
    have : q ≤ ⌊y⌋₊ := Nat.le_floor h3
    omega
  have hpow : ∀ q ∈ L.primeFactors, ((q ^ L.factorization q : ℕ) : ℝ) ≤ B := by
    intro q hq
    obtain ⟨s, hs, h1, h2⟩ := key q hq
    rw [h1]
    have : q ^ (u s).factorization q ≤ u s := Nat.ordProj_le q (hu0 s hs)
    exact (by exact_mod_cast this : ((q ^ (u s).factorization q : ℕ) : ℝ) ≤ u s).trans (hu s hs).2.1
  have hprod : (L : ℝ) ≤ B ^ L.primeFactors.card := by
    have h1 : ∏ q ∈ L.primeFactors, q ^ L.factorization q = L := by
      have := Nat.factorization_prod_pow_eq_self hL0
      rwa [Finsupp.prod, Nat.support_factorization] at this
    have h2 : (L : ℝ) = ∏ q ∈ L.primeFactors, ((q ^ L.factorization q : ℕ) : ℝ) := by
      rw [← Nat.cast_prod, h1]
    rw [h2, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) hpow
  have hcard : L.primeFactors.card ≤ Nat.primeCounting ⌊y⌋₊ := by
    have := Finset.card_le_card hpf
    rw [Nat.primesBelow_card_eq_primeCounting'] at this
    exact this
  have hLpos : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL0
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  calc Real.log (L : ℝ) ≤ Real.log (B ^ L.primeFactors.card) := Real.log_le_log hLpos hprod
    _ = (L.primeFactors.card : ℝ) * Real.log B := by rw [Real.log_pow]
    _ ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogB
