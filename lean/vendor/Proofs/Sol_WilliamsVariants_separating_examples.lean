/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.separating_examples`, Prove2Me theorem d1bda6c6-1177-5914-9b7d-1f57422bb331
  https://prove2.me/theorems/d1bda6c6-1177-5914-9b7d-1f57422bb331
Submission 3b1e0307-a5aa-4db2-bf83-810a5cf7691e by vincentmele,
  submitted 2026-12-24 19:29 UTC, accepted 2026-12-24 19:29 UTC.
Statement by vincentmele, published 2026-12-24 16:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 19:29 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_separating_examples`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

/-- A product of a duplicate-free list of primes is squarefree, and its prime factors are the entries. -/
private theorem prod_primes_aux (n : ℕ) (l : List ℕ) (hp : ∀ p ∈ l, p.Prime) (hprod : l.prod = n)
    (hnd : l.Nodup) (hn0 : n ≠ 0) :
    Squarefree n ∧ n.primeFactors = l.toFinset := by
  have hperm : l.Perm n.primeFactorsList := Nat.primeFactorsList_unique hprod hp
  refine ⟨(Nat.squarefree_iff_nodup_primeFactorsList hn0).2 (hperm.nodup_iff.1 hnd), ?_⟩
  ext q
  simp only [Nat.mem_primeFactors, List.mem_toFinset]
  constructor
  · rintro ⟨hq, hqn, -⟩
    exact hperm.mem_iff.2 ((Nat.mem_primeFactorsList hn0).2 ⟨hq, hqn⟩)
  · intro hq
    have := (Nat.mem_primeFactorsList hn0).1 (hperm.mem_iff.1 hq)
    exact ⟨this.1, this.2, hn0⟩

/-- 8569 = 11 · 19 · 41. -/
private theorem pf_8569 : Squarefree 8569 ∧ (8569 : ℕ).primeFactors = [11, 19, 41].toFinset :=
  prod_primes_aux 8569 [11, 19, 41]
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- 582920080863121 = 41 · 53 · 79 · 103 · 239 · 271 · 509. -/
private theorem pf_sC : Squarefree 582920080863121 ∧
    (582920080863121 : ℕ).primeFactors = [41, 53, 79, 103, 239, 271, 509].toFinset :=
  prod_primes_aux 582920080863121 [41, 53, 79, 103, 239, 271, 509]
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- 443372888629441 = 17 · 31 · 41 · 43 · 89 · 97 · 167 · 331. -/
private theorem pf_pinch : Squarefree 443372888629441 ∧
    (443372888629441 : ℕ).primeFactors = [17, 31, 41, 43, 89, 97, 167, 331].toFinset :=
  prod_primes_aux 443372888629441 [17, 31, 41, 43, 89, 97, 167, 331]
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private theorem not_prime_of_dvd_aux (n q : ℕ) (hq : q ∣ n) (h1 : q ≠ 1) (h2 : q ≠ n) : ¬ n.Prime :=
  fun h => (h.eq_one_or_self_of_dvd q hq).elim h1 h2

theorem _root_.P2MRelease.sol_WilliamsVariants_separating_examples :
    (WilliamsVariants.IsQTwo 8569 ∧ ¬ ShuniaWilliams.IsCarmichael 8569) ∧
    (WilliamsVariants.IsSuperCarmichael 582920080863121 ∧
      ¬ WilliamsVariants.IsRigidOrderTwo 582920080863121) ∧
    WilliamsVariants.IsRigidOrderTwo 443372888629441 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨pf_8569.1, by norm_num, not_prime_of_dvd_aux _ 11 (by norm_num) (by norm_num) (by norm_num), ?_⟩
    rw [pf_8569.2]
    intro p hp
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  · rintro ⟨-, -, h⟩
    have h11 : (11 : ℤ) ∣ (2 : ℤ) ^ 8569 - 2 :=
      Dvd.dvd.trans (by norm_num) (h 2)
    have e : (2 : ℤ) ^ 8569 = (2 ^ 10) ^ 856 * 2 ^ 9 := by rw [← pow_mul, ← pow_add]
    have h1 : (2 : ℤ) ^ 10 ≡ 1 [ZMOD 11] := by decide
    have h2 : (2 : ℤ) ^ 8569 ≡ 2 ^ 9 [ZMOD 11] := by
      have := (h1.pow 856).mul_right (2 ^ 9)
      rw [one_pow, one_mul] at this
      rwa [e]
    have h3 : (2 : ℤ) ≡ 2 ^ 8569 [ZMOD 11] := Int.modEq_iff_dvd.2 h11
    have h4 : (2 : ℤ) ≡ 2 ^ 9 [ZMOD 11] := h3.trans h2
    revert h4
    decide
  · refine ⟨pf_sC.1, by norm_num, not_prime_of_dvd_aux _ 41 (by norm_num) (by norm_num) (by norm_num), ?_⟩
    rw [pf_sC.2]
    intro p hp
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rintro ⟨-, -, -, h⟩
    have := h 79 (by rw [pf_sC.2]; simp)
    revert this
    norm_num
  · refine ⟨pf_pinch.1, by norm_num, not_prime_of_dvd_aux _ 17 (by norm_num) (by norm_num) (by norm_num), ?_⟩
    rw [pf_pinch.2]
    intro p hp
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
