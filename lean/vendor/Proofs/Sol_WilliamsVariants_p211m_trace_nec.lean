/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.p211m_trace_nec`, Prove2Me theorem da44f844-5652-5d50-b5df-049cec949b87
  https://prove2.me/theorems/da44f844-5652-5d50-b5df-049cec949b87
Submission 9f792996-4460-4c1d-86d3-c24dd01d1b9e by vincentmele,
  submitted 2026-12-24 19:31 UTC, accepted 2026-12-24 19:32 UTC.
Statement by vincentmele, published 2026-12-24 19:29 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 19:32 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_p211m_trace_nec`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Theorems.Thm_ShuniaWilliams_howe_criterion_order_two
import Theorems.Thm_WilliamsVariants_p211m_local_nec

theorem _root_.P2MRelease.sol_WilliamsVariants_p211m_trace_nec (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
      (((A ^ n).trace : ℤ) : ZMod n) = ((A.trace : ℤ) : ZMod n)) :
    n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n := by
  by_cases hpr : n.Prime
  · exact Or.inl hpr
  right
  have hn1 : 1 < n := hn
  haveI : NeZero n := ⟨by omega⟩
  -- the diagonal matrices give a ^ n = a modulo n
  have hdiag : ∀ a : ℤ, ((a : ZMod n)) ^ n = (a : ZMod n) := by
    intro a
    have := h (Matrix.diagonal ![a, 0])
    simpa [Matrix.diagonal_pow, Matrix.trace_diagonal, Fin.sum_univ_two,
      zero_pow (by omega : n ≠ 0)] using this
  have hsq : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq2 := hq.two_le
    have h1 : (n : ℤ) ∣ (q : ℤ) ^ n - q := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hq' : ((q : ZMod n)) ^ n = q := by simpa using hdiag (q : ℤ)
      push_cast
      rw [hq', sub_self]
    have h2 : ((q * q : ℕ) : ℤ) ∣ (q : ℤ) ^ n - q :=
      (Int.natCast_dvd_natCast.2 hqq).trans h1
    have h3 : ((q * q : ℕ) : ℤ) ∣ (q : ℤ) ^ n := by
      refine ⟨(q : ℤ) ^ (n - 2), ?_⟩
      push_cast
      rw [← pow_two, ← pow_add]
      congr 1; omega
    have h4 : ((q * q : ℕ) : ℤ) ∣ (q : ℤ) := by
      have := (dvd_sub h3 h2)
      simpa using this
    have h5 : q * q ∣ q := Int.natCast_dvd_natCast.1 (by exact_mod_cast h4)
    have := Nat.le_of_dvd (by omega) h5
    nlinarith
  have hloc : ∀ p ∈ n.primeFactors, ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p),
      (M ^ n).trace = M.trace := by
    intro p hp M
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    haveI : Fact p.Prime := ⟨hpp⟩
    let A : Matrix (Fin 2) (Fin 2) ℤ := M.map (fun x => ((x.val : ℕ) : ℤ))
    have hA : A.map (Int.castRingHom (ZMod p)) = M := by
      ext i j
      simp [A, Matrix.map_apply]
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1 (h A)
    have h2 : (p : ℤ) ∣ (A.trace : ℤ) - (A ^ n).trace :=
      (Int.natCast_dvd_natCast.2 hpn).trans h1
    have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).2 h2
    have e1 : ((A ^ n).trace : ZMod p) = (M ^ n).trace := by
      rw [← hA, ← Matrix.map_pow]
      exact AddMonoidHom.map_trace (Int.castRingHom (ZMod p)).toAddMonoidHom (A ^ n)
    have e2 : ((A.trace : ℤ) : ZMod p) = M.trace := by
      rw [← hA]
      have := AddMonoidHom.map_trace (Int.castRingHom (ZMod p)).toAddMonoidHom A
      simpa using this
    rw [← e1, ← e2]; exact h3
  refine (ShuniaWilliams.howe_criterion_order_two n hn1 hpr).2 ⟨hsq, ?_⟩
  intro p hp r hr1 hr2
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  haveI : Fact p.Prime := ⟨hpp⟩
  obtain ⟨i, hi⟩ := WilliamsVariants.p211m_local_nec p n (by omega) (hloc p hp)
  interval_cases r
  · refine ⟨i, ?_⟩
    have hd : p - 1 ∣ p ^ 2 - 1 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hpp.one_le; omega⟩
      have h2 : (q + 1) ^ 2 = q * (q + 2) + 1 := by ring
      rw [h2]
      exact ⟨q + 2, by simp⟩
    have := congrArg (· % (p - 1)) hi
    simp only [Nat.mod_mod_of_dvd _ hd] at this
    simpa using this
  · exact ⟨i, hi⟩
