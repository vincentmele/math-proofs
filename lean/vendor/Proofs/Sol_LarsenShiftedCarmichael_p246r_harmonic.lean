/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_harmonic`, Prove2Me theorem 6e7b603b-f4e3-590e-a901-712c82a2d854
  https://prove2.me/theorems/6e7b603b-f4e3-590e-a901-712c82a2d854
Submission d829e579-e755-46ff-b561-282fd1f3877d by vincentmele,
  submitted 2026-12-30 01:01 UTC, accepted 2026-12-30 01:02 UTC.
Statement by vincentmele, published 2026-12-30 00:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_harmonic`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# A harmonic-sum bound for moduli `q` with prescribed prime factors of `(q - 1)/2`

For odd `q ≤ y` with `m_q = (q-1)/2` squarefree with `ℓ` prime factors, and a set `C` with `C ⊆ pf(m_q)`,
`∏_{p ∈ pf(m_q) \ C} Y/p = Y^{ℓ-|C|} / j_q` with `j_q = m_q / ∏_C p`; the `j_q` are distinct integers in `[1, y]`,
so the sum is at most `Y^{ℓ-|C|} H(⌊y⌋) ≤ Y^{ℓ-|C|} (1 + log y)`.
-/

namespace LarsenShiftedCarmichael

open Finset

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_harmonic (y Y : ℝ) (hy : 1 ≤ y) (hY : 0 ≤ Y) (ℓ : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, Odd q ∧ 3 ≤ q ∧ (q : ℝ) ≤ y ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card = ℓ)
    (C : Finset ℕ) :
    ∑ q ∈ Q.filter (fun q => C ⊆ ((q - 1) / 2).primeFactors),
        ∏ p ∈ ((q - 1) / 2).primeFactors \ C, (Y / p) ≤ Y ^ (ℓ - C.card) * (1 + Real.log y) := by
  classical
  set Qf := Q.filter (fun q => C ⊆ ((q - 1) / 2).primeFactors) with hQf
  have hlog : 0 ≤ Real.log y := Real.log_nonneg hy
  have hRHS : 0 ≤ Y ^ (ℓ - C.card) * (1 + Real.log y) := mul_nonneg (pow_nonneg hY _) (by linarith)
  rcases Finset.eq_empty_or_nonempty Qf with hemp | ⟨q₀, hq₀⟩
  · rw [hemp, Finset.sum_empty]; exact hRHS
  have hmem : ∀ q ∈ Qf, q ∈ Q ∧ C ⊆ ((q - 1) / 2).primeFactors := fun q hq => Finset.mem_filter.1 hq
  set c : ℕ := ∏ p ∈ C, p with hc
  have hc_pos : 0 < c := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors ((hmem q₀ hq₀).2 hp)).pos
  have hprod : ∀ q ∈ Qf, (∏ p ∈ ((q - 1) / 2).primeFactors \ C, p) * c = (q - 1) / 2 := by
    intro q hq
    obtain ⟨hqQ, hCsub⟩ := hmem q hq
    show (∏ p ∈ ((q - 1) / 2).primeFactors \ C, p) * (∏ p ∈ C, p) = (q - 1) / 2
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCsub]
    exact Nat.prod_primeFactors_of_squarefree (hQ q hqQ).2.2.2.1
  set j : ℕ → ℕ := fun q => ∏ p ∈ ((q - 1) / 2).primeFactors \ C, p with hj
  have hj_pos : ∀ q ∈ Qf, 1 ≤ j q := by
    intro q hq
    have h3 := (hQ q (hmem q hq).1).2.1
    have e := hprod q hq
    have hm : 1 ≤ (q - 1) / 2 := by omega
    by_contra h
    push_neg at h
    have h0 : j q = 0 := by omega
    have e' : j q * c = (q - 1) / 2 := e
    rw [h0, zero_mul] at e'
    omega
  have hj_le : ∀ q ∈ Qf, (j q : ℝ) ≤ y := by
    intro q hq
    have hqy := (hQ q (hmem q hq).1).2.2.1
    have h1 : j q ≤ q := by
      have := hprod q hq
      have : j q ≤ (q - 1) / 2 := by
        calc j q = j q * 1 := (mul_one _).symm
          _ ≤ j q * c := Nat.mul_le_mul_left _ hc_pos
          _ = (q - 1) / 2 := this
      omega
    calc (j q : ℝ) ≤ q := by exact_mod_cast h1
      _ ≤ y := hqy
  have hj_inj : Set.InjOn j Qf := by
    intro q hq q' hq' hqq
    have e1 := hprod q hq
    have e2 := hprod q' hq'
    have ho := (hQ q (hmem q hq).1).1
    have ho' := (hQ q' (hmem q' hq').1).1
    have h3 := (hQ q (hmem q hq).1).2.1
    have h3' := (hQ q' (hmem q' hq').1).2.1
    have hm : (q - 1) / 2 = (q' - 1) / 2 := by rw [← e1, ← e2]; simp only [hj] at hqq; rw [hqq]
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := ho'
    omega
  have hterm : ∀ q ∈ Qf, ∏ p ∈ ((q - 1) / 2).primeFactors \ C, (Y / p) = Y ^ (ℓ - C.card) / (j q : ℝ) := by
    intro q hq
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_sdiff_of_subset (hmem q hq).2,
      (hQ q (hmem q hq).1).2.2.2.2]
    simp only [hj]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hY _)
  have hfl : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
    have := Nat.floor_pos.2 hy; omega)
  calc ∑ q ∈ Qf, ((j q : ℝ))⁻¹ = ∑ n ∈ Qf.image j, ((n : ℝ))⁻¹ := (Finset.sum_image (f := fun n : ℕ => ((n : ℝ))⁻¹) hj_inj).symm
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((n : ℝ))⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => by positivity)
        intro n hn
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hn
        refine Finset.mem_Icc.2 ⟨hj_pos q hq, ?_⟩
        exact Nat.le_floor (hj_le q hq)
    _ = (harmonic ⌊y⌋₊ : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ 1 + Real.log (⌊y⌋₊ : ℝ) := harmonic_le_one_add_log _
    _ ≤ 1 + Real.log y := by
        have := Real.log_le_log (by linarith) (Nat.floor_le (by linarith : (0 : ℝ) ≤ y))
        linarith
