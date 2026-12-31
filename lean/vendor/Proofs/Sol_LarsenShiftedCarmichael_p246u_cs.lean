/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_cs`, Prove2Me theorem b48ce0c2-065f-5299-abaa-626960e36c4e
  https://prove2.me/theorems/b48ce0c2-065f-5299-abaa-626960e36c4e
Submission db9b2df5-263f-456f-bf1f-2863bd6eed31 by vincentmele,
  submitted 2026-12-30 02:13 UTC, accepted 2026-12-30 02:15 UTC.
Statement by vincentmele, published 2026-12-30 02:10 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:15 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_cs`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# From a first and a second moment to many large pools

The `k` with `|P_k| < θ` carry at most `|K| θ ≤ Bθ ≤ A/2` of the first moment, so the others carry at least `A/2`;
by Cauchy–Schwarz `(A/2)² ≤ #{k : |P_k| ≥ θ} · Σ_k |P_k|²`, and `Σ_k |P_k|² = Σ_{d,d'} #{k : d, d' ∈ P_k} ≤ E`.
-/

namespace P246uCs

open Finset

private lemma sq_card (D P : Finset ℕ) (hP : P ⊆ D) :
    ((P.card : ℝ)) ^ 2 = ∑ d ∈ D, ∑ d' ∈ D, (if d ∈ P ∧ d' ∈ P then (1 : ℝ) else 0) := by
  have h1 : (P.card : ℝ) = ∑ d ∈ D, (if d ∈ P then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
    congr 2
    ext d; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hP h, h⟩, fun h => h.2⟩
  rw [h1, sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro d _; apply Finset.sum_congr rfl; intro d' _
  by_cases h : d ∈ P <;> by_cases h' : d' ∈ P <;> simp [h, h']

end P246uCs

open P246uCs Finset in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_cs (K D : Finset ℕ) (P : ℕ → Finset ℕ) (hP : ∀ k ∈ K, P k ⊆ D)
    (A B E θ : ℝ) (hA : A ≤ ∑ k ∈ K, ((P k).card : ℝ)) (hB : (K.card : ℝ) ≤ B)
    (hE : ∑ d ∈ D, ∑ d' ∈ D, ((K.filter fun k => d ∈ P k ∧ d' ∈ P k).card : ℝ) ≤ E)
    (hθ : 0 ≤ θ) (hBθ : B * θ ≤ A / 2) (hA0 : 0 < A) :
    A ^ 2 / (4 * E) ≤ ((K.filter fun k => θ ≤ ((P k).card : ℝ)).card : ℝ) := by
  set good := K.filter fun k => θ ≤ ((P k).card : ℝ) with hgood
  set bad := K.filter fun k => ¬ θ ≤ ((P k).card : ℝ) with hbad
  have hsplit : ∑ k ∈ K, ((P k).card : ℝ) = ∑ k ∈ good, ((P k).card : ℝ) + ∑ k ∈ bad, ((P k).card : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not K _ _).symm
  have hbadle : ∑ k ∈ bad, ((P k).card : ℝ) ≤ B * θ := by
    calc ∑ k ∈ bad, ((P k).card : ℝ) ≤ ∑ k ∈ bad, θ := by
          apply Finset.sum_le_sum; intro k hk
          exact le_of_lt (not_le.1 (Finset.mem_filter.1 hk).2)
      _ = bad.card * θ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K.card * θ := by
          apply mul_le_mul_of_nonneg_right _ hθ
          exact_mod_cast Finset.card_filter_le _ _
      _ ≤ B * θ := mul_le_mul_of_nonneg_right hB hθ
  have hgoodge : A / 2 ≤ ∑ k ∈ good, ((P k).card : ℝ) := by linarith
  -- second moment
  have hsecond : ∑ k ∈ good, ((P k).card : ℝ) ^ 2 ≤ E := by
    have h1 : ∑ k ∈ good, ((P k).card : ℝ) ^ 2 ≤ ∑ k ∈ K, ((P k).card : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have h2 : ∑ k ∈ K, ((P k).card : ℝ) ^ 2 =
        ∑ d ∈ D, ∑ d' ∈ D, ((K.filter fun k => d ∈ P k ∧ d' ∈ P k).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun k hk => sq_card D (P k) (hP k hk)), Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d' _
      rw [Finset.sum_boole]
    linarith
  have hcs : (∑ k ∈ good, ((P k).card : ℝ)) ^ 2 ≤ good.card * ∑ k ∈ good, ((P k).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hA2 : (A / 2) ^ 2 ≤ good.card * E := by
    have h0 : 0 ≤ A / 2 := by linarith
    calc (A / 2) ^ 2 ≤ (∑ k ∈ good, ((P k).card : ℝ)) ^ 2 := pow_le_pow_left₀ h0 hgoodge 2
      _ ≤ good.card * ∑ k ∈ good, ((P k).card : ℝ) ^ 2 := hcs
      _ ≤ good.card * E := mul_le_mul_of_nonneg_left hsecond (by positivity)
  have hEpos : 0 < E := by
    by_contra h
    push Not at h
    have : (good.card : ℝ) * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    have : 0 < (A / 2) ^ 2 := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith
