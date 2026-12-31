/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_group`, Prove2Me theorem f3ac694e-62d9-5c43-a1b2-e71f1f1a87a1
  https://prove2.me/theorems/f3ac694e-62d9-5c43-a1b2-e71f1f1a87a1
Submission d7c2e894-450c-4dc8-a1dd-bbc9118ca70c by vincentmele,
  submitted 2026-12-30 01:11 UTC, accepted 2026-12-30 01:12 UTC.
Statement by vincentmele, published 2026-12-30 00:51 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:12 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_group`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246r_harmonic

/-!
# Grouping by the common prime factors (the overlap sums of Proposition 7.6)

Group the `q` whose `(q-1)/2` shares a prime with `B` by `C = pf((q-1)/2) ∩ B`; since `pf \ B = pf \ C`, each
group is a sum of the harmonic lemma with this `C`, at most `Y^{ℓ-|C|}(1 + log y) ≤ Y^{ℓ-1}(1 + log y)`.
-/

namespace LarsenShiftedCarmichael

open Finset

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_group (y Y : ℝ) (hy : 1 ≤ y) (hY : 1 ≤ Y) (ℓ : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, Odd q ∧ 3 ≤ q ∧ (q : ℝ) ≤ y ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card = ℓ)
    (B : Finset ℕ) :
    ∑ q ∈ Q.filter (fun q => ¬ Disjoint ((q - 1) / 2).primeFactors B),
        ∏ p ∈ ((q - 1) / 2).primeFactors \ B, (Y / p) ≤
      ((B.powerset.filter fun C => C.Nonempty ∧ C.card ≤ ℓ).card : ℝ) *
        (Y ^ (ℓ - 1) * (1 + Real.log y)) := by
  classical
  set Qf := Q.filter (fun q => ¬ Disjoint ((q - 1) / 2).primeFactors B) with hQf
  set 𝒞 := B.powerset.filter fun C => C.Nonempty ∧ C.card ≤ ℓ with h𝒞
  have hmaps : (Qf : Set ℕ).MapsTo (fun q => ((q - 1) / 2).primeFactors ∩ B) 𝒞 := by
    intro q hq
    simp only [hQf, Finset.coe_filter, Set.mem_setOf_eq] at hq
    simp only [h𝒞, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powerset]
    refine ⟨Finset.inter_subset_right, ?_, ?_⟩
    · exact Finset.not_disjoint_iff_nonempty_inter.1 hq.2
    · rw [← (hQ q hq.1).2.2.2.2]; exact Finset.card_le_card Finset.inter_subset_left
  have hY0 : 0 ≤ Y := by linarith
  have hterm0 : ∀ q, 0 ≤ ∏ p ∈ ((q - 1) / 2).primeFactors \ B, (Y / p) :=
    fun q => Finset.prod_nonneg fun p _ => div_nonneg hY0 (Nat.cast_nonneg p)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hlog : 0 ≤ 1 + Real.log y := by have := Real.log_nonneg hy; linarith
  calc ∑ C ∈ 𝒞, ∑ q ∈ Qf.filter (fun q => ((q - 1) / 2).primeFactors ∩ B = C),
        ∏ p ∈ ((q - 1) / 2).primeFactors \ B, (Y / p)
      ≤ ∑ C ∈ 𝒞, Y ^ (ℓ - 1) * (1 + Real.log y) := by
        refine Finset.sum_le_sum fun C hC => ?_
        obtain ⟨_, hCne, hCℓ⟩ := Finset.mem_filter.1 hC
        have h1 : ∑ q ∈ Qf.filter (fun q => ((q - 1) / 2).primeFactors ∩ B = C),
              ∏ p ∈ ((q - 1) / 2).primeFactors \ B, (Y / p) ≤
            ∑ q ∈ Q.filter (fun q => C ⊆ ((q - 1) / 2).primeFactors),
              ∏ p ∈ ((q - 1) / 2).primeFactors \ C, (Y / p) := by
          calc ∑ q ∈ Qf.filter (fun q => ((q - 1) / 2).primeFactors ∩ B = C),
                ∏ p ∈ ((q - 1) / 2).primeFactors \ B, (Y / p)
              = ∑ q ∈ Qf.filter (fun q => ((q - 1) / 2).primeFactors ∩ B = C),
                ∏ p ∈ ((q - 1) / 2).primeFactors \ C, (Y / p) := by
                refine Finset.sum_congr rfl fun q hq => ?_
                have hqC := (Finset.mem_filter.1 hq).2
                rw [← hqC, Finset.sdiff_inter_self_left]
            _ ≤ ∑ q ∈ Q.filter (fun q => C ⊆ ((q - 1) / 2).primeFactors),
                ∏ p ∈ ((q - 1) / 2).primeFactors \ C, (Y / p) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ =>
                  Finset.prod_nonneg fun p _ => div_nonneg hY0 (Nat.cast_nonneg p))
                intro q hq
                obtain ⟨hqQf, hqC⟩ := Finset.mem_filter.1 hq
                refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hqQf).1, ?_⟩
                rw [← hqC]; exact Finset.inter_subset_left
        have h2 := p246r_harmonic y Y hy hY0 ℓ Q hQ C
        have h3 : Y ^ (ℓ - C.card) ≤ Y ^ (ℓ - 1) := by
          apply pow_le_pow_right₀ hY
          have := Finset.card_pos.2 hCne; omega
        calc _ ≤ Y ^ (ℓ - C.card) * (1 + Real.log y) := le_trans h1 h2
          _ ≤ Y ^ (ℓ - 1) * (1 + Real.log y) := mul_le_mul_of_nonneg_right h3 hlog
    _ = (𝒞.card : ℝ) * (Y ^ (ℓ - 1) * (1 + Real.log y)) := by rw [Finset.sum_const, nsmul_eq_mul]
