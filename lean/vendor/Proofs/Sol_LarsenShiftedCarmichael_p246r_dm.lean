/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_dm`, Prove2Me theorem 9c6c8c46-3345-595c-836d-e33b2e1fa56a
  https://prove2.me/theorems/9c6c8c46-3345-595c-836d-e33b2e1fa56a
Submission 8112f716-7bad-4e79-bd71-4440d135834e by vincentmele,
  submitted 2026-12-30 01:14 UTC, accepted 2026-12-30 01:16 UTC.
Statement by vincentmele, published 2026-12-30 00:51 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:16 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_dm`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246r_group
import Theorems.Thm_LarsenShiftedCarmichael_p246r_count

/-!
# The two overlap sums of the random construction

With `π(p) = Y/p` (`Y = y^θ ≥ 1`, every prime factor `p ≥ Y`):
(D) for each `q`, the moduli `q' ≠ q` sharing a prime with `q` contribute `Σ ∏_{A_{q'} \ A_q} π ≤ 2^ℓ Y^{ℓ-1}(1 + log y)`;
(M) for each prime `p` and each set `C` with `|C| ≤ (k-1)(ℓ+1)`, `Σ_{q ∋ p} ∏_{A_q \ C} π ≤ (7k)^6 Y^{ℓ-1}(1 + log y)`
(for `ℓ ≤ 6`, `k ≥ 1`). Both by `p246r_group`; (M) also by `p246r_count`.
-/

namespace LarsenShiftedCarmichael

open Finset

private theorem prod_le_prod_sub' {s t : Finset ℕ} (h : s ⊆ t) (f : ℕ → ℝ)
    (hf : ∀ a ∈ t, 0 ≤ f a ∧ f a ≤ 1) : ∏ a ∈ t, f a ≤ ∏ a ∈ s, f a := by
  rw [← Finset.prod_sdiff h]
  have h1 : ∏ a ∈ t \ s, f a ≤ 1 :=
    Finset.prod_le_one (fun a ha => (hf a (Finset.sdiff_subset ha)).1) (fun a ha => (hf a (Finset.sdiff_subset ha)).2)
  have h2 : 0 ≤ ∏ a ∈ s, f a := Finset.prod_nonneg fun a ha => (hf a (h ha)).1
  calc (∏ a ∈ t \ s, f a) * ∏ a ∈ s, f a ≤ 1 * ∏ a ∈ s, f a := mul_le_mul_of_nonneg_right h1 h2
    _ = ∏ a ∈ s, f a := one_mul _

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_dm (y Y : ℝ) (hy : 1 ≤ y) (hY : 1 ≤ Y) (ℓ k : ℕ) (hℓ : ℓ ≤ 6) (hk : 1 ≤ k)
    (Q₀ : Finset ℕ)
    (hQ : ∀ q ∈ Q₀, Odd q ∧ 3 ≤ q ∧ (q : ℝ) ≤ y ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card = ℓ)
    (hbig : ∀ q ∈ Q₀, ∀ p ∈ ((q - 1) / 2).primeFactors, Y ≤ (p : ℝ)) :
    (∀ q ∈ Q₀, ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧
        ¬ Disjoint ((q - 1) / 2).primeFactors ((q' - 1) / 2).primeFactors),
        ∏ a ∈ ((q' - 1) / 2).primeFactors \ ((q - 1) / 2).primeFactors, (Y / a) ≤
      2 ^ ℓ * (Y ^ (ℓ - 1) * (1 + Real.log y))) ∧
    (∀ p ∈ Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors),
      ∀ C ⊆ Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors), C.card ≤ (k - 1) * (ℓ + 1) →
        ∑ q ∈ Q₀.filter (fun q => p ∈ ((q - 1) / 2).primeFactors),
          ∏ a ∈ ((q - 1) / 2).primeFactors \ C, (Y / a) ≤
        (7 * (k : ℝ)) ^ 6 * (Y ^ (ℓ - 1) * (1 + Real.log y))) := by
  classical
  set A : ℕ → Finset ℕ := fun q => ((q - 1) / 2).primeFactors with hA
  set U := Q₀.biUnion A with hU
  have hY0 : 0 ≤ Y := by linarith
  have hπU : ∀ q ∈ Q₀, ∀ a ∈ A q, 0 ≤ Y / (a : ℝ) ∧ Y / (a : ℝ) ≤ 1 := by
    intro q hq a ha
    have ha0 : (0 : ℝ) < a := lt_of_lt_of_le (by linarith) (hbig q hq a ha)
    exact ⟨div_nonneg hY0 ha0.le, (div_le_one ha0).2 (hbig q hq a ha)⟩
  have hlog : 0 ≤ 1 + Real.log y := by have := Real.log_nonneg hy; linarith
  constructor
  · intro q hq
    have hg := p246r_group y Y hy hY ℓ Q₀ hQ (A q)
    have hcnt : (((A q).powerset.filter fun C => C.Nonempty ∧ C.card ≤ ℓ).card : ℝ) ≤ 2 ^ ℓ := by
      have := Finset.card_le_card (Finset.filter_subset (fun C => C.Nonempty ∧ C.card ≤ ℓ) (A q).powerset)
      rw [Finset.card_powerset, (hQ q hq).2.2.2.2] at this
      exact_mod_cast this
    have hsub : ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧ ¬ Disjoint (A q) (A q')), ∏ a ∈ A q' \ A q, (Y / a) ≤
        ∑ q' ∈ Q₀.filter (fun q' => ¬ Disjoint ((q' - 1) / 2).primeFactors (A q)),
          ∏ p ∈ ((q' - 1) / 2).primeFactors \ A q, (Y / p) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro q' hq'
        obtain ⟨h1, _, h3⟩ := Finset.mem_filter.1 hq'
        exact Finset.mem_filter.2 ⟨h1, fun h => h3 h.symm⟩
      · intro q' hq' _
        exact Finset.prod_nonneg fun p hp =>
          (hπU q' (Finset.mem_filter.1 hq').1 p (Finset.mem_sdiff.1 hp).1).1
    calc ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧ ¬ Disjoint (A q) (A q')), ∏ a ∈ A q' \ A q, (Y / a)
        ≤ (((A q).powerset.filter fun C => C.Nonempty ∧ C.card ≤ ℓ).card : ℝ) *
            (Y ^ (ℓ - 1) * (1 + Real.log y)) := le_trans hsub hg
      _ ≤ 2 ^ ℓ * (Y ^ (ℓ - 1) * (1 + Real.log y)) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
  · intro p hp C' hC' hC'card
    set B := insert p C' with hB
    have h1 : ∑ q ∈ Q₀.filter (fun q => p ∈ A q), ∏ a ∈ A q \ C', (Y / a) ≤
        ∑ q ∈ Q₀.filter (fun q => ¬ Disjoint ((q - 1) / 2).primeFactors B),
          ∏ p ∈ ((q - 1) / 2).primeFactors \ B, (Y / p) := by
      calc ∑ q ∈ Q₀.filter (fun q => p ∈ A q), ∏ a ∈ A q \ C', (Y / a)
          ≤ ∑ q ∈ Q₀.filter (fun q => p ∈ A q), ∏ a ∈ A q \ B, (Y / a) := by
            refine Finset.sum_le_sum fun q hq => ?_
            refine prod_le_prod_sub' (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
              (Finset.subset_insert p C')) (fun a => Y / (a : ℝ)) ?_
            intro a ha
            exact hπU q (Finset.mem_filter.1 hq).1 a (Finset.mem_sdiff.1 ha).1
        _ ≤ ∑ q ∈ Q₀.filter (fun q => ¬ Disjoint ((q - 1) / 2).primeFactors B),
              ∏ p ∈ ((q - 1) / 2).primeFactors \ B, (Y / p) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro q hq
              obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
              refine Finset.mem_filter.2 ⟨h1, ?_⟩
              rw [Finset.not_disjoint_iff]
              exact ⟨p, h2, Finset.mem_insert_self p C'⟩
            · intro q hq _
              exact Finset.prod_nonneg fun a ha =>
                (hπU q (Finset.mem_filter.1 hq).1 a (Finset.mem_sdiff.1 ha).1).1
    have hg := p246r_group y Y hy hY ℓ Q₀ hQ B
    have hcnt : ((B.powerset.filter fun C => C.Nonempty ∧ C.card ≤ ℓ).card : ℝ) ≤ (7 * (k : ℝ)) ^ 6 := by
      have h1 : ((B.powerset.filter fun C => C.Nonempty ∧ C.card ≤ ℓ).card : ℝ) ≤
          ((B.powerset.filter fun C => C.card ≤ ℓ).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _
          (p := fun C : Finset ℕ => C.Nonempty ∧ C.card ≤ ℓ) (q := fun C : Finset ℕ => C.card ≤ ℓ)
          (fun C _ h => h.2))
      have h2 := p246r_count B ℓ
      have h3 : (B.card : ℝ) + 1 ≤ 7 * k := by
        have hB1 : B.card ≤ C'.card + 1 := Finset.card_insert_le p C'
        have : B.card + 1 ≤ 7 * k := by
          have h7 : (k - 1) * (ℓ + 1) ≤ (k - 1) * 7 := Nat.mul_le_mul_left (k - 1) (by omega)
          omega
        exact_mod_cast this
      have h4 : ((B.card : ℝ) + 1) ^ ℓ ≤ (7 * (k : ℝ)) ^ ℓ := pow_le_pow_left₀ (by positivity) h3 ℓ
      have h5 : (7 * (k : ℝ)) ^ ℓ ≤ (7 * (k : ℝ)) ^ 6 := by
        apply pow_le_pow_right₀ _ hℓ
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      linarith
    calc ∑ q ∈ Q₀.filter (fun q => p ∈ A q), ∏ a ∈ A q \ C', (Y / a)
        ≤ ((B.powerset.filter fun C => C.Nonempty ∧ C.card ≤ ℓ).card : ℝ) * (Y ^ (ℓ - 1) * (1 + Real.log y)) :=
          le_trans h1 hg
      _ ≤ (7 * (k : ℝ)) ^ 6 * (Y ^ (ℓ - 1) * (1 + Real.log y)) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
