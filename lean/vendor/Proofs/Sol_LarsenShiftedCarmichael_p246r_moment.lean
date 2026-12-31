/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_moment`, Prove2Me theorem f3548fea-2c30-567a-91ff-a2dec95c9b8a
  https://prove2.me/theorems/f3548fea-2c30-567a-91ff-a2dec95c9b8a
Submission 5b3ad8b4-09d1-4836-9259-b6eeb37eff28 by vincentmele,
  submitted 2026-12-30 01:10 UTC, accepted 2026-12-30 01:13 UTC.
Statement by vincentmele, published 2026-12-30 00:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_moment`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246r_pm_basic

/-!
# A moment bound for the number of sets of a family that lie in a random subset

`E[X^k 1_{B₀ ⊆ R}] ≤ (∏_{B₀} p) M^k` by induction on `k`, where `M` bounds `Σ_q ∏_{A_q \ B} p` for every `B` with
`|B| ≤ (k - 1)L`; then Markov's inequality for `X^k`.
-/

namespace LarsenShiftedCarmichael

open Finset

section
variable {α ι : Type*} [DecidableEq α]

private theorem mw_nonneg (Γ : Finset α) (p : α → ℝ) (hp : ∀ a ∈ Γ, 0 ≤ p a ∧ p a ≤ 1) (S : Finset α) :
    0 ≤ ∏ a ∈ Γ, (if a ∈ S then p a else 1 - p a) := by
  refine Finset.prod_nonneg fun a ha => ?_
  split_ifs
  · exact (hp a ha).1
  · linarith [(hp a ha).2]

private theorem mw_sub (Γ : Finset α) (p : α → ℝ) (B : Finset α) (hB : B ⊆ Γ) :
    ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * (if B ⊆ S then (1 : ℝ) else 0) =
      ∏ a ∈ B, p a := by
  have h := (p246r_pm_basic Γ p).2 B hB (fun _ => 1) (fun _ => rfl)
  rw [h]
  simp only [mul_one]
  rw [(p246r_pm_basic Γ p).1, mul_one]

private theorem mmain (Γ : Finset α) (p : α → ℝ) (hp : ∀ a ∈ Γ, 0 ≤ p a ∧ p a ≤ 1)
    (F : Finset ι) (A : ι → Finset α) (hA : ∀ q ∈ F, A q ⊆ Γ)
    (L k : ℕ) (hL : ∀ q ∈ F, (A q).card ≤ L) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ B ⊆ Γ, B.card ≤ (k - 1) * L → ∑ q ∈ F, ∏ a ∈ A q \ B, p a ≤ M) :
    ∀ j : ℕ, j ≤ k → ∀ B₀ : Finset α, B₀ ⊆ Γ → B₀.card ≤ (k - j) * L →
      ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) *
        ((if B₀ ⊆ S then (1 : ℝ) else 0) * ((F.filter fun q => A q ⊆ S).card : ℝ) ^ j) ≤
      (∏ a ∈ B₀, p a) * M ^ j := by
  classical
  intro j
  induction j with
  | zero =>
    intro _ B₀ hB₀ _
    simp only [pow_zero, mul_one]
    rw [mw_sub Γ p B₀ hB₀]
  | succ j ih =>
    intro hj B₀ hB₀ hcard
    have hp0 : 0 ≤ ∏ a ∈ B₀, p a := Finset.prod_nonneg fun a ha => (hp a (hB₀ ha)).1
    -- expand one factor X = Σ_q 1[A q ⊆ S]
    have hexp : ∀ S, (if B₀ ⊆ S then (1 : ℝ) else 0) * ((F.filter fun q => A q ⊆ S).card : ℝ) ^ (j + 1) =
        ∑ q ∈ F, (if B₀ ∪ A q ⊆ S then (1 : ℝ) else 0) * ((F.filter fun q => A q ⊆ S).card : ℝ) ^ j := by
      intro S
      rw [pow_succ, ← Finset.sum_mul]
      have hc : ((F.filter fun q => A q ⊆ S).card : ℝ) = ∑ q ∈ F, (if A q ⊆ S then (1 : ℝ) else 0) := by
        rw [Finset.card_filter]; push_cast; rfl
      have hs : ∑ q ∈ F, (if B₀ ∪ A q ⊆ S then (1 : ℝ) else 0) =
          (if B₀ ⊆ S then (1 : ℝ) else 0) * ∑ q ∈ F, (if A q ⊆ S then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h1 : B₀ ⊆ S
        · by_cases h2 : A q ⊆ S
          · rw [if_pos (Finset.union_subset h1 h2), if_pos h1, if_pos h2, mul_one]
          · rw [if_neg (fun h => h2 (Finset.subset_union_right.trans h)), if_neg h2, mul_zero]
        · rw [if_neg (fun h => h1 (Finset.subset_union_left.trans h)), if_neg h1, zero_mul]
      rw [hs, ← hc]
      ring
    have hstep : ∀ q ∈ F,
        ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) *
          ((if B₀ ∪ A q ⊆ S then (1 : ℝ) else 0) * ((F.filter fun q => A q ⊆ S).card : ℝ) ^ j) ≤
        (∏ a ∈ B₀, p a) * ((∏ a ∈ A q \ B₀, p a) * M ^ j) := by
      intro q hq
      have hU : B₀ ∪ A q ⊆ Γ := Finset.union_subset hB₀ (hA q hq)
      have hUc : (B₀ ∪ A q).card ≤ (k - j) * L := by
        calc (B₀ ∪ A q).card ≤ B₀.card + (A q).card := Finset.card_union_le _ _
          _ ≤ (k - (j + 1)) * L + L := Nat.add_le_add hcard (hL q hq)
          _ = (k - j) * L := by
            have : k - j = (k - (j + 1)) + 1 := by omega
            rw [this, Nat.add_mul, one_mul]
      have := ih (by omega) (B₀ ∪ A q) hU hUc
      have hprod : ∏ a ∈ B₀ ∪ A q, p a = (∏ a ∈ B₀, p a) * ∏ a ∈ A q \ B₀, p a := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff]
      rw [hprod] at this
      linarith
    calc ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) *
          ((if B₀ ⊆ S then (1 : ℝ) else 0) * ((F.filter fun q => A q ⊆ S).card : ℝ) ^ (j + 1))
        = ∑ q ∈ F, ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) *
          ((if B₀ ∪ A q ⊆ S then (1 : ℝ) else 0) * ((F.filter fun q => A q ⊆ S).card : ℝ) ^ j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [hexp S, Finset.mul_sum]
      _ ≤ ∑ q ∈ F, (∏ a ∈ B₀, p a) * ((∏ a ∈ A q \ B₀, p a) * M ^ j) := Finset.sum_le_sum hstep
      _ = (∏ a ∈ B₀, p a) * ((∑ q ∈ F, ∏ a ∈ A q \ B₀, p a) * M ^ j) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (∏ a ∈ B₀, p a) * (M * M ^ j) := by
          refine mul_le_mul_of_nonneg_left ?_ hp0
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hM0 j)
          exact hM B₀ hB₀ (le_trans hcard (Nat.mul_le_mul_right L (by omega)))
      _ = (∏ a ∈ B₀, p a) * M ^ (j + 1) := by ring

end

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_moment {α ι : Type*} [DecidableEq α] (Γ : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ Γ, 0 ≤ p a ∧ p a ≤ 1) (F : Finset ι) (A : ι → Finset α) (hA : ∀ q ∈ F, A q ⊆ Γ)
    (L k : ℕ) (hL : ∀ q ∈ F, (A q).card ≤ L) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ B ⊆ Γ, B.card ≤ (k - 1) * L → ∑ q ∈ F, ∏ a ∈ A q \ B, p a ≤ M) (K : ℝ) (hK : 0 < K) :
    ∑ S ∈ Γ.powerset.filter (fun S => K ≤ ((F.filter fun q => A q ⊆ S).card : ℝ)),
        (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) ≤ (M / K) ^ k := by
  classical
  have hmain := mmain Γ p hp F A hA L k hL M hM0 hM k le_rfl ∅ (Finset.empty_subset _)
    (by simp)
  simp only [Finset.empty_subset, if_true, one_mul, Finset.prod_empty] at hmain
  have hKk : 0 < K ^ k := pow_pos hK k
  rw [div_pow, le_div_iff₀ hKk]
  calc (∑ S ∈ Γ.powerset.filter (fun S => K ≤ ((F.filter fun q => A q ⊆ S).card : ℝ)),
        (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a)) * K ^ k
      = ∑ S ∈ Γ.powerset.filter (fun S => K ≤ ((F.filter fun q => A q ⊆ S).card : ℝ)),
        (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * K ^ k := by rw [Finset.sum_mul]
    _ ≤ ∑ S ∈ Γ.powerset.filter (fun S => K ≤ ((F.filter fun q => A q ⊆ S).card : ℝ)),
        (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * ((F.filter fun q => A q ⊆ S).card : ℝ) ^ k := by
        refine Finset.sum_le_sum fun S hS => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mw_nonneg Γ p hp S)
        exact pow_le_pow_left₀ hK.le (Finset.mem_filter.1 hS).2 k
    _ ≤ ∑ S ∈ Γ.powerset,
        (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * ((F.filter fun q => A q ⊆ S).card : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun S _ _ => mul_nonneg (mw_nonneg Γ p hp S) (pow_nonneg (Nat.cast_nonneg _) k))
    _ ≤ M ^ k := hmain
