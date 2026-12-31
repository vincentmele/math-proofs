/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246x_tail`, Prove2Me theorem f523b9f6-e84f-50fd-9df2-d1b472a24584
  https://prove2.me/theorems/f523b9f6-e84f-50fd-9df2-d1b472a24584
Submission 68cc71fd-af48-4549-b910-5edc686389b6 by vincentmele,
  submitted 2026-12-30 00:35 UTC, accepted 2026-12-30 00:36 UTC.
Statement by vincentmele, published 2026-12-30 00:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 00:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_tail`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
A tail bound for random `J`-subsets. Put `n = |P|`, `F = P \ S`, `f = |F|`, `k = J - m`. A `J`-subset `P₀ ⊆ P` with
`|P₀ ∩ S| < m` has more than `k` points in `F`, hence contains a `k`-subset `Y ⊆ F`; each `Y` lies in at most
`C(n - k, J - k)` of the `P₀`. So the number of such `P₀` is at most `C(f, k) C(n - k, J - k)`, and
`C(n, J) C(J, k) = C(n, k) C(n - k, J - k)` with `C(f, k) nᵏ ≤ C(n, k) fᵏ` gives the bound
`C(J, m) (f / n)^k C(n, J)`.
-/

open LarsenShiftedCarmichael Finset

namespace P246xTail

/-- `C(f, k) nᵏ ≤ C(n, k) fᵏ` for `f ≤ n`. -/
private lemma choose_mul_pow_le (f n : ℕ) (hfn : f ≤ n) (k : ℕ) :
    f.choose k * n ^ k ≤ n.choose k * f ^ k := by
  have key : ∀ k : ℕ, f.descFactorial k * n ^ k ≤ n.descFactorial k * f ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have h1 : (f - k) * n ≤ (n - k) * f := by
        rcases le_or_gt k f with hkf | hkf
        · have e1 : (f - k) * n = f * n - k * n := Nat.sub_mul f k n
          have e2 : (n - k) * f = n * f - k * f := Nat.sub_mul n k f
          rw [e1, e2, mul_comm n f]
          have : k * f ≤ k * n := Nat.mul_le_mul_left k hfn
          omega
        · rw [Nat.sub_eq_zero_of_le hkf.le, zero_mul]; exact Nat.zero_le _
      calc (f - k) * f.descFactorial k * (n ^ k * n)
          = (f.descFactorial k * n ^ k) * ((f - k) * n) := by ring
        _ ≤ (n.descFactorial k * f ^ k) * ((n - k) * f) := Nat.mul_le_mul ih h1
        _ = (n - k) * n.descFactorial k * (f ^ k * f) := by ring
  have h := key k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have hpos : 0 < k.factorial := Nat.factorial_pos k
  have : k.factorial * (f.choose k * n ^ k) ≤ k.factorial * (n.choose k * f ^ k) := by
    calc k.factorial * (f.choose k * n ^ k) = k.factorial * f.choose k * n ^ k := by ring
      _ ≤ k.factorial * n.choose k * f ^ k := h
      _ = k.factorial * (n.choose k * f ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left this hpos

/-- The number of `J`-subsets of `P` containing a fixed `k`-subset `Y ⊆ P` is at most `C(n - k, J - k)`. -/
private lemma card_supersets_le {ι : Type} [DecidableEq ι] (P Y : Finset ι) (hY : Y ⊆ P) (J : ℕ) (hYJ : Y.card ≤ J) :
    ((P.powersetCard J).filter fun P₀ => Y ⊆ P₀).card ≤ (P.card - Y.card).choose (J - Y.card) := by
  have hmaps : ∀ P₀ ∈ (P.powersetCard J).filter (fun P₀ => Y ⊆ P₀),
      P₀ \ Y ∈ (P \ Y).powersetCard (J - Y.card) := by
    intro P₀ hP₀
    rw [mem_filter, mem_powersetCard] at hP₀
    rw [mem_powersetCard]
    refine ⟨sdiff_subset_sdiff hP₀.1.1 (le_refl _), ?_⟩
    rw [card_sdiff_of_subset hP₀.2, hP₀.1.2]
  have hinj : Set.InjOn (fun P₀ => P₀ \ Y) ((P.powersetCard J).filter (fun P₀ => Y ⊆ P₀) : Set (Finset ι)) := by
    intro A hA B hB hAB
    simp only [coe_filter, Set.mem_setOf_eq] at hA hB
    have hA2 : A = (A \ Y) ∪ Y := (sdiff_union_of_subset hA.2).symm
    have hB2 : B = (B \ Y) ∪ Y := (sdiff_union_of_subset hB.2).symm
    simp only at hAB
    rw [hA2, hB2, hAB]
  have := card_le_card_of_injOn (fun P₀ => P₀ \ Y) hmaps hinj
  rw [card_powersetCard, card_sdiff_of_subset hY] at this
  exact this

end P246xTail

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_tail {ι : Type} (P S : Finset ι) (J m : ℕ) (hmJ : m ≤ J) :
    (((P.powersetCard J).filter fun P₀ => (P₀ ∩ S).card < m).card : ℝ) ≤
      (J.choose m : ℝ) * (((P \ S).card : ℝ) / P.card) ^ (J - m) * ((P.powersetCard J).card : ℝ) := by
  set n := P.card with hn
  set F := P \ S with hF
  set f := F.card with hf
  set k := J - m with hk
  have hfn : f ≤ n := card_le_card sdiff_subset
  -- the trivial case J > n
  rcases lt_or_ge n J with hJn | hJn
  · have : P.powersetCard J = ∅ := powersetCard_eq_empty.mpr hJn
    rw [this]; simp
  -- each bad P₀ contains a k-subset of F
  have hcover : (P.powersetCard J).filter (fun P₀ => (P₀ ∩ S).card < m) ⊆
      (F.powersetCard k).biUnion (fun Y => (P.powersetCard J).filter fun P₀ => Y ⊆ P₀) := by
    intro P₀ hP₀
    rw [mem_filter, mem_powersetCard] at hP₀
    obtain ⟨⟨hsub, hcard⟩, hlt⟩ := hP₀
    have hsplit : (P₀ \ S).card + (P₀ ∩ S).card = P₀.card := card_sdiff_add_card_inter P₀ S
    have hk_le : k ≤ (P₀ \ S).card := by omega
    obtain ⟨Y, hYsub, hYcard⟩ := exists_subset_card_eq hk_le
    rw [mem_biUnion]
    refine ⟨Y, ?_, ?_⟩
    · rw [mem_powersetCard]
      exact ⟨hYsub.trans (sdiff_subset_sdiff hsub (le_refl _)), hYcard⟩
    · rw [mem_filter, mem_powersetCard]
      exact ⟨⟨hsub, hcard⟩, hYsub.trans sdiff_subset⟩
  have hbad_nat : ((P.powersetCard J).filter (fun P₀ => (P₀ ∩ S).card < m)).card ≤
      f.choose k * (n - k).choose (J - k) := by
    calc _ ≤ ((F.powersetCard k).biUnion (fun Y => (P.powersetCard J).filter fun P₀ => Y ⊆ P₀)).card :=
          card_le_card hcover
      _ ≤ ∑ Y ∈ F.powersetCard k, ((P.powersetCard J).filter fun P₀ => Y ⊆ P₀).card := card_biUnion_le
      _ ≤ ∑ Y ∈ F.powersetCard k, (n - k).choose (J - k) := by
          apply sum_le_sum
          intro Y hY
          rw [mem_powersetCard] at hY
          have := P246xTail.card_supersets_le P Y (hY.1.trans sdiff_subset) J (by omega)
          rw [hY.2] at this
          exact this
      _ = f.choose k * (n - k).choose (J - k) := by
          rw [sum_const, card_powersetCard, smul_eq_mul]
  -- the binomial identities
  have hkJ : k ≤ J := Nat.sub_le J m
  have hid : n.choose J * J.choose k = n.choose k * (n - k).choose (J - k) := Nat.choose_mul hkJ
  have hJk : J.choose k = J.choose m := by rw [hk]; exact Nat.choose_symm hmJ
  have hratio := P246xTail.choose_mul_pow_le f n hfn k
  have hnk_pos : 0 < n.choose k := Nat.choose_pos (hkJ.trans hJn)
  -- the case m = 0: nothing is bad
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · have : (P.powersetCard J).filter (fun P₀ => (P₀ ∩ S).card < m) = ∅ := by
      rw [hm0]; simp
    rw [this, card_empty, Nat.cast_zero]
    positivity
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hid' : ((n.choose k : ℕ) : ℝ) * ((n - k).choose (J - k) : ℕ) = (n.choose J : ℝ) * (J.choose m : ℝ) := by
    rw [← hJk]; exact_mod_cast hid.symm
  have hratio' : ((f.choose k : ℕ) : ℝ) * (n : ℝ) ^ k ≤ (n.choose k : ℝ) * (f : ℝ) ^ k := by
    exact_mod_cast hratio
  have hpos : (0 : ℝ) < (n.choose k : ℝ) * (n : ℝ) ^ k := by
    have : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast hnk_pos
    positivity
  rw [card_powersetCard]
  calc (((P.powersetCard J).filter fun P₀ => (P₀ ∩ S).card < m).card : ℝ)
      ≤ (f.choose k : ℝ) * ((n - k).choose (J - k) : ℝ) := by exact_mod_cast hbad_nat
    _ ≤ (J.choose m : ℝ) * ((f : ℝ) / n) ^ k * (n.choose J : ℝ) := by
      apply le_of_mul_le_mul_right _ hpos
      calc (f.choose k : ℝ) * ((n - k).choose (J - k) : ℝ) * ((n.choose k : ℝ) * (n : ℝ) ^ k)
          = ((f.choose k : ℝ) * (n : ℝ) ^ k) * ((n.choose k : ℝ) * ((n - k).choose (J - k) : ℝ)) := by ring
        _ = ((f.choose k : ℝ) * (n : ℝ) ^ k) * ((n.choose J : ℝ) * (J.choose m : ℝ)) := by rw [hid']
        _ ≤ ((n.choose k : ℝ) * (f : ℝ) ^ k) * ((n.choose J : ℝ) * (J.choose m : ℝ)) := by
          apply mul_le_mul_of_nonneg_right hratio'; positivity
        _ = (J.choose m : ℝ) * ((f : ℝ) / n) ^ k * (n.choose J : ℝ) * ((n.choose k : ℝ) * (n : ℝ) ^ k) := by
          rw [div_pow]; field_simp
