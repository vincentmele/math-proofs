/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246z_eff_size`, Prove2Me theorem 25e02aaf-36f6-5f76-9df0-a1f3c16eea6e
  https://prove2.me/theorems/25e02aaf-36f6-5f76-9df0-a1f3c16eea6e
Submission b499a646-2b66-49a0-a05c-adcb682cf058 by vincentmele,
  submitted 2026-12-30 03:03 UTC, accepted 2026-12-30 03:04 UTC.
Statement by vincentmele, published 2026-12-30 03:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 03:04 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_eff_size`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
Effective size of the family of zero-sum pieces. Let `N = |C|`, `W = C(N, J)`, `c = C(N - a, J - a)`. The weight
`w B` of a number `B = ∏ Bf T` counts the `J`-subsets `T` with `∏ Bf T = B`; as the elements of `C` are primes,
`Bf T` is the set of prime factors of `B`, so `T` contains a fixed set of at least `a` primes and `w B ≤ c`. Hence
`∑ w² ≤ c ∑ w = c W`, and `W C(J, a) = C(N, a) c` with `C(J, a) N^a ≤ C(N, a) J^a` give `(N/J)^a c ≤ W`.
-/

open Finset

namespace P246zEff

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

/-- The number of `J`-subsets of `P` containing a fixed subset `Y ⊆ P` is at most `C(n - |Y|, J - |Y|)`. -/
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


end P246zEff

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_eff_size (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime) (J a : ℕ) (haJ : a ≤ J) (hJN : J ≤ C.card)
    (Bf : Finset ℕ → Finset ℕ) (hBf : ∀ T ∈ C.powersetCard J, Bf T ⊆ T ∧ a ≤ (Bf T).card)
    (𝔅 : Finset ℕ) (h𝔅 : 𝔅 = (C.powersetCard J).image (fun T => ∏ p ∈ Bf T, p)) (w : ℕ → ℝ)
    (hw : ∀ B, w B = (((C.powersetCard J).filter (fun T => ∏ p ∈ Bf T, p = B)).card : ℝ)) :
    ∑ B ∈ 𝔅, w B = (C.card.choose J : ℝ) ∧
      ((C.card : ℝ) / J) ^ a * ∑ B ∈ 𝔅, w B ^ 2 ≤ (∑ B ∈ 𝔅, w B) ^ 2 := by
  classical
  set N := C.card with hN
  set c := (N - a).choose (J - a) with hc
  have hsum : ∑ B ∈ 𝔅, w B = (N.choose J : ℝ) := by
    have h1 := Finset.card_eq_sum_card_image (fun T => ∏ p ∈ Bf T, p) (C.powersetCard J)
    rw [Finset.card_powersetCard] at h1
    rw [h𝔅]
    simp only [hw]
    exact_mod_cast h1.symm
  refine ⟨hsum, ?_⟩
  -- each weight is at most c
  have hwle : ∀ B ∈ 𝔅, w B ≤ (c : ℝ) := by
    intro B hB
    rw [h𝔅, Finset.mem_image] at hB
    obtain ⟨T₀, hT₀, rfl⟩ := hB
    have hT₀' := (Finset.mem_powersetCard.mp hT₀)
    have hBT₀ := hBf T₀ hT₀
    have hprimes : ∀ p ∈ Bf T₀, p.Prime := fun p hp => hC p (hT₀'.1 (hBT₀.1 hp))
    have hpf : (∏ p ∈ Bf T₀, p).primeFactors = Bf T₀ := Nat.primeFactors_prod hprimes
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hBT₀.2
    have hfib : (C.powersetCard J).filter (fun T => ∏ p ∈ Bf T, p = ∏ p ∈ Bf T₀, p) ⊆
        (C.powersetCard J).filter (fun T => S' ⊆ T) := by
      intro T hT
      rw [Finset.mem_filter] at hT ⊢
      refine ⟨hT.1, ?_⟩
      have hTT := hBf T hT.1
      have hprT : ∀ p ∈ Bf T, p.Prime := fun p hp => hC p ((Finset.mem_powersetCard.mp hT.1).1 (hTT.1 hp))
      have : Bf T = Bf T₀ := by
        have h1 : (∏ p ∈ Bf T, p).primeFactors = Bf T := Nat.primeFactors_prod hprT
        rw [← h1, hT.2, hpf]
      exact hS'sub.trans (this ▸ hTT.1)
    have := (card_le_card hfib).trans
      (P246zEff.card_supersets_le C S' (hS'sub.trans (hBT₀.1.trans hT₀'.1)) J (by rw [hS'card]; exact haJ))
    rw [hw, hS'card] at *
    exact_mod_cast this
  have hw0 : ∀ B, 0 ≤ w B := fun B => by rw [hw]; positivity
  have hsq : ∑ B ∈ 𝔅, w B ^ 2 ≤ (c : ℝ) * (N.choose J : ℝ) := by
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro B hB
    rw [sq, mul_comm (c : ℝ) (w B)]
    exact mul_le_mul_of_nonneg_left (hwle B hB) (hw0 B)
  -- (N/J)^a * c ≤ choose N J
  have hkey : (N : ℝ) ^ a * c ≤ (J : ℝ) ^ a * (N.choose J : ℝ) := by
    have e1 : N.choose J * J.choose a = N.choose a * c := Nat.choose_mul haJ
    have e2 : J.choose a * N ^ a ≤ N.choose a * J ^ a := P246zEff.choose_mul_pow_le J N hJN a
    have hpos : 0 < J.choose a := Nat.choose_pos haJ
    have h3 : J.choose a * (N ^ a * c) ≤ J.choose a * (J ^ a * N.choose J) := by
      calc J.choose a * (N ^ a * c) = (J.choose a * N ^ a) * c := by ring
        _ ≤ (N.choose a * J ^ a) * c := Nat.mul_le_mul_right c e2
        _ = J ^ a * (N.choose a * c) := by ring
        _ = J ^ a * (N.choose J * J.choose a) := by rw [e1]
        _ = J.choose a * (J ^ a * N.choose J) := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 hpos
    exact_mod_cast h4
  rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
  · have ha0 : a = 0 := by omega
    subst hJ0; subst ha0
    simp only [pow_zero, one_mul]
    have hc1 : c = 1 := by simp [hc]
    have hsq' : ∑ B ∈ 𝔅, w B ^ 2 ≤ 1 := by
      have h := hsq
      rw [hc1] at h
      simpa using h
    rw [hsum]
    simpa using hsq'
  · have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ0
    have hJa : (0 : ℝ) < (J : ℝ) ^ a := pow_pos hJpos a
    have hW0 : (0 : ℝ) ≤ (N.choose J : ℝ) := by positivity
    calc ((N : ℝ) / J) ^ a * ∑ B ∈ 𝔅, w B ^ 2
        ≤ ((N : ℝ) / J) ^ a * ((c : ℝ) * (N.choose J : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((N : ℝ) ^ a * c) / (J : ℝ) ^ a * (N.choose J : ℝ) := by rw [div_pow]; ring
      _ ≤ (N.choose J : ℝ) * (N.choose J : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hJa]
          nlinarith [hkey, hW0]
      _ = (∑ B ∈ 𝔅, w B) ^ 2 := by rw [hsum]; ring
