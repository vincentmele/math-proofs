/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246v_divdensity`, Prove2Me theorem a0d532ed-2649-58ee-8b50-875601fb507d
  https://prove2.me/theorems/a0d532ed-2649-58ee-8b50-875601fb507d
Submission 422e1505-158a-4c33-9db8-d74a8a2f9227 by vincentmele,
  submitted 2026-12-29 21:14 UTC, accepted 2026-12-29 21:16 UTC.
Statement by vincentmele, published 2026-12-29 21:14 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:16 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_divdensity`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
Divisor density: for a squarefree `N` with `2w < ω(N)` and `g ∣ N`, at most a proportion `2^{-ω(g)}` of the
divisors `d ∣ N` with `ω(d) = w` are multiples of `g`.

Divisors of a squarefree `N` correspond to subsets of its prime factors; the divisors with `ω(d) = w` that are
multiples of `g` correspond to the `w`-subsets containing the `k = ω(g)` primes of `g`, of which there are at most
`C(n - k, w - k)`, and `2^k C(n - k, w - k) ≤ C(n, w)` when `2w < n`.
-/

open LarsenShiftedCarmichael Finset

namespace PaDivDensity

/-- `2 C(m - 1, r - 1) ≤ C(m, r)` for `1 ≤ r`, `2r ≤ m`. -/
private lemma two_choose_pred_le (m r : ℕ) (hr : 1 ≤ r) (hm : 2 * r ≤ m) :
    2 * Nat.choose (m - 1) (r - 1) ≤ Nat.choose m r := by
  have hm1 : m - 1 + 1 = m := by omega
  have hr1 : r - 1 + 1 = r := by omega
  have key := Nat.add_one_mul_choose_eq (m - 1) (r - 1)
  rw [hm1, hr1] at key
  -- key : m * C(m-1, r-1) = C(m, r) * r
  have hmpos : 0 < m := by omega
  have h2 : 2 * Nat.choose (m - 1) (r - 1) * m ≤ Nat.choose m r * m := by
    calc 2 * Nat.choose (m - 1) (r - 1) * m = 2 * (m * Nat.choose (m - 1) (r - 1)) := by ring
      _ = 2 * (Nat.choose m r * r) := by rw [key]
      _ = Nat.choose m r * (2 * r) := by ring
      _ ≤ Nat.choose m r * m := Nat.mul_le_mul_left _ hm
  exact Nat.le_of_mul_le_mul_right h2 hmpos

/-- `C(n - k, w - k) 2^k ≤ C(n, w)` for `k ≤ w`, `2w < n`. -/
private lemma choose_mul_pow_le (n w : ℕ) (hw : 2 * w < n) :
    ∀ k : ℕ, k ≤ w → Nat.choose (n - k) (w - k) * 2 ^ k ≤ Nat.choose n w := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := two_choose_pred_le (n - k) (w - k) (by omega) (by omega)
    have e1 : n - k - 1 = n - (k + 1) := by omega
    have e2 : w - k - 1 = w - (k + 1) := by omega
    rw [e1, e2] at h2
    calc Nat.choose (n - (k + 1)) (w - (k + 1)) * 2 ^ (k + 1)
        = 2 * Nat.choose (n - (k + 1)) (w - (k + 1)) * 2 ^ k := by ring
      _ ≤ Nat.choose (n - k) (w - k) * 2 ^ k := Nat.mul_le_mul_right _ h2
      _ ≤ Nat.choose n w := h1

/-- For a squarefree `N`, the divisors with `ω = w` are in bijection with the `w`-subsets of the prime factors. -/
private lemma card_divisors_eq (N w : ℕ) (hN : Squarefree N) :
    ((Nat.divisors N).filter fun d => d.primeFactors.card = w).card =
      (N.primeFactors.powersetCard w).card := by
  have hN0 : N ≠ 0 := hN.ne_zero
  refine Finset.card_nbij' (fun d => d.primeFactors) (fun s => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_setOf_eq] at hd
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Nat.primeFactors_mono hd.1.1 hN0, hd.2⟩
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs
    have hprime : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs.1 hp)
    simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_setOf_eq]
    refine ⟨⟨?_, hN0⟩, ?_⟩
    · calc ∏ p ∈ s, p ∣ ∏ p ∈ N.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs.1
        _ = N := Nat.prod_primeFactors_of_squarefree hN
    · rw [Nat.primeFactors_prod hprime]; exact hs.2
  · intro d hd
    simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_setOf_eq] at hd
    exact Nat.prod_primeFactors_of_squarefree (hN.squarefree_of_dvd hd.1.1)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hs.1 hp)

/-- The multiples of `g` among them correspond to the `w`-subsets containing the prime factors of `g`. -/
private lemma card_divisors_dvd_eq (N w g : ℕ) (hN : Squarefree N) (hg : g ∣ N) :
    ((Nat.divisors N).filter fun d => d.primeFactors.card = w ∧ g ∣ d).card =
      ((N.primeFactors.powersetCard w).filter fun s => g.primeFactors ⊆ s).card := by
  have hN0 : N ≠ 0 := hN.ne_zero
  have hgsq : Squarefree g := hN.squarefree_of_dvd hg
  have hg0 : g ≠ 0 := hgsq.ne_zero
  refine Finset.card_nbij' (fun d => d.primeFactors) (fun s => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_setOf_eq] at hd
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq]
    have hd0 : d ≠ 0 := by
      rintro rfl; exact hN0 (Nat.eq_zero_of_zero_dvd hd.1.1)
    exact ⟨⟨Nat.primeFactors_mono hd.1.1 hN0, hd.2.1⟩, Nat.primeFactors_mono hd.2.2 hd0⟩
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq] at hs
    have hprime : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs.1.1 hp)
    simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_setOf_eq]
    refine ⟨⟨?_, hN0⟩, ?_, ?_⟩
    · calc ∏ p ∈ s, p ∣ ∏ p ∈ N.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs.1.1
        _ = N := Nat.prod_primeFactors_of_squarefree hN
    · rw [Nat.primeFactors_prod hprime]; exact hs.1.2
    · calc g = ∏ p ∈ g.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hgsq).symm
        _ ∣ ∏ p ∈ s, p := Finset.prod_dvd_prod_of_subset _ _ _ hs.2
  · intro d hd
    simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_setOf_eq] at hd
    exact Nat.prod_primeFactors_of_squarefree (hN.squarefree_of_dvd hd.1.1)
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq] at hs
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hs.1.1 hp)

/-- The `w`-subsets of `S` containing `G ⊆ S` number at most `C(|S| - |G|, w - |G|)`. -/
private lemma card_filter_superset_le (S G : Finset ℕ) (hG : G ⊆ S) (w : ℕ) :
    ((S.powersetCard w).filter fun s => G ⊆ s).card ≤ Nat.choose (S.card - G.card) (w - G.card) := by
  rw [← Finset.card_sdiff_of_subset hG, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun s => s \ G) ?_ ?_
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq] at hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hs.1.1 le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hs.2, hs.1.2]
  · intro s hs t ht hst
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq] at hs ht
    have h1 : s = (s \ G) ∪ G := (Finset.sdiff_union_of_subset hs.2).symm
    have h2 : t = (t \ G) ∪ G := (Finset.sdiff_union_of_subset ht.2).symm
    simp only at hst
    rw [h1, h2, hst]

end PaDivDensity

open PaDivDensity in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_divdensity (N w : ℕ) (hN : Squarefree N) (hw : 2 * w < N.primeFactors.card)
    (g : ℕ) (hg : g ∣ N) :
    (((Nat.divisors N).filter fun d => d.primeFactors.card = w ∧ g ∣ d).card : ℝ) ≤
      (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) / 2 ^ g.primeFactors.card := by
  have hN0 : N ≠ 0 := hN.ne_zero
  have hGS : g.primeFactors ⊆ N.primeFactors := Nat.primeFactors_mono hg hN0
  rw [card_divisors_dvd_eq N w g hN hg, card_divisors_eq N w hN, Finset.card_powersetCard]
  set n := N.primeFactors.card
  set k := g.primeFactors.card
  rw [le_div_iff₀ (by positivity)]
  by_cases hk : k ≤ w
  · have h1 := card_filter_superset_le N.primeFactors g.primeFactors hGS w
    have h2 := choose_mul_pow_le n w hw k hk
    have h3 : ((N.primeFactors.powersetCard w).filter fun s => g.primeFactors ⊆ s).card * 2 ^ k ≤
        Nat.choose n w :=
      le_trans (Nat.mul_le_mul_right _ h1) h2
    exact_mod_cast h3
  · have hempty : ((N.primeFactors.powersetCard w).filter fun s => g.primeFactors ⊆ s) = ∅ := by
      apply Finset.filter_false_of_mem
      intro s hs hsub
      rw [Finset.mem_powersetCard] at hs
      have := Finset.card_le_card hsub
      omega
    rw [hempty, Finset.card_empty]
    simp
