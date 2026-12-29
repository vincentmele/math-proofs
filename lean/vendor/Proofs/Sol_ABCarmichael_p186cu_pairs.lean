/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cu_pairs`, Prove2Me theorem 4f158828-dacd-5166-9a38-22a348d98233
  https://prove2.me/theorems/4f158828-dacd-5166-9a38-22a348d98233
Submission 08cbc07b-cfbe-4dab-b639-ce671f13e6df by vincentmele,
  submitted 2026-12-23 07:51 UTC, accepted 2026-12-23 07:52 UTC.
Statement by vincentmele, published 2026-12-23 07:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:52 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cu_pairs`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186cu_pairs_nat (Fn : ℕ) (hF : 0 < Fn) (I : Finset ℕ) (hI : ∀ m ∈ I, 1 ≤ m) (Nn : ℕ)
    (x β : ℝ) (hN : ∀ m ∈ I, ∀ n : ℕ, m * n = Fn → n ≤ Nn)
    (Ls : Finset ℕ) (hLs : ∀ ℓ : ℕ, ℓ.Prime → x ^ β < ℓ → ℓ ≤ Nn → ℓ ∈ Ls) :
    (I.filter (fun m : ℕ => m ∣ Fn ∧ ∃ ℓ ∈ Fn.primeFactors, x ^ β < ℓ ∧ m * ℓ ∣ Fn)).card ≤
      ∑ ℓ ∈ Ls, ((Finset.Icc 1 Nn).filter (fun n : ℕ => ℓ ∣ n ∧ n ∣ Fn ∧ ∃ m ∈ I, m * n = Fn)).card := by
  classical
  have hsub : I.filter (fun m : ℕ => m ∣ Fn ∧ ∃ ℓ ∈ Fn.primeFactors, x ^ β < ℓ ∧ m * ℓ ∣ Fn) ⊆
      Ls.biUnion (fun ℓ => (I.filter (fun m : ℕ => m * ℓ ∣ Fn))) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmI, hd, ℓ, hℓ, hℓx, hmℓ⟩ := hm
    rw [Finset.mem_biUnion]
    refine ⟨ℓ, ?_, Finset.mem_filter.mpr ⟨hmI, hmℓ⟩⟩
    rw [Nat.mem_primeFactors] at hℓ
    obtain ⟨k, hk⟩ := hmℓ
    have hm1 := hI m hmI
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; simp at hk; omega
      · exact h
    have hle := hN m hmI (ℓ * k) (by rw [hk]; ring)
    have : ℓ ≤ ℓ * k := Nat.le_mul_of_pos_right _ hk0
    exact hLs ℓ hℓ.1 hℓx (le_trans this hle)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Ls) (t := fun ℓ => (I.filter (fun m : ℕ => m * ℓ ∣ Fn)))
  refine le_trans h1 (le_trans h2 (Finset.sum_le_sum ?_))
  intro ℓ _
  apply Finset.card_le_card_of_injOn (fun m => Fn / m)
  · intro m hm
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hm
    obtain ⟨hmI, k, hk⟩ := hm
    have hm1 := hI m hmI
    have hdiv : Fn / m = ℓ * k := by
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; simp at hk; omega
      · exact h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc]
    have hn : m * (ℓ * k) = Fn := by rw [hk]; ring
    refine ⟨⟨?_, hN m hmI _ (by rw [hdiv]; exact hn)⟩, ?_, ?_, m, hmI, ?_⟩
    · rw [hdiv]
      have : 0 < ℓ := by
        rcases Nat.eq_zero_or_pos ℓ with h | h
        · rw [h] at hk; simp at hk; omega
        · exact h
      exact Nat.mul_pos this hk0
    · rw [hdiv]; exact Dvd.intro _ rfl
    · rw [hdiv]; exact ⟨m, by rw [← hn]; ring⟩
    · rw [hdiv, ← hn]
  · intro m hm m' hm' he
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hm hm'
    have d1 : m ∣ Fn := Dvd.dvd.trans (Dvd.intro _ rfl) hm.2
    have d2 : m' ∣ Fn := Dvd.dvd.trans (Dvd.intro _ rfl) hm'.2
    have e1 := Nat.div_div_self d1 (by omega)
    have e2 := Nat.div_div_self d2 (by omega)
    simp only at he
    rw [← e1, ← e2, he]

private theorem p186cu_pairs_aux (c : ℕ) (a : ℤ) (P I : Finset ℕ) (Nn : ℕ) (x β : ℝ)
    (hP : ∀ p ∈ P, a < (c : ℤ) * p) (hI : ∀ m ∈ I, 1 ≤ m)
    (hN : ∀ p ∈ P, ∀ m ∈ I, ∀ n : ℕ, (m : ℤ) * n = (c : ℤ) * p - a → n ≤ Nn)
    (Ls : Finset ℕ) (hLs : ∀ ℓ : ℕ, ℓ.Prime → x ^ β < ℓ → ℓ ≤ Nn → ℓ ∈ Ls) :
    ∑ p ∈ P, (((I.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧
        ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧ (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) ≤
      ∑ ℓ ∈ Ls, ∑ n ∈ (Finset.Icc 1 Nn).filter (fun n : ℕ => ℓ ∣ n),
        (((P.filter (fun p : ℕ => (n : ℤ) ∣ (c : ℤ) * p - a ∧
          ∃ m ∈ I, (m : ℤ) * n = (c : ℤ) * p - a)).card : ℕ) : ℝ) := by
  classical
  have hpt : ∀ p ∈ P, (((I.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧
        ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧ (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) ≤
      ∑ ℓ ∈ Ls, (((Finset.Icc 1 Nn).filter (fun n : ℕ => ℓ ∣ n ∧ (n : ℤ) ∣ (c : ℤ) * p - a ∧
          ∃ m ∈ I, (m : ℤ) * n = (c : ℤ) * p - a)).card : ℝ) := by
    intro p hp
    set F : ℤ := (c : ℤ) * p - a with hF
    have hFpos : 0 < F := by have := hP p hp; rw [hF]; linarith
    set Fn : ℕ := F.toNat with hFn
    have hFnF : (Fn : ℤ) = F := Int.toNat_of_nonneg hFpos.le
    have hFn0 : 0 < Fn := by omega
    have hna : F.natAbs = Fn := by omega
    have e1 : ∀ m : ℕ, (m : ℤ) ∣ F ↔ m ∣ Fn := by
      intro m; rw [← hFnF]; exact Int.natCast_dvd_natCast
    have e2 : ∀ m ℓ : ℕ, (m : ℤ) * ℓ ∣ F ↔ m * ℓ ∣ Fn := by
      intro m ℓ; rw [← hFnF]; exact_mod_cast Int.natCast_dvd_natCast (m := m * ℓ) (n := Fn)
    have e3 : ∀ m n : ℕ, (m : ℤ) * n = F ↔ m * n = Fn := by
      intro m n; rw [← hFnF]; exact_mod_cast Iff.rfl
    have key := p186cu_pairs_nat Fn hFn0 I hI Nn x β
      (fun m hm n hmn => hN p hp m hm n ((e3 m n).mpr hmn)) Ls hLs
    have hl : (I.filter (fun m : ℕ => (m : ℤ) ∣ F ∧
        ∃ ℓ ∈ F.natAbs.primeFactors, x ^ β < ℓ ∧ (m : ℤ) * ℓ ∣ F)) =
        I.filter (fun m : ℕ => m ∣ Fn ∧ ∃ ℓ ∈ Fn.primeFactors, x ^ β < ℓ ∧ m * ℓ ∣ Fn) := by
      apply Finset.filter_congr
      intro m _
      rw [e1, hna]
      constructor
      · rintro ⟨h1, ℓ, h2, h3, h4⟩; exact ⟨h1, ℓ, h2, h3, (e2 m ℓ).mp h4⟩
      · rintro ⟨h1, ℓ, h2, h3, h4⟩; exact ⟨h1, ℓ, h2, h3, (e2 m ℓ).mpr h4⟩
    have hr : ∀ ℓ : ℕ, ((Finset.Icc 1 Nn).filter (fun n : ℕ => ℓ ∣ n ∧ (n : ℤ) ∣ F ∧
          ∃ m ∈ I, (m : ℤ) * n = F)) =
        ((Finset.Icc 1 Nn).filter (fun n : ℕ => ℓ ∣ n ∧ n ∣ Fn ∧ ∃ m ∈ I, m * n = Fn)) := by
      intro ℓ
      apply Finset.filter_congr
      intro n _
      rw [e1]
      constructor
      · rintro ⟨h1, h2, m, h3, h4⟩; exact ⟨h1, h2, m, h3, (e3 m n).mp h4⟩
      · rintro ⟨h1, h2, m, h3, h4⟩; exact ⟨h1, h2, m, h3, (e3 m n).mpr h4⟩
    rw [hl]
    simp_rw [hr]
    exact_mod_cast key
  refine le_trans (Finset.sum_le_sum hpt) ?_
  rw [Finset.sum_comm]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro ℓ _
  simp_rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : ℓ ∣ n
  · simp [h]
  · simp [h]

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cu_pairs (c : ℕ) (a : ℤ) (P I : Finset ℕ) (Nn : ℕ) (x β : ℝ)
    (hP : ∀ p ∈ P, a < (c : ℤ) * p) (hI : ∀ m ∈ I, 1 ≤ m)
    (hN : ∀ p ∈ P, ∀ m ∈ I, ∀ n : ℕ, (m : ℤ) * n = (c : ℤ) * p - a → n ≤ Nn)
    (Ls : Finset ℕ) (hLs : ∀ ℓ : ℕ, ℓ.Prime → x ^ β < ℓ → ℓ ≤ Nn → ℓ ∈ Ls) :
    ∑ p ∈ P, (((I.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧
        ∃ ℓ ∈ ((c : ℤ) * p - a).natAbs.primeFactors, x ^ β < ℓ ∧ (m : ℤ) * ℓ ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) ≤
      ∑ ℓ ∈ Ls, ∑ n ∈ (Finset.Icc 1 Nn).filter (fun n : ℕ => ℓ ∣ n),
        (((P.filter (fun p : ℕ => (n : ℤ) ∣ (c : ℤ) * p - a ∧
          ∃ m ∈ I, (m : ℤ) * n = (c : ℤ) * p - a)).card : ℕ) : ℝ) :=
  p186cu_pairs_aux c a P I Nn x β hP hI hN Ls hLs
