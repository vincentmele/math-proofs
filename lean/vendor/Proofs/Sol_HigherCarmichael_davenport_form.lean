/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.davenport_form`, Prove2Me theorem 0f96e101-0635-5b44-b792-7133e6b7adca
  https://prove2.me/theorems/0f96e101-0635-5b44-b792-7133e6b7adca
Submission 90fd1fef-e930-4c43-903e-4fece1eb30b6 by vincentmele,
  submitted 2026-12-24 16:50 UTC, accepted 2026-12-24 17:00 UTC.
Statement by vincentmele, published 2026-12-24 16:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:00 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_davenport_form`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_davenport_bound
import Theorems.Thm_HigherCarmichael_howe_construction
open Real Filter
open scoped Topology

namespace HigherCarmichael

/-- A set `S` of integers prime to `L`, with at least `λ(L)(1 + log φ(L))` elements, contains a non-empty
subset whose product is `≡ 1 (mod L)`. -/
private lemma dform_zerosum (L : ℕ) [NeZero L] (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Coprime p L)
    (hk : (Monoid.exponent (ZMod L)ˣ : ℝ) * (1 + Real.log (Nat.totient L)) ≤ (S.card : ℝ)) :
    ∃ J ⊆ S, J.Nonempty ∧ (∏ p ∈ J, p) ≡ 1 [MOD L] := by
  classical
  let e := S.equivFin
  have hk' : (Monoid.exponent (ZMod L)ˣ : ℝ) *
      (1 + Real.log (Fintype.card (ZMod L)ˣ)) ≤ ((S.card : ℕ) : ℝ) := by
    rw [ZMod.card_units_eq_totient L]; exact hk
  let s : Fin S.card → (ZMod L)ˣ := fun i => ZMod.unitOfCoprime (e.symm i : ℕ) (hS _ (e.symm i).2)
  obtain ⟨I, hI, hprod⟩ := HigherCarmichael.davenport_bound S.card hk' s
  have hinj : Function.Injective (fun i : Fin S.card => ((e.symm i : S) : ℕ)) := by
    intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  refine ⟨I.image (fun i : Fin S.card => ((e.symm i : S) : ℕ)), ?_, hI.image _, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact (e.symm i).2
  · rw [Finset.prod_image (fun a _ b _ h => hinj h)]
    have h1 : (((∏ i ∈ I, ((e.symm i : S) : ℕ) : ℕ)) : ZMod L) = 1 := by
      have := congrArg (fun u : (ZMod L)ˣ => (u : ZMod L)) hprod
      simpa [s, Nat.cast_prod, ZMod.coe_unitOfCoprime] using this
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using h1

/-- Two disjoint-or-not subsets: a subset with at least two elements. -/
private lemma dform_two (L : ℕ) [NeZero L] (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Coprime p L)
    (hx : 1 ≤ (Monoid.exponent (ZMod L)ˣ : ℝ) * (1 + Real.log (Nat.totient L)))
    (hk : 2 * ((Monoid.exponent (ZMod L)ˣ : ℝ) * (1 + Real.log (Nat.totient L))) < (S.card : ℝ)) :
    ∃ J ⊆ S, 2 ≤ J.card ∧ (∏ p ∈ J, p) ≡ 1 [MOD L] := by
  classical
  obtain ⟨I, hIS, hIne, hI⟩ := dform_zerosum L S hS (by linarith)
  by_cases h2 : 2 ≤ I.card
  · exact ⟨I, hIS, h2, hI⟩
  · have h1 : I.card = 1 := by
      have := hIne.card_pos; omega
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
    have hp : p ∈ S := hIS (Finset.mem_singleton_self p)
    have hcard : ((S.erase p).card : ℝ) = (S.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hp, Nat.cast_sub (Finset.card_pos.2 ⟨p, hp⟩)]; simp
    obtain ⟨I', hI'S, hI'ne, hI'⟩ := dform_zerosum L (S.erase p)
      (fun q hq => hS q (Finset.mem_of_mem_erase hq)) (by rw [hcard]; linarith)
    have hdisj : Disjoint {p} I' := by
      rw [Finset.disjoint_singleton_left]
      intro hpI; exact (Finset.notMem_erase p S) (hI'S hpI)
    refine ⟨{p} ∪ I', ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_union.1 hq with hq | hq
      · exact hIS hq
      · exact Finset.mem_of_mem_erase (hI'S hq)
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      have := hI'ne.card_pos; omega
    · rw [Finset.prod_union hdisj]
      have := Nat.ModEq.mul hI hI'
      simpa using this

end HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_davenport_form
    (h : ∀ N : ℕ, ∃ L : ℕ, N ≤ L ∧
      2 * (Monoid.exponent (ZMod L)ˣ : ℝ) * (1 + Real.log (Nat.totient L)) <
        ({p : ℕ | HigherCarmichael.InHoweP 3 L p}.ncard : ℝ)) :
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ HigherCarmichael.IsRigidCarmichael 3 n := by
  classical
  intro N
  obtain ⟨L, hNL, hL⟩ := h (N + 1)
  have hL1 : 1 ≤ L := by omega
  haveI : NeZero L := ⟨by omega⟩
  -- the finite set of Howe primes
  set Pf : Finset ℕ := (Finset.range (L + 2)).filter (fun p => HigherCarmichael.InHoweP 3 L p) with hPf
  have hset : {p : ℕ | HigherCarmichael.InHoweP 3 L p} = (Pf : Set ℕ) := by
    ext p
    simp only [Set.mem_setOf_eq, hPf, Finset.coe_filter, Finset.mem_range]
    constructor
    · intro hp
      refine ⟨?_, hp⟩
      have h1 := hp.2.2 1 le_rfl (by norm_num)
      have h2 : p ^ 1 - 1 ≤ L := Nat.le_of_dvd (by omega) h1
      rw [pow_one] at h2
      have := hp.1.two_le
      omega
    · exact fun hp => hp.2
  rw [hset, Set.ncard_coe_finset] at hL
  have hPcop : ∀ p ∈ Pf, Nat.Coprime p L := by
    intro p hp
    have hp' : HigherCarmichael.InHoweP 3 L p := (Finset.mem_filter.1 hp).2
    exact (Nat.Prime.coprime_iff_not_dvd hp'.1).2 hp'.2.1
  have hex : (1 : ℝ) ≤ (Monoid.exponent (ZMod L)ˣ : ℝ) := by
    have : 0 < Monoid.exponent (ZMod L)ˣ := Monoid.exponent_pos.2 Monoid.ExponentExists.of_finite
    exact_mod_cast this
  have hlog : 0 ≤ Real.log (Nat.totient L) := Real.log_nonneg (by exact_mod_cast Nat.totient_pos.2 hL1)
  have hx : 1 ≤ (Monoid.exponent (ZMod L)ˣ : ℝ) * (1 + Real.log (Nat.totient L)) := by
    nlinarith
  obtain ⟨J, hJS, hJ2, hJmod⟩ := HigherCarmichael.dform_two L Pf hPcop hx (by linarith)
  have hJprime : ∀ p ∈ J, p.Prime := fun p hp =>
    (Finset.mem_filter.1 (hJS hp)).2.1
  set n := ∏ p ∈ J, p with hn
  have hpf : n.primeFactors = J := Nat.primeFactors_prod hJprime
  have hsq : Squarefree n := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      fun p hp => (hJprime p hp).squarefree
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hJprime p hp) (hJprime q hq)).mpr hpq
  have hn0 : n ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hJprime p hp).ne_zero
  have hn1 : n ≠ 1 := by
    intro h1
    rw [h1, Nat.primeFactors_one] at hpf
    rw [← hpf] at hJ2; simp at hJ2
  have hn_gt : 1 < n := by omega
  have hCn : HigherCarmichael.InHoweC 3 L n := by
    refine ⟨hsq, hn_gt, hJmod, ?_⟩
    intro p hp
    rw [hpf] at hp
    exact (Finset.mem_filter.1 (hJS hp)).2
  have hnp : ¬ n.Prime := by
    intro hpr
    rw [hpr.primeFactors] at hpf
    rw [← hpf] at hJ2; simp at hJ2
  refine ⟨n, ?_, HigherCarmichael.howe_construction 3 L n (by norm_num) hL1 hCn hnp⟩
  -- n > N
  have hdvd : L ∣ n - 1 := (Nat.modEq_iff_dvd' (by omega)).1 hJmod.symm
  have : L ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
  omega
