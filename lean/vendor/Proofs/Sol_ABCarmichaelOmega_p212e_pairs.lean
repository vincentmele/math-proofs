/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212e_pairs`, Prove2Me theorem c5710baa-7f7f-5ae2-95bd-751ba7821cdb
  https://prove2.me/theorems/c5710baa-7f7f-5ae2-95bd-751ba7821cdb
Submission 9cc8a6de-48bb-4a0e-a697-ab1048d21b4e by vincentmele,
  submitted 2026-12-25 01:02 UTC, accepted 2026-12-25 01:03 UTC.
Statement by vincentmele, published 2026-12-25 00:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 01:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212e_pairs`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

private theorem p212e_pairs_main (c : ℕ) (a u v : ℤ) (M₀ : ℕ) (x : ℝ) (R : ℕ) (P' : Finset ℕ) {k : ℕ}
    (qs : Fin k → ℕ) (hqs : Function.Injective qs) (L' : ℕ) (g : ℤ)
    (hP' : ∀ p ∈ P', p.Prime) (hq : ∀ j, (qs j).Prime) (hdisj : ∀ j, qs j ∉ P')
    (hr : ∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) →
      Real.sqrt x < r ∧ (r : ℝ) ≤ x ∧ Int.gcd ((c : ℤ) * r - a) (u * v) = 1 ∧
        (((c : ℤ) * r - a) ∣ (L' : ℤ)))
    (hM : M₀ ∣ L') (hg : (L' : ℤ) ∣ v * g - u) :
    ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L') = (g : ZMod L') ∧
          BK.1.card + BK.2.card = R)).card : ℕ) : ℝ) ≤
      ((exactOmegaSet c a u v M₀ x R).ncard : ℝ) := by
  classical
  set S := (P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L') = (g : ZMod L') ∧
          BK.1.card + BK.2.card = R) with hSdef
  have hS : ∀ BK ∈ S, BK.1 ⊆ P' ∧
       ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L') = (g : ZMod L') ∧
       BK.1.card + BK.2.card = R := by
    intro BK hBK
    rw [hSdef, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hBK
    exact ⟨hBK.1.1, hBK.2⟩
  have hfin : (exactOmegaSet c a u v M₀ x R).Finite := by
    refine (Set.finite_Iic (⌊x⌋₊ ^ R)).subset ?_
    intro n hn
    obtain ⟨hsq, hcard, hpf⟩ := hn
    have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
    have hle : ∏ p ∈ n.primeFactors, p ≤ ⌊x⌋₊ ^ n.primeFactors.card :=
      Finset.prod_le_pow_card _ _ _ (fun p hp => Nat.le_floor (hpf p hp).2.1)
    rw [hprod, hcard] at hle
    exact hle
  let ψ : Finset ℕ × Finset (Fin k) → ℕ := fun BK => (∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j
  have hprodq : ∀ K : Finset (Fin k), ∏ j ∈ K, qs j = ∏ r ∈ K.image qs, r := fun K =>
    (Finset.prod_image (f := fun r : ℕ => r) (fun i _ j _ h => hqs h)).symm
  have hdisjB : ∀ BK ∈ S, Disjoint BK.1 (BK.2.image qs) := by
    intro BK hBK
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hr2
    exact hdisj j ((hS BK hBK).1 hr1)
  have hψ : ∀ BK ∈ S, ψ BK = ∏ r ∈ BK.1 ∪ BK.2.image qs, r := by
    intro BK hBK
    simp only [ψ]
    rw [Finset.prod_union (hdisjB BK hBK), hprodq]
  have hRprime : ∀ BK ∈ S, ∀ r ∈ BK.1 ∪ BK.2.image qs, r.Prime := by
    intro BK hBK r hr'
    rcases Finset.mem_union.1 hr' with h | h
    · exact hP' r ((hS BK hBK).1 h)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h
      exact hq j
  have hpf : ∀ BK ∈ S, (ψ BK).primeFactors = BK.1 ∪ BK.2.image qs := by
    intro BK hBK
    rw [hψ BK hBK]
    exact Nat.primeFactors_prod (hRprime BK hBK)
  have hmaps : ∀ BK ∈ (S : Set (Finset ℕ × Finset (Fin k))), ψ BK ∈ (exactOmegaSet c a u v M₀ x R) := by
    intro BK hBK
    have hBK' : BK ∈ S := hBK
    obtain ⟨hsub, hmod, hcardR⟩ := hS BK hBK'
    refine ⟨?_, ?_, ?_⟩
    · rw [hψ BK hBK']
      refine Finset.squarefree_prod_of_pairwise_isCoprime (f := fun r : ℕ => r) ?_ ?_
      · intro i hi j hj hij
        have hip := hRprime BK hBK' i hi
        have hjp := hRprime BK hBK' j hj
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes hip hjp).2 hij)
      · intro i hi
        exact (hRprime BK hBK' i hi).squarefree
    · rw [hpf BK hBK', Finset.card_union_of_disjoint (hdisjB BK hBK'),
        Finset.card_image_of_injective _ hqs]
      exact hcardR
    · intro p hp
      rw [hpf BK hBK'] at hp
      have hpr : p ∈ P' ∨ ∃ j, qs j = p := by
        rcases Finset.mem_union.1 hp with h | h
        · exact Or.inl (hsub h)
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h
          exact Or.inr ⟨j, hj⟩
      obtain ⟨hB1, hB2, hgcd, hdv⟩ := hr p hpr
      refine ⟨hB1, hB2, hgcd, ?_⟩
      have h1 : (L' : ℤ) ∣ g - ((ψ BK : ℕ) : ℤ) := by
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((ψ BK : ℕ) : ℤ) g L').1 (by
          rw [Int.cast_natCast]; exact hmod)
        exact this
      have h2 : (L' : ℤ) ∣ v * ((ψ BK : ℕ) : ℤ) - u := by
        have e : v * ((ψ BK : ℕ) : ℤ) - u = (v * g - u) - v * (g - ((ψ BK : ℕ) : ℤ)) := by ring
        rw [e]
        exact dvd_sub hg (dvd_mul_of_dvd_right h1 v)
      have h3 : Nat.lcm M₀ ((c : ℤ) * p - a).natAbs ∣ L' := by
        apply Nat.lcm_dvd hM
        have := Int.natAbs_dvd_natAbs.2 hdv
        simpa using this
      exact (Int.natCast_dvd_natCast.2 h3).trans h2
  have hinj : Set.InjOn ψ (S : Set (Finset ℕ × Finset (Fin k))) := by
    intro BK hBK BK' hBK' heq
    have hBK1 : BK ∈ S := hBK
    have hBK2 : BK' ∈ S := hBK'
    have hU : BK.1 ∪ BK.2.image qs = BK'.1 ∪ BK'.2.image qs := by
      rw [← hpf BK hBK1, ← hpf BK' hBK2, heq]
    have hrecB : ∀ BK ∈ S, BK.1 = (BK.1 ∪ BK.2.image qs).filter (fun r => r ∈ P') := by
      intro BK hBK
      ext r
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro hr1; exact ⟨Or.inl hr1, (hS BK hBK).1 hr1⟩
      · rintro ⟨hr1 | hr1, hrP⟩
        · exact hr1
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hr1
          exact absurd hrP (hdisj j)
    have hrecK : ∀ BK ∈ S, BK.2 = Finset.univ.filter (fun j => qs j ∈ BK.1 ∪ BK.2.image qs) := by
      intro BK hBK
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hj; exact Or.inr (Finset.mem_image_of_mem _ hj)
      · rintro (h | h)
        · exact absurd ((hS BK hBK).1 h) (hdisj j)
        · obtain ⟨j', hj', hjj⟩ := Finset.mem_image.1 h
          have := hqs hjj
          rw [← this]; exact hj'
    refine Prod.ext ?_ ?_
    · rw [hrecB BK hBK1, hrecB BK' hBK2, hU]
    · rw [hrecK BK hBK1, hrecK BK' hBK2, hU]
  have hle : (S : Set (Finset ℕ × Finset (Fin k))).ncard ≤ (exactOmegaSet c a u v M₀ x R).ncard :=
    Set.ncard_le_ncard_of_injOn ψ hmaps hinj hfin
  rw [Set.ncard_coe_finset] at hle
  exact_mod_cast hle

end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212e_pairs (c : ℕ) (a u v : ℤ) (M₀ : ℕ) (x : ℝ) (R : ℕ) (P' : Finset ℕ) {k : ℕ}
    (qs : Fin k → ℕ) (hqs : Function.Injective qs) (L' : ℕ) (g : ℤ)
    (hP' : ∀ p ∈ P', p.Prime) (hq : ∀ j, (qs j).Prime) (hdisj : ∀ j, qs j ∉ P')
    (hr : ∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) →
      Real.sqrt x < r ∧ (r : ℝ) ≤ x ∧ Int.gcd ((c : ℤ) * r - a) (u * v) = 1 ∧
        (((c : ℤ) * r - a) ∣ (L' : ℤ)))
    (hM : M₀ ∣ L') (hg : (L' : ℤ) ∣ v * g - u) :
    ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L') = (g : ZMod L') ∧
          BK.1.card + BK.2.card = R)).card : ℕ) : ℝ) ≤
      ((exactOmegaSet c a u v M₀ x R).ncard : ℝ) :=
  p212e_pairs_main c a u v M₀ x R P' qs hqs L' g hP' hq hdisj hr hM hg
