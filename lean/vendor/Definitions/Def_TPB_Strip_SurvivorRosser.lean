/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Strip_SurvivorRosser`, Prove2Me definition b6e1525e-2609-5e0a-8300-24c889d45555
  https://prove2.me/api/v1/definitions/b6e1525e-2609-5e0a-8300-24c889d45555
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:39 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_Strip_SurvivorSpec
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Real

section
namespace Strip.Survivor
open Finset Real Filter Classical
noncomputable section
def small (X : ℕ) := (Icc 3 (2*X+2)).filter fun q => q.Prime ∧ q^11 ≤ (2*X+2)^3
def modulus (s : Finset ℕ) := ∏ q ∈ s, q
def headAt (s : Finset ℕ) (q : ℕ) := s.filter (q ≤ ·)
def sign (s : Finset ℕ) : ℝ := if Even s.card then 1 else -1
def stop (X : ℕ) (D : Finset ℕ → ℝ) (t : Finset ℕ) (q : ℕ) : Prop :=
  (modulus t * q^2)^8 ≤ (2*X+2)^5 ∧ ((modulus t * q^2 : ℕ):ℝ) ≤ D t
def valid (X : ℕ) (D : Finset ℕ → ℝ) (s : Finset ℕ) : Prop :=
  ∀ q ∈ s, Even (headAt s q).card → stop X D (headAt s q) q
def sets (X : ℕ) (D : Finset ℕ → ℝ) := (small X).powerset.filter (valid X D)
def active (X : ℕ) (D : Finset ℕ → ℝ) (p : ℕ) :=
  (sets X D).filter fun s => modulus s ∣ p+2
def toggle (r : ℕ) (s : Finset ℕ) := if r ∈ s then s.erase r else insert r s
variable {X p q r : ℕ} {D : Finset ℕ → ℝ} {s : Finset ℕ}
theorem part (m : s ∈ sets X D) : s ⊆ small X :=
  mem_powerset.mp (mem_filter.mp m).1
theorem prime (m : s ∈ sets X D) (h : q ∈ s) : q.Prime :=
  (mem_filter.mp (part m h)).2.1
theorem pos (m : s ∈ sets X D) : 0 < modulus s :=
  prod_pos (fun _ h => (prime m h).pos)
theorem factors (m : s ∈ sets X D) : (modulus s).primeFactors = s :=
  Nat.primeFactors_prod (fun _ h => prime m h)
theorem divides (m : s ∈ active X D p) (hq : q ∈ s) : q ∣ p+2 :=
  (dvd_prod_of_mem (fun i => i) hq).trans (mem_filter.mp m).2
theorem least (m : s ∈ active X D p) (hq : q ∈ s) : (p+2).minFac ≤ q :=
  Nat.minFac_le_of_dvd (prime (mem_filter.mp m).1 hq).two_le (divides m hq)
theorem least_mem (b : p ≤ 2*X) (o : Odd p) (h : ¬keep X p) :
    (p+2).minFac ∈ small X := by
  have pr := Nat.minFac_prime (show p+2 ≠ 1 by omega)
  have gt : 3 ≤ (p+2).minFac := by
    have dv := Nat.minFac_dvd (p+2)
    have ne : (p+2).minFac ≠ 2 := by
      intro eq
      rw [eq] at dv
      obtain ⟨k,hk⟩ := o
      omega
    have := pr.two_le
    omega
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨gt,?_⟩,pr,le_of_not_gt h⟩
  exact (Nat.le_of_dvd (by omega : 0 < p+2) (Nat.minFac_dvd _)).trans (by omega)
theorem toggle_injective (r : ℕ) : Function.Injective (toggle r) := by
  apply Function.Involutive.injective
  intro s
  by_cases h : r ∈ s
  · simp [toggle,h,insert_erase h]
  · simp [toggle,h]
theorem head_erase (h : r < q) :
    headAt (s.erase r) q = headAt s q := by
  ext a
  simp only [headAt,mem_filter,mem_erase]
  by_cases m : a ∈ s <;> simp [m]
  omega
theorem head_insert (h : r < q) :
    headAt (insert r s) q = headAt s q := by
  ext a
  simp only [headAt,mem_filter,mem_insert]
  by_cases m : a ∈ s <;> simp [m]
  omega
theorem whole (h : ∀ q ∈ s, r ≤ q) : headAt s r = s :=
  filter_eq_self.mpr h
theorem erase_valid (m : s ∈ sets X D) (l : ∀ q ∈ s, r ≤ q) :
    s.erase r ∈ sets X D := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) (part m)),?_⟩
  intro q hq
  obtain ⟨ne,mem⟩ := mem_erase.mp hq
  rw [head_erase (lt_of_le_of_ne (l _ mem) ne.symm)]
  exact (mem_filter.mp m).2 q mem
theorem toggle_active (m : s ∈ active X D p) (even : Even s.card)
    (mem : (p+2).minFac ∈ small X) :
    toggle (p+2).minFac s ∈ active X D p ∧ ¬Even (toggle (p+2).minFac s).card := by
  let r := (p+2).minFac
  have l : ∀ q ∈ s, r ≤ q := fun _ h => least m h
  obtain ⟨hs,dv⟩ := mem_filter.mp m
  change toggle r s ∈ _ ∧ ¬Even (toggle r s).card
  unfold toggle
  split
  next hr =>
    have e : modulus (s.erase r) * r = modulus s := prod_erase_mul _ (fun i => i) hr
    have d : modulus (s.erase r) ∣ p+2 :=
      (show modulus (s.erase r) ∣ modulus s by rw [← e]; exact dvd_mul_right _ _).trans dv
    refine ⟨mem_filter.mpr ⟨erase_valid hs l,d⟩, ?_⟩
    rwa [←Nat.even_add_one,card_erase_add_one hr]
  next hr =>
    have cop : r.Coprime (modulus s) := by
      have pr := (mem_filter.mp mem).2.1
      apply pr.coprime_iff_not_dvd.mpr
      intro e
      have a := Nat.mem_primeFactors.mpr ⟨pr,e,(pos hs).ne'⟩
      rw [factors hs] at a
      exact hr a
    have d : modulus (insert r s) ∣ p+2 := by
      rw [modulus,prod_insert hr]
      exact cop.mul_dvd_of_dvd_of_dvd (Nat.minFac_dvd _) dv
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset mem (part hs)),?_⟩,d⟩,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · rw [whole (by simpa only [forall_mem_insert,le_refl,true_and] using l),
          card_insert_of_notMem hr, Nat.even_add_one]
        exact fun h => False.elim (h even)
      · rw [head_insert (lt_of_le_of_ne (l q hq) (by rintro rfl; contradiction))]
        exact (mem_filter.mp hs).2 _ hq
    · rwa [card_insert_of_notMem hr,Nat.even_add_one,not_not]
theorem difference (I : Finset (Finset ℕ)) :
    ∑ s ∈ I, sign s = ((I.filter (fun s => Even s.card)).card:ℝ)
      - (I.filter (fun s => ¬Even s.card)).card := by
  unfold sign
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring
theorem row (b : p ≤ 2*X) (o : Odd p) :
    ∑ s ∈ active X D p, sign s ≤ if keep X p then 1 else 0 := by
  rw [difference]
  split
  next h =>
    have sub : (active X D p).filter (fun s => Even s.card) ⊆ {∅} := by
      intro s hs
      have m := (mem_filter.mp hs).1
      rw [mem_singleton]
      by_contra bad
      obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr bad
      have a := (mem_filter.mp (part (mem_filter.mp m).1 hq)).2.2
      exact (not_le.mpr h) ((Nat.pow_le_pow_left (least m hq) 11).trans a)
    apply (sub_le_self _ (Nat.cast_nonneg _)).trans
    exact_mod_cast (card_le_card sub).trans (card_singleton _).le
  next h =>
    apply sub_nonpos.mpr
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (toggle (p+2).minFac) _ (toggle_injective _).injOn
    intro s hs
    obtain ⟨m,a⟩ := mem_filter.mp hs
    exact mem_filter.mpr (toggle_active m a (least_mem b o h))
end
end Strip.Survivor
end
