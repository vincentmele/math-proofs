/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.davenport_bound`, Prove2Me theorem 614ac437-6d53-57e7-8f34-e0651771fa57
  https://prove2.me/theorems/614ac437-6d53-57e7-8f34-e0651771fa57
Submission c30aa5d8-8801-4654-a7d3-589a45c12dbb by vincentmele,
  submitted 2026-12-24 16:48 UTC, accepted 2026-12-24 16:48 UTC.
Statement by vincentmele, published 2026-12-24 16:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 16:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_davenport_bound`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
open Real Filter
open scoped Topology

namespace HigherCarmichael

/-- One greedy step: among the characters of `T`, some value `b` (a nonzero `m`-th root of unity)
of the evaluation at `x` is taken by at least a `1/m` fraction of them. -/
private lemma dav_step {A : Type} [AddCommGroup A] [Fintype A] (m : ℕ) (hm : 0 < m)
    (T : Finset (AddChar A ℂ)) (hT : ∀ ψ ∈ T, ∀ x, ψ x ^ m = 1) (x : A) :
    ∃ b : ℂ, b ≠ 0 ∧
      ((T.filter (fun ψ => ψ x ≠ b)).card : ℝ) ≤ (1 - 1 / (m : ℝ)) * T.card := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hne : T.Nonempty
  · set R : Finset ℂ := Polynomial.nthRootsFinset m (1 : ℂ) with hR
    have hRcard : R.card ≤ m := by
      rw [hR, Polynomial.nthRootsFinset_def]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
    have hRne : R.Nonempty := ⟨1, by rw [hR, Polynomial.mem_nthRootsFinset hm]; simp⟩
    have hmaps : ∀ ψ ∈ T, (fun ψ : AddChar A ℂ => ψ x) ψ ∈ R := by
      intro ψ hψ
      rw [hR, Polynomial.mem_nthRootsFinset hm]
      exact hT ψ hψ x
    obtain ⟨y, hy, hcard⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := T) (t := R) (b := (T.card : ℝ) / m) hmaps hRne (by
        rw [nsmul_eq_mul]
        have : (R.card : ℝ) ≤ m := by exact_mod_cast hRcard
        calc (R.card : ℝ) * ((T.card : ℝ) / m) ≤ m * ((T.card : ℝ) / m) := by gcongr
          _ = T.card := by field_simp)
    have hy1 : y ^ m = 1 := by
      rw [hR, Polynomial.mem_nthRootsFinset hm] at hy; exact hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hy1
      exact zero_ne_one hy1
    refine ⟨y, hy0, ?_⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := T) (fun ψ : AddChar A ℂ => ψ x = y)
    have hsum' : (((T.filter (fun ψ => ψ x = y)).card : ℕ) : ℝ) +
        ((T.filter (fun ψ => ¬ ψ x = y)).card : ℝ) = T.card := by exact_mod_cast hsum
    have : ((T.filter (fun ψ => ψ x ≠ y)).card : ℝ) = ((T.filter (fun ψ => ¬ ψ x = y)).card : ℝ) := rfl
    rw [this]
    have : (T.card : ℝ) / m ≤ ((T.filter (fun ψ => ψ x = y)).card : ℝ) := hcard
    have h2 : (1 - 1 / (m : ℝ)) * T.card = T.card - (T.card : ℝ) / m := by ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, one_ne_zero, by simp⟩

/-- The greedy algorithm on `k` elements. -/
private lemma dav_greedy {A : Type} [AddCommGroup A] [Fintype A] (m : ℕ) (hm : 0 < m)
    (hA : ∀ (ψ : AddChar A ℂ) (x : A), ψ x ^ m = 1) (g : ℕ → A) (k : ℕ) :
    ∃ a : ℕ → ℂ, (∀ j, a j ≠ 0) ∧
      (((Finset.univ : Finset (AddChar A ℂ)).filter
          (fun ψ => ∀ j < k, ψ (g j) ≠ a j)).card : ℝ)
        ≤ (1 - 1 / (m : ℝ)) ^ k * Fintype.card (AddChar A ℂ) := by
  classical
  induction k with
  | zero => exact ⟨fun _ => 1, fun _ => one_ne_zero, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha0, hcard⟩ := ih
    set T := (Finset.univ : Finset (AddChar A ℂ)).filter (fun ψ => ∀ j < k, ψ (g j) ≠ a j) with hTdef
    obtain ⟨b, hb0, hb⟩ := dav_step m hm T (fun ψ _ x => hA ψ x) (g k)
    refine ⟨fun j => if j = k then b else a j, ?_, ?_⟩
    · intro j; dsimp only; split_ifs
      · exact hb0
      · exact ha0 j
    · have hsub : (Finset.univ : Finset (AddChar A ℂ)).filter
          (fun ψ => ∀ j < k + 1, ψ (g j) ≠ (fun j => if j = k then b else a j) j)
          ⊆ T.filter (fun ψ => ψ (g k) ≠ b) := by
        intro ψ hψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
        simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun j hj => ?_, ?_⟩
        · have := hψ j (by omega)
          simpa [hj.ne] using this
        · have := hψ k (by omega)
          simpa using this
      have h1 := Finset.card_le_card hsub
      have h1' : (((Finset.univ : Finset (AddChar A ℂ)).filter
          (fun ψ => ∀ j < k + 1, ψ (g j) ≠ (fun j => if j = k then b else a j) j)).card : ℝ)
          ≤ ((T.filter (fun ψ => ψ (g k) ≠ b)).card : ℝ) := by exact_mod_cast h1
      have hm1 : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
        linarith
      calc _ ≤ _ := h1'
        _ ≤ (1 - 1 / (m : ℝ)) * T.card := hb
        _ ≤ (1 - 1 / (m : ℝ)) * ((1 - 1 / (m : ℝ)) ^ k * Fintype.card (AddChar A ℂ)) := by
            gcongr
        _ = (1 - 1 / (m : ℝ)) ^ (k + 1) * Fintype.card (AddChar A ℂ) := by ring

/-- A character turns a finite sum into a product. -/
private lemma dav_map_sum {A : Type} [AddCommGroup A] {ι : Type} (ψ : AddChar A ℂ) (g : ι → A)
    (I : Finset ι) : ψ (∑ i ∈ I, g i) = ∏ i ∈ I, ψ (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- The group-ring step: if every character agrees with some `a j` on `g j` (and all `a j ≠ 0`),
there is a non-empty zero-sum subsequence. -/
private lemma dav_main {A : Type} [AddCommGroup A] [Fintype A] {k : ℕ} (g : Fin k → A) (a : Fin k → ℂ)
    (ha : ∀ j, a j ≠ 0) (h : ∀ ψ : AddChar A ℂ, ∃ j, ψ (g j) = a j) :
    ∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, g i = 0 := by
  classical
  by_contra hno
  push_neg at hno
  -- the coefficient function of `∏ (a j - g j)` in the group ring
  let F : A → ℂ := fun x => ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).filter
      (fun I => ∑ i ∈ I, g i = x), (-1 : ℂ) ^ I.card * ∏ j ∈ Finset.univ \ I, a j
  have hψ : ∀ ψ : AddChar A ℂ, ∑ x, F x * ψ x = 0 := by
    intro ψ
    have h1 : ∑ x, F x * ψ x = ∑ I : Finset (Fin k),
        (-1 : ℂ) ^ I.card * (∏ j ∈ Finset.univ \ I, a j) * ψ (∑ i ∈ I, g i) := by
      simp only [F, Finset.sum_mul]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Finset (Fin k)))
        (fun I => ∑ i ∈ I, g i)
        (fun I => (-1 : ℂ) ^ I.card * (∏ j ∈ Finset.univ \ I, a j) * ψ (∑ i ∈ I, g i))]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun I hI => ?_))
      rw [Finset.mem_filter] at hI
      rw [hI.2]
    have h2 : ∀ I : Finset (Fin k),
        (-1 : ℂ) ^ I.card * (∏ j ∈ Finset.univ \ I, a j) * ψ (∑ i ∈ I, g i)
          = (∏ i ∈ I, (-ψ (g i))) * ∏ j ∈ Finset.univ \ I, a j := by
      intro I
      rw [dav_map_sum, Finset.prod_neg]; ring
    have h3 : ∏ j, (-ψ (g j) + a j) = ∑ I : Finset (Fin k),
        (∏ i ∈ I, (-ψ (g i))) * ∏ j ∈ Finset.univ \ I, a j := by
      rw [Finset.prod_add, Finset.powerset_univ]
    have h4 : ∏ j, (-ψ (g j) + a j) = 0 := by
      obtain ⟨j, hj⟩ := h ψ
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj]; ring)
    rw [h1]
    simp_rw [h2]
    rw [← h3, h4]
  have hF0 : F 0 = 0 := by
    have h1 : ∑ ψ : AddChar A ℂ, ∑ x, F x * ψ x = (Fintype.card A : ℂ) * F 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
      simp [mul_ite, mul_comm]
    simp_rw [hψ, Finset.sum_const_zero] at h1
    have hc : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    exact (mul_eq_zero.1 h1.symm).resolve_left hc
  have hF0' : F 0 = ∏ j, a j := by
    simp only [F]
    have : (Finset.univ : Finset (Finset (Fin k))).filter (fun I => ∑ i ∈ I, g i = 0) = {∅} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hI
        by_contra hne
        exact hno I (Finset.nonempty_iff_ne_empty.2 hne) hI
      · rintro rfl; simp
    rw [this]; simp
  rw [hF0'] at hF0
  exact (Finset.prod_ne_zero_iff.2 (fun j _ => ha j)) hF0

end HigherCarmichael

open HigherCarmichael in
theorem _root_.P2MRelease.sol_HigherCarmichael_davenport_bound {G : Type} [CommGroup G] [Fintype G] (k : ℕ)
    (hk : (Monoid.exponent G : ℝ) * (1 + Real.log (Fintype.card G)) ≤ (k : ℝ)) (s : Fin k → G) :
    ∃ I : Finset (Fin k), I.Nonempty ∧ ∏ i ∈ I, s i = 1 := by
  classical
  let A := Additive G
  set m := Monoid.exponent G with hmdef
  have hm : 0 < m := Monoid.exponent_pos.2 Monoid.ExponentExists.of_finite
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hA : ∀ (ψ : AddChar A ℂ) (x : A), ψ x ^ m = 1 := by
    intro ψ x
    rw [← AddChar.map_nsmul_eq_pow]
    have : m • x = 0 := by
      have := Monoid.pow_exponent_eq_one (Additive.toMul x)
      exact this
    rw [this]; exact AddChar.map_zero_eq_one ψ
  let g : ℕ → A := fun j => if h : j < k then Additive.ofMul (s ⟨j, h⟩) else 0
  obtain ⟨a, ha0, hcard⟩ := dav_greedy m hm hA g k
  have hcardA : Fintype.card (AddChar A ℂ) = Fintype.card G := by
    rw [AddChar.card_eq]; exact Fintype.card_congr Additive.toMul
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  -- the bound `(1 - 1/m)^k * |G| < 1`
  have hbound : (1 - 1 / (m : ℝ)) ^ k * Fintype.card (AddChar A ℂ) < 1 := by
    rw [hcardA]
    have hm1 : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
      linarith
    have h1 : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (m : ℝ))); linarith
    have h2 : (1 - 1 / (m : ℝ)) ^ k ≤ Real.exp (-(k : ℝ) / m) := by
      calc (1 - 1 / (m : ℝ)) ^ k ≤ (Real.exp (-(1 / (m : ℝ)))) ^ k := pow_le_pow_left₀ hm1 h1 k
        _ = Real.exp (-(k : ℝ) / m) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : -(k : ℝ) / m ≤ -(1 + Real.log (Fintype.card G)) := by
      have : (1 + Real.log (Fintype.card G)) ≤ (k : ℝ) / m := by
        rw [le_div_iff₀ hmR]; linarith
      have : -(k : ℝ) / m = -((k : ℝ) / m) := by ring
      linarith
    have h4 : Real.exp (-(k : ℝ) / m) ≤ Real.exp (-(1 + Real.log (Fintype.card G))) :=
      Real.exp_le_exp.2 h3
    have h5 : Real.exp (-(1 + Real.log (Fintype.card G))) = Real.exp (-1) / Fintype.card G := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hn]; ring
    calc (1 - 1 / (m : ℝ)) ^ k * (Fintype.card G : ℝ)
        ≤ Real.exp (-(1 + Real.log (Fintype.card G))) * Fintype.card G := by
          gcongr; exact h2.trans h4
      _ = Real.exp (-1) := by rw [h5]; field_simp
      _ < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hzero : ((Finset.univ : Finset (AddChar A ℂ)).filter
      (fun ψ => ∀ j < k, ψ (g j) ≠ a j)).card = 0 := by
    have : (((Finset.univ : Finset (AddChar A ℂ)).filter
      (fun ψ => ∀ j < k, ψ (g j) ≠ a j)).card : ℝ) < 1 := lt_of_le_of_lt hcard hbound
    have : ((Finset.univ : Finset (AddChar A ℂ)).filter
      (fun ψ => ∀ j < k, ψ (g j) ≠ a j)).card < 1 := by exact_mod_cast this
    omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
  obtain ⟨I, hI, hsum⟩ := dav_main (A := A) (fun j : Fin k => g j) (fun j => a j) (fun j => ha0 j)
    (by
      intro ψ
      have := hzero (Finset.mem_univ ψ)
      push_neg at this
      obtain ⟨j, hj, hjeq⟩ := this
      exact ⟨⟨j, hj⟩, hjeq⟩)
  refine ⟨I, hI, ?_⟩
  have hg : ∀ i : Fin k, g i = Additive.ofMul (s i) := fun i => by simp [g, i.2]
  simp_rw [hg] at hsum
  have : Additive.ofMul (∏ i ∈ I, s i) = (0 : Additive G) := by
    rw [ofMul_prod]; exact hsum
  exact this
