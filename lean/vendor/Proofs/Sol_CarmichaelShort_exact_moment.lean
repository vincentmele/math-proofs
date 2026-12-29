/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.exact_moment`, Prove2Me theorem 8d623fe5-b466-5e71-81e4-115b9c9a0169
  https://prove2.me/theorems/8d623fe5-b466-5e71-81e4-115b9c9a0169
Submission a71b2b4a-f5b0-4b90-956f-79165a1c3f25 by vincentmele,
  submitted 2026-12-23 04:01 UTC, accepted 2026-12-23 04:01 UTC.
Statement by vincentmele, published 2026-12-22 21:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 04:01 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_exact_moment`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



private theorem conj_char_unit {Q : ℕ} [NeZero Q] (ϑ : DirichletCharacter ℂ Q) {a : ZMod Q} (ha : IsUnit a) :
    (starRingEnd ℂ) (ϑ a) = ϑ a⁻¹ := by
  have h1 : star (ϑ a) = ϑ⁻¹ a := MulChar.star_apply' ϑ a
  have h3 : ϑ a * ϑ a⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ ha, map_one]
  have h4 : ϑ a ≠ 0 := by
    intro h; rw [h, zero_mul] at h3; exact zero_ne_one h3
  have h2 : (ϑ⁻¹ a) = (ϑ a)⁻¹ := by
    have := MulChar.inv_apply_eq_inv' ϑ a
    simpa using this
  rw [show (starRingEnd ℂ) (ϑ a) = star (ϑ a) from rfl, h1, h2]
  exact inv_eq_of_mul_eq_one_right h3

private theorem S_pow {Q : ℕ} [NeZero Q] (ϑ : DirichletCharacter ℂ Q) (P' : Finset ℕ) (r : ℕ) :
    (∑ p ∈ P', ϑ (p : ZMod Q)) ^ r =
      ∑ t ∈ Fintype.piFinset (fun _ : Fin r => P'), ϑ ((∏ i, t i : ℕ) : ZMod Q) := by
  have := Finset.prod_univ_sum (fun _ : Fin r => P') (fun _ p => ϑ (p : ZMod Q))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [this]
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.cast_prod, map_prod]

private theorem norm_pow_cast (z : ℂ) (r : ℕ) :
    (((‖z‖ ^ (2 * r) : ℝ)) : ℂ) = z ^ r * (starRingEnd ℂ) (z ^ r) := by
  have h : ‖z‖ ^ (2 * r) = ‖z ^ r‖ ^ 2 := by
    rw [norm_pow, ← pow_mul, mul_comm]
  rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem prod_lt {Q : ℕ} (X : ℝ) (P' : Finset ℕ) (hP' : ∀ p ∈ P', (p : ℝ) ≤ X) (r : ℕ)
    (hXr : X ^ r < Q) (t : Fin r → ℕ) (ht : t ∈ Fintype.piFinset (fun _ : Fin r => P')) :
    (∏ i, t i) < Q := by
  have h1 : ((∏ i, t i : ℕ) : ℝ) ≤ X ^ r := by
    rw [Nat.cast_prod]
    calc ∏ i, (t i : ℝ) ≤ ∏ _i : Fin r, X := by
          apply Finset.prod_le_prod
          · intro i _; positivity
          · intro i _; exact hP' _ (Fintype.mem_piFinset.1 ht i)
      _ = X ^ r := by simp
  have : ((∏ i, t i : ℕ) : ℝ) < Q := lt_of_le_of_lt h1 hXr
  exact_mod_cast this

private theorem perm_count {Q : ℕ} [NeZero Q] (X : ℝ) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ ¬ p ∣ Q ∧ (p : ℝ) ≤ X) (r : ℕ) (hXr : X ^ r < Q)
    (t : Fin r → ℕ) (ht : t ∈ Fintype.piFinset (fun _ : Fin r => P')) :
    ((Fintype.piFinset (fun _ : Fin r => P')).filter
      (fun t' => ((∏ i, t' i : ℕ) : ZMod Q) = ((∏ i, t i : ℕ) : ZMod Q))).card ≤ r.factorial := by
  classical
  have key : ∀ t' ∈ (Fintype.piFinset (fun _ : Fin r => P')).filter
      (fun t' => ((∏ i, t' i : ℕ) : ZMod Q) = ((∏ i, t i : ℕ) : ZMod Q)),
      List.ofFn t' ∈ (List.ofFn t).permutations.toFinset := by
    intro t' ht'
    rw [Finset.mem_filter] at ht'
    obtain ⟨ht'T, heq⟩ := ht'
    have h1 := prod_lt X P' (fun p hp => (hP' p hp).2.2) r hXr t ht
    have h2 := prod_lt X P' (fun p hp => (hP' p hp).2.2) r hXr t' ht'T
    have h3 : (∏ i, t' i) = (∏ i, t i) := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).1 heq
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1] at this
    rw [List.mem_toFinset, List.mem_permutations]
    have hp : ∀ s : Fin r → ℕ, s ∈ Fintype.piFinset (fun _ : Fin r => P') →
        ∀ p ∈ List.ofFn s, p.Prime := by
      intro s hs p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact (hP' _ (Fintype.mem_piFinset.1 hs i)).1
    have a1 := Nat.primeFactorsList_unique (n := ∏ i, t' i) (l := List.ofFn t')
      (by rw [List.prod_ofFn]) (hp t' ht'T)
    have a2 := Nat.primeFactorsList_unique (n := ∏ i, t' i) (l := List.ofFn t)
      (by rw [List.prod_ofFn, h3]) (hp t ht)
    exact a1.trans a2.symm
  calc _ ≤ ((List.ofFn t).permutations.toFinset).card :=
        Finset.card_le_card_of_injOn List.ofFn (fun t' h => key t' h)
          (fun a _ b _ h => List.ofFn_injective h)
    _ ≤ (List.ofFn t).permutations.length := List.toFinset_card_le _
    _ = r.factorial := by rw [List.length_permutations, List.length_ofFn]

theorem _root_.P2MRelease.sol_CarmichaelShort_exact_moment (Q : ℕ) (hQ : 2 ≤ Q) (X : ℝ) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ ¬ p ∣ Q ∧ (p : ℝ) ≤ X) (r : ℕ) (hr : 1 ≤ r) (hXr : X ^ r < Q) :
    ∑ ϑ : DirichletCharacter ℂ Q, ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (2 * r) ≤
      (Nat.totient Q : ℝ) * (r.factorial : ℝ) * (P'.card : ℝ) ^ r := by
  classical
  haveI : NeZero Q := ⟨by omega⟩
  set T : Finset (Fin r → ℕ) := Fintype.piFinset (fun _ : Fin r => P') with hT
  set f : (Fin r → ℕ) → ZMod Q := fun t => ((∏ i, t i : ℕ) : ZMod Q) with hf
  have hunit : ∀ t ∈ T, IsUnit (f t) := by
    intro t ht
    simp only [hf]
    rw [ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.prod_left
    intro i _
    exact (Nat.Prime.coprime_iff_not_dvd (hP' _ (Fintype.mem_piFinset.1 ht i)).1).2
      (hP' _ (Fintype.mem_piFinset.1 ht i)).2.1
  -- the exact identity
  have hid : ∀ ϑ : DirichletCharacter ℂ Q,
      (((‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (2 * r) : ℝ)) : ℂ) =
        ∑ t ∈ T, ∑ t' ∈ T, ϑ (f t) * ϑ (f t')⁻¹ := by
    intro ϑ
    rw [norm_pow_cast, S_pow, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro t' ht'
    rw [conj_char_unit ϑ (hunit t' ht')]
  have hsum : (((∑ ϑ : DirichletCharacter ℂ Q, ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (2 * r) : ℝ)) : ℂ) =
      ∑ t ∈ T, ∑ t' ∈ T, (if f t' = f t then (Nat.totient Q : ℂ) else 0) := by
    rw [Complex.ofReal_sum]
    simp_rw [hid]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t' ht'
    have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hunit t' ht') (f t)
    simp_rw [mul_comm] at this ⊢
    exact this
  have hcount : ∀ t ∈ T, (T.filter (fun t' => f t' = f t)).card ≤ r.factorial :=
    fun t ht => perm_count X P' hP' r hXr t ht
  have hreal : (∑ ϑ : DirichletCharacter ℂ Q, ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (2 * r)) =
      (Nat.totient Q : ℝ) * ((∑ t ∈ T, (T.filter (fun t' => f t' = f t)).card : ℕ) : ℝ) := by
    have h : (((∑ ϑ : DirichletCharacter ℂ Q, ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ^ (2 * r) : ℝ)) : ℂ) =
        (((Nat.totient Q : ℝ) * ((∑ t ∈ T, (T.filter (fun t' => f t' = f t)).card : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [hsum]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact_mod_cast h
  rw [hreal]
  have hle : (∑ t ∈ T, (T.filter (fun t' => f t' = f t)).card) ≤ T.card * r.factorial := by
    calc _ ≤ ∑ _t ∈ T, r.factorial := Finset.sum_le_sum hcount
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hTcard : T.card = P'.card ^ r := by
    simp [hT, Fintype.card_piFinset]
  rw [hTcard] at hle
  have hle' : ((∑ t ∈ T, (T.filter (fun t' => f t' = f t)).card : ℕ) : ℝ) ≤
      (P'.card : ℝ) ^ r * (r.factorial : ℝ) := by exact_mod_cast hle
  have hφ : (0 : ℝ) ≤ (Nat.totient Q : ℝ) := Nat.cast_nonneg _
  calc (Nat.totient Q : ℝ) * ((∑ t ∈ T, (T.filter (fun t' => f t' = f t)).card : ℕ) : ℝ)
      ≤ (Nat.totient Q : ℝ) * ((P'.card : ℝ) ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hle' hφ
    _ = _ := by ring
