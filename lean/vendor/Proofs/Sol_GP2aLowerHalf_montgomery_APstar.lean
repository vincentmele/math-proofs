/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.montgomery_APstar`, Prove2Me theorem f291e720-83e0-5974-b22b-63f4cac50a0d
  https://prove2.me/theorems/f291e720-83e0-5974-b22b-63f4cac50a0d
Submission f8248348-be61-49fe-892f-4a90c5234fb9 by vincentmele,
  submitted 2026-12-27 13:32 UTC, accepted 2026-12-27 13:34 UTC.
Statement by vincentmele, published 2026-12-27 02:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_montgomery_APstar`;
  15 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_divisors_in_interval
import Theorems.Thm_GP2aLowerHalf_p244e_divbound
import Theorems.Thm_GP2aLowerHalf_p244e_psi_lower

namespace GP2aLowerHalf

open Classical in
/-- the integers `2 ≤ n ≤ Y` that are prime powers `p^j` with `j ≥ 2` -/
private noncomputable def p244e_ppSet (Y : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊Y⌋₊).filter fun n => ∃ p j : ℕ, p.Prime ∧ 2 ≤ j ∧ n = p ^ j

open Classical in
private theorem p244e_ppSet_card (Y : ℝ) (hY : 2 ≤ Y) :
    ((p244e_ppSet Y).card : ℝ) ≤ 4 * Real.sqrt Y * Real.log Y := by
  have hY0 : 0 < Y := by linarith
  set J : ℕ := Nat.log 2 ⌊Y⌋₊ with hJ
  have hsub : p244e_ppSet Y ⊆ (Finset.image (fun x : ℕ × ℕ => x.2 ^ x.1)
      (Finset.Icc 2 J ×ˢ Finset.range (⌊Real.sqrt Y⌋₊ + 1))) := by
    intro n hn
    unfold p244e_ppSet at hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hn2⟩, p, j, hp, hj, rfl⟩ := hn
    rw [Finset.mem_image]
    refine ⟨(j, p), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    have hp2 := hp.two_le
    refine ⟨⟨hj, ?_⟩, ?_⟩
    · apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp2 j
        _ ≤ ⌊Y⌋₊ := hn2
    · have h1 : p ^ 2 ≤ ⌊Y⌋₊ := (Nat.pow_le_pow_right (by omega) hj).trans hn2
      have h2 : ((p : ℝ)) ^ 2 ≤ Y := by
        have : ((p ^ 2 : ℕ) : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast h1
        push_cast at this
        exact this.trans (Nat.floor_le hY0.le)
      have h3 : (p : ℝ) ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le h2
      have : p ≤ ⌊Real.sqrt Y⌋₊ := Nat.le_floor h3
      omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := Finset.Icc 2 J ×ˢ Finset.range (⌊Real.sqrt Y⌋₊ + 1))
    (f := fun x : ℕ × ℕ => x.2 ^ x.1)
  rw [Finset.card_product, Nat.card_Icc, Finset.card_range] at h2
  have h3 : (p244e_ppSet Y).card ≤ J * (⌊Real.sqrt Y⌋₊ + 1) := by
    refine h1.trans (h2.trans ?_)
    apply Nat.mul_le_mul_right
    omega
  -- J ≤ 2 log Y
  have hfl : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using (by linarith : (1 : ℝ) ≤ Y))
  have hJle : (2 : ℝ) ^ J ≤ Y := by
    have : 2 ^ J ≤ ⌊Y⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h' : ((2 ^ J : ℕ) : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'.trans (Nat.floor_le hY0.le)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hJlog : (J : ℝ) * Real.log 2 ≤ Real.log Y := by
    have := Real.log_le_log (by positivity) hJle
    rwa [Real.log_pow] at this
  have hJ2 : (J : ℝ) ≤ 2 * Real.log Y := by
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    nlinarith
  have hsq1 : 1 ≤ Real.sqrt Y := by
    rw [Real.one_le_sqrt]; linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hfs : (⌊Real.sqrt Y⌋₊ : ℝ) ≤ Real.sqrt Y := Nat.floor_le (Real.sqrt_nonneg _)
  calc ((p244e_ppSet Y).card : ℝ) ≤ ((J * (⌊Real.sqrt Y⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    _ = (J : ℝ) * ((⌊Real.sqrt Y⌋₊ : ℝ) + 1) := by push_cast; ring
    _ ≤ (2 * Real.log Y) * (Real.sqrt Y + 1) := by
        apply mul_le_mul hJ2 (by linarith) (by positivity) (by linarith)
    _ ≤ (2 * Real.log Y) * (2 * Real.sqrt Y) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = 4 * Real.sqrt Y * Real.log Y := by ring

private theorem p244e_count_mod (d z : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 z).filter fun n => n ≡ 1 [MOD d]).card ≤ z / d + 1 := by
  have h : ((Finset.Icc 1 z).filter fun n => n ≡ 1 [MOD d]).card ≤ (Finset.range (z / d + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n / d)
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hn
      simp only [Finset.coe_range, Set.mem_Iio]
      have : n / d ≤ z / d := Nat.div_le_div_right hn.1.2
      omega
    · intro n hn n' hn' h
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hn hn'
      have e1 := Nat.div_add_mod n d
      have e2 := Nat.div_add_mod n' d
      have m1 : n % d = 1 % d := hn.2
      have m2 : n' % d = 1 % d := hn'.2
      simp only at h
      rw [h] at e1
      omega
  simpa using h

private theorem p244e_prime_count (Y : ℝ) (hY : 1 ≤ Y) (d : ℕ) :
    ((((Finset.Icc 1 ⌊Y⌋₊).filter (fun n => n ≡ 1 [MOD d])).filter
        (fun n => n.Prime ∧ ⌊Real.sqrt Y⌋₊ < n)).card : ℝ) ≤
      (piOneMod Y d : ℝ) - (piOneMod (Real.sqrt Y) d : ℝ) := by
  have hY0 : 0 < Y := by linarith
  set P := (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n => n ≡ 1 [MOD d])).filter
        (fun n => n.Prime ∧ ⌊Real.sqrt Y⌋₊ < n)) with hP
  have hsqY : Real.sqrt Y ≤ Y := by
    rw [Real.sqrt_le_left hY0.le]; nlinarith
  have hfin : {p : ℕ | p.Prime ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]}.Finite := by
    apply (Finset.range (⌊Y⌋₊ + 1)).finite_toSet.subset
    intro p hp
    simp only [Finset.coe_range, Set.mem_Iio]
    have : p ≤ ⌊Y⌋₊ := Nat.le_floor hp.2.1
    omega
  have hunion : {p : ℕ | p.Prime ∧ (p : ℝ) ≤ Real.sqrt Y ∧ p ≡ 1 [MOD d]} ∪ (P : Set ℕ) ⊆
      {p : ℕ | p.Prime ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]} := by
    intro p hp
    rcases hp with hp | hp
    · exact ⟨hp.1, hp.2.1.trans hsqY, hp.2.2⟩
    · rw [Finset.mem_coe, hP, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, _⟩ := hp
      exact ⟨h4, (Nat.le_floor_iff' (by omega)).1 h2, h3⟩
  have hdisj : Disjoint {p : ℕ | p.Prime ∧ (p : ℝ) ≤ Real.sqrt Y ∧ p ≡ 1 [MOD d]} (P : Set ℕ) := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_coe, hP, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp2
    have : p ≤ ⌊Real.sqrt Y⌋₊ := Nat.le_floor hp1.2.1
    omega
  have hfin1 : {p : ℕ | p.Prime ∧ (p : ℝ) ≤ Real.sqrt Y ∧ p ≡ 1 [MOD d]}.Finite :=
    hfin.subset (fun p hp => ⟨hp.1, hp.2.1.trans hsqY, hp.2.2⟩)
  have h1 := Set.ncard_le_ncard hunion hfin
  rw [Set.ncard_union_eq hdisj hfin1 (Finset.finite_toSet _), Set.ncard_coe_finset] at h1
  unfold piOneMod
  have : P.card + {p : ℕ | p.Prime ∧ (p : ℝ) ≤ Real.sqrt Y ∧ p ≡ 1 [MOD d]}.ncard ≤
      {p : ℕ | p.Prime ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]}.ncard := by omega
  have h2 : (P.card : ℝ) + ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ Real.sqrt Y ∧ p ≡ 1 [MOD d]}.ncard : ℝ) ≤
      ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ Y ∧ p ≡ 1 [MOD d]}.ncard : ℝ) := by exact_mod_cast this
  linarith

open Classical in
private theorem p244e_psi_upper (Y : ℝ) (hY : 4 ≤ Y) (d : ℕ) (hd : 1 ≤ d) :
    psiAP Y d 1 ≤ Real.log Y * (Real.sqrt Y / d + 1) +
      Real.log Y * ((piOneMod Y d : ℝ) - (piOneMod (Real.sqrt Y) d : ℝ)) +
      ∑ n ∈ (p244e_ppSet Y).filter (fun n => n ≡ 1 [MOD d]), ArithmeticFunction.vonMangoldt n := by
  unfold psiAP
  have hY0 : 0 < Y := by linarith
  have hL : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  set z : ℕ := ⌊Real.sqrt Y⌋₊ with hz
  set A := (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => n ≡ 1 [MOD d]) with hA
  have hpt : ∀ n ∈ A, ArithmeticFunction.vonMangoldt n ≤
      (if n ≤ z then Real.log Y else 0) + (if n.Prime ∧ z < n then Real.log Y else 0) +
        (if n ∈ p244e_ppSet Y then ArithmeticFunction.vonMangoldt n else 0) := by
    intro n hn
    rw [hA, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hn2⟩, _⟩ := hn
    have hnY : (n : ℝ) ≤ Y := (Nat.le_floor_iff' (by omega)).1 hn2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hΛle : ArithmeticFunction.vonMangoldt n ≤ Real.log Y :=
      (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log hn0 hnY)
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have h2 : 0 ≤ (if n.Prime ∧ z < n then Real.log Y else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if n ∈ p244e_ppSet Y then ArithmeticFunction.vonMangoldt n else 0) := by
      split_ifs <;> linarith
    by_cases hnz : n ≤ z
    · rw [if_pos hnz]; linarith
    · have h1 : (if n ≤ z then Real.log Y else 0) = 0 := if_neg hnz
      rw [h1]
      by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
      · linarith [hΛ.le]
      · have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ
        obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).1 hpp
        by_cases hk1 : k = 1
        · subst hk1
          have hnp : n.Prime := by rw [← hpk]; simpa using hp
          rw [if_pos ⟨hnp, by omega⟩]; linarith
        · have hk2 : 2 ≤ k := by omega
          have hmem : n ∈ p244e_ppSet Y := by
            unfold p244e_ppSet
            rw [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨?_, hn2⟩, p, k, hp, hk2, hpk.symm⟩
            have : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
            have := hp.two_le
            rw [pow_one] at *
            omega
          rw [if_pos hmem]; linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  -- the three sums
  have s1 : ∑ n ∈ A, (if n ≤ z then Real.log Y else 0) ≤ Real.log Y * (Real.sqrt Y / d + 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hL
    have hsub : A.filter (fun n => n ≤ z) ⊆ (Finset.Icc 1 z).filter (fun n => n ≡ 1 [MOD d]) := by
      intro n hn
      rw [Finset.mem_filter, hA, Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn.1.1.1, hn.2⟩, hn.1.2⟩
    have h1 := (Finset.card_le_card hsub).trans (p244e_count_mod d z hd)
    have h2 : ((z / d : ℕ) : ℝ) ≤ Real.sqrt Y / d := by
      calc ((z / d : ℕ) : ℝ) ≤ (z : ℝ) / d := Nat.cast_div_le
        _ ≤ Real.sqrt Y / d := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact Nat.floor_le (Real.sqrt_nonneg _)
    have h3 : ((A.filter (fun n => n ≤ z)).card : ℝ) ≤ ((z / d + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  have s2 : ∑ n ∈ A, (if n.Prime ∧ z < n then Real.log Y else 0) ≤
      Real.log Y * ((piOneMod Y d : ℝ) - (piOneMod (Real.sqrt Y) d : ℝ)) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hL
    exact p244e_prime_count Y (by linarith) d
  have s3 : ∑ n ∈ A, (if n ∈ p244e_ppSet Y then ArithmeticFunction.vonMangoldt n else 0) ≤
      ∑ n ∈ (p244e_ppSet Y).filter (fun n => n ≡ 1 [MOD d]), ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_filter, hA, Finset.mem_filter] at hn
      rw [Finset.mem_filter]
      exact ⟨hn.2, hn.1.2⟩
    · intro n _ _; exact ArithmeticFunction.vonMangoldt_nonneg
  linarith

open Classical in
private theorem p244e_pp_exch (Y : ℝ) (hY : 4 ≤ Y) (D : Finset ℕ) (η Cτ : ℝ) (hη : 0 < η) (hC : 1 ≤ Cτ)
    (hτ : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ Cτ * (n : ℝ) ^ η) :
    ∑ d ∈ D, ∑ n ∈ (p244e_ppSet Y).filter (fun n => n ≡ 1 [MOD d]), ArithmeticFunction.vonMangoldt n ≤
      Real.log Y * (Cτ * Y ^ η) * (p244e_ppSet Y).card := by
  have hY0 : 0 < Y := by linarith
  have hL : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ n ∈ p244e_ppSet Y,
      ∑ d ∈ D, (if n ≡ 1 [MOD d] then ArithmeticFunction.vonMangoldt n else 0) ≤
        Real.log Y * (Cτ * Y ^ η) := by
    intro n hn
    unfold p244e_ppSet at hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hn2⟩, _⟩ := hn
    have hnY : (n : ℝ) ≤ Y := (Nat.le_floor_iff' (by omega)).1 hn2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hΛle : ArithmeticFunction.vonMangoldt n ≤ Real.log Y :=
      (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log hn0 hnY)
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : D.filter (fun d => n ≡ 1 [MOD d]) ⊆ (n - 1).divisors := by
      intro d hd
      rw [Finset.mem_filter] at hd
      rw [Nat.mem_divisors]
      exact ⟨(Nat.modEq_iff_dvd' (by omega)).1 hd.2.symm, by omega⟩
    have h1 : ((D.filter (fun d => n ≡ 1 [MOD d])).card : ℝ) ≤ ((n - 1).divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 := hτ (n - 1) (by omega)
    have h3 : ((n - 1 : ℕ) : ℝ) ^ η ≤ Y ^ η := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hη.le
      calc ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        _ ≤ Y := hnY
    have h4 : ((D.filter (fun d => n ≡ 1 [MOD d])).card : ℝ) ≤ Cτ * Y ^ η :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith)))
    calc (D.filter (fun d => n ≡ 1 [MOD d])).card * ArithmeticFunction.vonMangoldt n
        ≤ (Cτ * Y ^ η) * Real.log Y := mul_le_mul h4 hΛle hΛ0 (by positivity)
      _ = _ := by ring
  calc ∑ n ∈ p244e_ppSet Y, ∑ d ∈ D, (if n ≡ 1 [MOD d] then ArithmeticFunction.vonMangoldt n else 0)
      ≤ ∑ n ∈ p244e_ppSet Y, Real.log Y * (Cτ * Y ^ η) := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

private theorem p244e_log_le_rpow (κ : ℝ) (hκ : 0 < κ) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → Real.log Y ≤ Y ^ κ := by
  have h := (isLittleO_log_rpow_atTop hκ).def one_pos
  obtain ⟨Y1, hY1⟩ := Filter.eventually_atTop.1 h
  refine ⟨max Y1 1, le_max_right _ _, fun Y hY => ?_⟩
  have hY0 : 1 ≤ Y := (le_max_right _ _).trans hY
  have := hY1 Y ((le_max_left _ _).trans hY)
  rwa [Real.norm_of_nonneg (Real.log_nonneg hY0), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at this

private theorem p244e_rpow_ge (κ K : ℝ) (hκ : 0 < κ) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → K ≤ Y ^ κ := by
  refine ⟨max 1 (|K| ^ (1 / κ)), le_max_left _ _, fun Y hY => ?_⟩
  have h1 : |K| ^ (1 / κ) ≤ Y := (le_max_right _ _).trans hY
  have h2 := Real.rpow_le_rpow (by positivity) h1 hκ.le
  rw [← Real.rpow_mul (abs_nonneg K), one_div_mul_cancel hκ.ne', Real.rpow_one] at h2
  exact (le_abs_self K).trans h2

/-- the arithmetic of the final step -/
private theorem p244e_ap_arith (Y L S N T SD Epp ε : ℝ) (hY : 0 < Y) (hL : 0 < L) (hS : 0 < S)
    (hT : 0 < T) (hN : N * Y / T ≤ S) (hN0 : 0 ≤ N)
    (hsum : S / 2 ≤ L * (Real.sqrt Y / Y * S + N) + L * SD + Epp)
    (hE : Epp ≤ S / 8) (hsmall : L * (Real.sqrt Y / Y + T / Y) ≤ 1 / 8)
    (hε : 4 * L ≤ Y ^ ε) : Y ^ (-ε) * S ≤ SD := by
  have hN' : N ≤ S * T / Y := by
    rw [le_div_iff₀ hY]
    rw [div_le_iff₀ hT] at hN
    linarith
  have h1 : L * (Real.sqrt Y / Y * S + N) ≤ S / 8 := by
    have : L * (Real.sqrt Y / Y * S + N) ≤ L * (Real.sqrt Y / Y * S + S * T / Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hL.le
    have e : L * (Real.sqrt Y / Y * S + S * T / Y) = (L * (Real.sqrt Y / Y + T / Y)) * S := by ring
    rw [e] at this
    nlinarith
  have h2 : S / 4 ≤ L * SD := by linarith
  have hYε : 0 < Y ^ ε := Real.rpow_pos_of_pos hY ε
  rw [Real.rpow_neg hY.le]
  have h3 : S / (4 * L) ≤ SD := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc (Y ^ ε)⁻¹ * S ≤ S / (4 * L) := by
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hS.le (by positivity) hε
    _ ≤ SD := h3

private theorem p244e_S_lower (Y T θ b b₁ δ' : ℝ) (D D₁ : Finset ℕ) (hY : 1 < Y) (hT : T = Y ^ θ)
    (hb : b₁ ≤ b) (hb₁ : 0 < b₁) (hθ : 0 < θ) (hD : ∀ d ∈ D, (d : ℝ) ≤ T ∧ 1 ≤ d) (hsub : D₁ ⊆ D)
    (hcard : T ^ (1 - 1 / b - δ') ≤ (D₁.card : ℝ)) :
    Y ^ (1 - θ / b₁ - θ * δ') ≤ ∑ d ∈ D, Y / (d : ℝ) ∧ (D.card : ℝ) * Y / T ≤ ∑ d ∈ D, Y / (d : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hT0 : 0 < T := by rw [hT]; exact Real.rpow_pos_of_pos hY0 _
  have hT1 : 1 ≤ T := by rw [hT]; exact Real.one_le_rpow hY.le hθ.le
  have hS : (D.card : ℝ) * (Y / T) ≤ ∑ d ∈ D, Y / (d : ℝ) := by
    rw [← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro d hd
    obtain ⟨h1, h2⟩ := hD d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast h2
    exact div_le_div_of_nonneg_left hY0.le hd0 h1
  have hbb : 1 / b ≤ 1 / b₁ := one_div_le_one_div_of_le hb₁ hb
  have hcard' : T ^ (1 - 1 / b₁ - δ') ≤ (D.card : ℝ) := by
    refine le_trans ?_ (hcard.trans (by exact_mod_cast Finset.card_le_card hsub))
    apply Real.rpow_le_rpow_of_exponent_le hT1
    linarith
  refine ⟨?_, by rw [mul_div_assoc]; exact hS⟩
  have e : T ^ (1 - 1 / b₁ - δ') * (Y / T) = Y ^ (1 - θ / b₁ - θ * δ') := by
    have h1 : Y / Y ^ θ = Y ^ (1 - θ) := by rw [Real.rpow_sub hY0, Real.rpow_one]
    rw [hT, ← Real.rpow_mul hY0.le, h1, ← Real.rpow_add hY0]
    congr 1; field_simp; ring
  have hTpos : 0 < Y / T := by positivity
  calc Y ^ (1 - θ / b₁ - θ * δ') = T ^ (1 - 1 / b₁ - δ') * (Y / T) := e.symm
    _ ≤ (D.card : ℝ) * (Y / T) := mul_le_mul_of_nonneg_right hcard' hTpos.le
    _ ≤ _ := hS

private theorem p244e_E_small (Y L Cτ g S : ℝ) (hY : 1 ≤ Y) (hL : 0 < L) (hC : 1 ≤ Cτ) (hg : 0 < g)
    (hL1 : L ≤ Y ^ (g / 16)) (hC1 : 32 * Cτ ≤ Y ^ (g / 4)) (hS : Y ^ (1 / 2 + g) ≤ S) :
    L * (Cτ * Y ^ (g / 2)) * (4 * Real.sqrt Y * L) ≤ S / 8 := by
  have hY0 : 0 < Y := by linarith
  have hL2 : L * L ≤ Y ^ (g / 8) := by
    calc L * L ≤ Y ^ (g / 16) * Y ^ (g / 16) := mul_le_mul hL1 hL1 hL.le (by positivity)
      _ = Y ^ (g / 8) := by rw [← Real.rpow_add hY0]; congr 1; ring
  have hsq : Real.sqrt Y = Y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow Y
  have e1 : L * (Cτ * Y ^ (g / 2)) * (4 * Real.sqrt Y * L) =
      ((32 * Cτ) * (L * L)) * (Y ^ (g / 2) * Y ^ (1 / 2 : ℝ)) / 8 := by rw [hsq]; ring
  have h1 : (32 * Cτ) * (L * L) ≤ Y ^ (g / 4) * Y ^ (g / 8) :=
    mul_le_mul hC1 hL2 (by positivity) (by positivity)
  have h2 : Y ^ (g / 4) * Y ^ (g / 8) ≤ Y ^ (g / 2) := by
    rw [← Real.rpow_add hY0]
    exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have h3 : (32 * Cτ) * (L * L) ≤ Y ^ (g / 2) := h1.trans h2
  have h5 : ((32 * Cτ) * (L * L)) * (Y ^ (g / 2) * Y ^ (1 / 2 : ℝ)) ≤
      Y ^ (g / 2) * (Y ^ (g / 2) * Y ^ (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have h4 : Y ^ (g / 2) * (Y ^ (g / 2) * Y ^ (1 / 2 : ℝ)) = Y ^ (1 / 2 + g) := by
    rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]; congr 1; ring
  rw [e1]
  have := h5.trans h4.le
  linarith

private theorem p244e_small (Y L θ : ℝ) (hY : 1 < Y) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hL : 0 < L) (hL1 : L ≤ Y ^ ((1 - θ) / 4)) (h16 : 16 ≤ Y ^ ((1 - θ) / 4)) :
    L * (Real.sqrt Y / Y + Y ^ θ / Y) ≤ 1 / 8 := by
  have hY0 : 0 < Y := by linarith
  have e1 : Real.sqrt Y / Y = Y ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num, Real.rpow_sub hY0,
      Real.rpow_one]
  have e2 : Y ^ θ / Y = Y ^ (θ - 1) := by rw [Real.rpow_sub hY0, Real.rpow_one]
  have hq : (0 : ℝ) < (1 - θ) / 4 := by linarith
  have h1 : Y ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-((1 - θ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
  have h2 : Y ^ (θ - 1) ≤ Y ^ (-((1 - θ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
  have h3 : L * Y ^ (-((1 - θ) / 2)) ≤ 1 / 16 := by
    calc L * Y ^ (-((1 - θ) / 2)) ≤ Y ^ ((1 - θ) / 4) * Y ^ (-((1 - θ) / 2)) :=
          mul_le_mul_of_nonneg_right hL1 (by positivity)
      _ = Y ^ (-((1 - θ) / 4)) := by rw [← Real.rpow_add hY0]; congr 1; ring
      _ = (Y ^ ((1 - θ) / 4))⁻¹ := by rw [Real.rpow_neg hY0.le]
      _ ≤ 1 / 16 := by
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) h16
  rw [e1, e2]
  have h4 : L * (Y ^ (-(1 / 2 : ℝ)) + Y ^ (θ - 1)) ≤ L * (Y ^ (-((1 - θ) / 2)) + Y ^ (-((1 - θ) / 2))) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) hL.le
  nlinarith

open Classical in
private theorem p244e_ap_core (Y θ g ε Cτ : ℝ) (D : Finset ℕ) (hY4 : 4 ≤ Y) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hg : 0 < g) (hCτ1 : 1 ≤ Cτ) (hε : 0 < ε)
    (hDd : ∀ d ∈ D, (d : ℝ) ≤ Y ^ θ ∧ 1 ≤ d)
    (hψ : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y ^ θ → Y / (2 * d) ≤ psiAP Y d 1)
    (hS1 : Y ^ (1 / 2 + g) ≤ ∑ d ∈ D, Y / (d : ℝ))
    (hS2 : (D.card : ℝ) * Y / Y ^ θ ≤ ∑ d ∈ D, Y / (d : ℝ))
    (hτ : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ Cτ * (n : ℝ) ^ (g / 2))
    (hLg : Real.log Y ≤ Y ^ (g / 16)) (hLε : Real.log Y ≤ Y ^ (ε / 2)) (h4 : 4 ≤ Y ^ (ε / 2))
    (hLθ : Real.log Y ≤ Y ^ ((1 - θ) / 4)) (h16 : 16 ≤ Y ^ ((1 - θ) / 4))
    (hCg : 32 * Cτ ≤ Y ^ (g / 4)) :
    Y ^ (-ε) * ∑ d ∈ D, Y / (d : ℝ) ≤
      ∑ d ∈ D, ((piOneMod Y d : ℝ) - (piOneMod (Real.sqrt Y) d : ℝ)) := by
  have hY0 : 0 < Y := by linarith only [hY4]
  have hY1 : 1 < Y := by linarith only [hY4]
  have hL0 : 0 < Real.log Y := Real.log_pos hY1
  set S := ∑ d ∈ D, Y / (d : ℝ) with hSdef
  have hSpos : 0 < S := lt_of_lt_of_le (Real.rpow_pos_of_pos hY0 _) hS1
  have hT0 : 0 < Y ^ θ := Real.rpow_pos_of_pos hY0 _
  -- lower bound for the sum of ψ
  have hψlow : S / 2 ≤ ∑ d ∈ D, psiAP Y d 1 := by
    have : ∑ d ∈ D, Y / (2 * (d : ℝ)) ≤ ∑ d ∈ D, psiAP Y d 1 :=
      Finset.sum_le_sum (fun d hd => hψ d (hDd d hd).2 (hDd d hd).1)
    have e : ∑ d ∈ D, Y / (2 * (d : ℝ)) = S / 2 := by
      rw [hSdef, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have : (d : ℝ) ≠ 0 := by have := (hDd d hd).2; positivity
      field_simp
    linarith only [this, e]
  -- upper bound for the sum of ψ
  set SD : ℝ := ∑ d ∈ D, ((piOneMod Y d : ℝ) - (piOneMod (Real.sqrt Y) d : ℝ)) with hSD
  set Epp : ℝ := ∑ d ∈ D, ∑ n ∈ (p244e_ppSet Y).filter (fun n => n ≡ 1 [MOD d]),
      ArithmeticFunction.vonMangoldt n with hEpp
  have hψup : ∑ d ∈ D, psiAP Y d 1 ≤ Real.log Y * (Real.sqrt Y / Y * S + D.card) +
      Real.log Y * SD + Epp := by
    have h1 : ∑ d ∈ D, psiAP Y d 1 ≤ ∑ d ∈ D, (Real.log Y * (Real.sqrt Y / d + 1) +
        Real.log Y * ((piOneMod Y d : ℝ) - (piOneMod (Real.sqrt Y) d : ℝ)) +
        ∑ n ∈ (p244e_ppSet Y).filter (fun n => n ≡ 1 [MOD d]), ArithmeticFunction.vonMangoldt n) := by
      apply Finset.sum_le_sum
      intro d hd
      exact p244e_psi_upper Y hY4 d (hDd d hd).2
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have e : ∑ d ∈ D, Real.sqrt Y / (d : ℝ) = Real.sqrt Y / Y * S := by
      rw [hSdef, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have : (d : ℝ) ≠ 0 := by have := (hDd d hd).2; positivity
      field_simp
    rw [e]
  -- the prime-power term
  have hEppb : Epp ≤ S / 8 := by
    have h1 := p244e_pp_exch Y hY4 D (g / 2) Cτ (by positivity) hCτ1 hτ
    have h2 := p244e_ppSet_card Y (by linarith only [hY4])
    have h3 : Real.log Y * (Cτ * Y ^ (g / 2)) * ((p244e_ppSet Y).card : ℝ) ≤
        Real.log Y * (Cτ * Y ^ (g / 2)) * (4 * Real.sqrt Y * Real.log Y) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 := p244e_E_small Y (Real.log Y) Cτ g S hY1.le hL0 hCτ1 hg hLg hCg hS1
    exact h1.trans (h3.trans h5)
  have hsmall := p244e_small Y (Real.log Y) θ hY1 hθ₀ hθ₁ hL0 hLθ h16
  have hLε' : 4 * Real.log Y ≤ Y ^ ε := by
    calc 4 * Real.log Y ≤ Y ^ (ε / 2) * Y ^ (ε / 2) := mul_le_mul h4 hLε hL0.le (by positivity)
      _ = Y ^ ε := by rw [← Real.rpow_add hY0]; congr 1; ring
  exact p244e_ap_arith Y (Real.log Y) S D.card (Y ^ θ) SD Epp ε hY0 hL0 hSpos hT0 hS2
    (Nat.cast_nonneg _) (by linarith only [hψlow, hψup]) hEppb hsmall hLε'

private theorem p244e_b_range (θ B b₁ L T : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hb₁B : b₁ < B) (hb₁0 : 0 < b₁)
    (hL0 : 0 < L) (hℓ : (B + 1) * |Real.log θ| + 1 ≤ Real.log L) (hlogT : Real.log T = θ * L) :
    b₁ ≤ Real.log (L ^ B) / Real.log (Real.log T) ∧
      Real.log (L ^ B) / Real.log (Real.log T) ≤ B + 1 := by
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ₀ hθ₁
  have habs' : |Real.log θ| = -Real.log θ := abs_of_neg hlogθ
  rw [habs'] at hℓ
  have hloglogT : Real.log (Real.log T) = Real.log θ + Real.log L := by
    rw [hlogT, Real.log_mul hθ₀.ne' hL0.ne']
  have hy : Real.log (L ^ B) = B * Real.log L := Real.log_rpow hL0 B
  have hB1 : 0 < B := by linarith
  have hℓθ : 0 < Real.log θ + Real.log L := by nlinarith
  have hℓ0 : 0 ≤ Real.log L := by nlinarith
  constructor
  · rw [hloglogT, hy, le_div_iff₀ hℓθ]
    nlinarith
  · rw [hloglogT, hy, div_le_iff₀ hℓθ]
    nlinarith

private theorem p244e_ap_main (hM : HypothesisM) (θ B : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hB : max 1 (2 * θ) < B) : APStarB θ B := by
  have hB1 : 1 < B := lt_of_le_of_lt (le_max_left _ _) hB
  obtain ⟨b₁, hb₁def⟩ : ∃ b₁ : ℝ, b₁ = (max 1 (2 * θ) + B) / 2 := ⟨_, rfl⟩
  have hb₁1 : 1 < b₁ := by rw [hb₁def]; have := le_max_left 1 (2 * θ); linarith
  have hb₁2 : 2 * θ < b₁ := by rw [hb₁def]; have := le_max_right 1 (2 * θ); linarith
  have hb₁B : b₁ < B := by rw [hb₁def]; linarith
  have hb₁0 : 0 < b₁ := by linarith
  obtain ⟨σ₀, hσ₀def⟩ : ∃ σ₀ : ℝ, σ₀ = 1 - θ / b₁ := ⟨_, rfl⟩
  have hσ₀ : 1 / 2 < σ₀ := by
    have : θ / b₁ < 1 / 2 := by rw [div_lt_iff₀ hb₁0]; linarith
    rw [hσ₀def]; linarith
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = (σ₀ - 1 / 2) / 2 := ⟨_, rfl⟩
  have hg : 0 < g := by rw [hgdef]; linarith
  obtain ⟨δ', hδ'def⟩ : ∃ δ' : ℝ, δ' = (σ₀ - 1 / 2) / (2 * θ) := ⟨_, rfl⟩
  have hδ' : 0 < δ' := by rw [hδ'def]; apply div_pos <;> linarith
  have hexpS : 1 - θ / b₁ - θ * δ' = 1 / 2 + g := by
    have : θ * δ' = (σ₀ - 1 / 2) / 2 := by rw [hδ'def]; field_simp
    rw [this, hgdef]; linarith
  intro ε hε
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min ε (1 / 2) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁def]; exact lt_min hε (by norm_num)
  have hε₁1 : ε₁ < 1 := by rw [hε₁def]; exact (min_le_right _ _).trans_lt (by norm_num)
  have hε₁ε : ε₁ ≤ ε := by rw [hε₁def]; exact min_le_left _ _
  obtain ⟨T₀, hT₀⟩ := divisors_in_interval b₁ (B + 1) ε₁ hb₁1 (by linarith) hε₁0 hε₁1 δ' hδ'
  obtain ⟨Y₁, hY₁2, hY₁⟩ := p244e_psi_lower hM θ hθ₀ hθ₁
  obtain ⟨Cτ, hCτ1, hτ⟩ := p244e_divbound (g / 2) (by positivity)
  obtain ⟨Ya, hYa1, hYa⟩ := p244e_rpow_ge θ T₀ hθ₀
  obtain ⟨Yb, hYb1, hYb⟩ := p244e_log_le_rpow (ε / 2) (by positivity)
  obtain ⟨Yc, hYc1, hYc⟩ := p244e_rpow_ge (ε / 2) 4 (by positivity)
  obtain ⟨Yd, hYd1, hYd⟩ := p244e_log_le_rpow ((1 - θ) / 4) (by linarith)
  obtain ⟨Ye, hYe1, hYe⟩ := p244e_rpow_ge ((1 - θ) / 4) 16 (by linarith)
  obtain ⟨Yf, hYf1, hYf⟩ := p244e_log_le_rpow (g / 16) (by positivity)
  obtain ⟨Yg, hYg1, hYg⟩ := p244e_rpow_ge (g / 4) (32 * Cτ) (by positivity)
  obtain ⟨K0, hK0def⟩ : ∃ K0 : ℝ, K0 = (B + 1) * |Real.log θ| + 1 := ⟨_, rfl⟩
  have hK0 : 1 ≤ K0 := by
    rw [hK0def]; have : 0 ≤ (B + 1) * |Real.log θ| := by positivity
    linarith
  have hexpK := Real.exp_pos (Real.exp K0)
  refine ⟨Y₁ + Ya + Yb + Yc + Yd + Ye + Yf + Yg + Real.exp (Real.exp K0) + 4, ?_⟩
  intro Y hY
  have hY₁' : Y₁ ≤ Y := by linarith only [hY, hY₁2, hYa1, hYb1, hYc1, hYd1, hYe1, hYf1, hYg1, hexpK]
  have hYa' : Ya ≤ Y := by linarith only [hY, hY₁2, hYa1, hYb1, hYc1, hYd1, hYe1, hYf1, hYg1, hexpK]
  have hYb' : Yb ≤ Y := by linarith only [hY, hY₁2, hYa1, hYb1, hYc1, hYd1, hYe1, hYf1, hYg1, hexpK]
  have hYc' : Yc ≤ Y := by linarith only [hY, hY₁2, hYa1, hYb1, hYc1, hYd1, hYe1, hYf1, hYg1, hexpK]
  have hYd' : Yd ≤ Y := by linarith only [hY, hY₁2, hYa1, hYb1, hYc1, hYd1, hYe1, hYf1, hYg1, hexpK]
  have hYe' : Ye ≤ Y := by linarith only [hY, hY₁2, hYa1, hYb1, hYc1, hYd1, hYe1, hYf1, hYg1, hexpK]
  have hYf' : Yf ≤ Y := by linarith only [hY, hY₁2, hYa1, hYb1, hYc1, hYd1, hYe1, hYf1, hYg1, hexpK]
  have hYg' : Yg ≤ Y := by linarith only [hY, hY₁2, hYa1, hYb1, hYc1, hYd1, hYe1, hYf1, hYg1, hexpK]
  have hYK : Real.exp (Real.exp K0) ≤ Y := by
    linarith only [hY, hY₁2, hYa1, hYb1, hYc1, hYd1, hYe1, hYf1, hYg1, hexpK]
  have hY4 : 4 ≤ Y := by
    linarith only [hY, hY₁2, hYa1, hYb1, hYc1, hYd1, hYe1, hYf1, hYg1, hexpK]
  have hY0 : 0 < Y := by linarith only [hY4]
  have hY1 : 1 < Y := by linarith only [hY4]
  have hL0 : 0 < Real.log Y := Real.log_pos hY1
  have hLK : Real.exp K0 ≤ Real.log Y := (Real.le_log_iff_exp_le hY0).2 hYK
  have hℓ : K0 ≤ Real.log (Real.log Y) := (Real.le_log_iff_exp_le hL0).2 hLK
  have hL1 : 1 ≤ Real.log Y := by
    have := Real.add_one_le_exp K0; linarith only [this, hLK, hK0]
  -- Lemma 5.4
  have hlogT : Real.log (Y ^ θ) = θ * Real.log Y := Real.log_rpow hY0 θ
  have hy1 : 1 ≤ Real.log Y ^ B := Real.one_le_rpow hL1 (by linarith only [hB1])
  obtain ⟨hbb₁, hbb₂⟩ := p244e_b_range θ B b₁ (Real.log Y) (Y ^ θ) hθ₀ hθ₁ hb₁B hb₁0 hL0
    (by rw [← hK0def]; exact hℓ) hlogT
  have hTT₀ : T₀ ≤ Y ^ θ := hYa Y hYa'
  have hcard := hT₀ (Y ^ θ) hTT₀ (Real.log Y ^ B) hy1 hbb₁ hbb₂
  have hT1 : 1 ≤ Y ^ θ := Real.one_le_rpow hY1.le hθ₀.le
  have hsub : divisorsIn (lcmUpTo (Real.log Y ^ B)) (Y ^ θ) ε₁ ⊆
      divisorsIn (lcmUpTo (Real.log Y ^ B)) (Y ^ θ) ε := by
    intro d hd
    rw [divisorsIn, Finset.mem_filter] at hd
    rw [divisorsIn, Finset.mem_filter]
    refine ⟨hd.1, lt_of_le_of_lt ?_ hd.2.1, hd.2.2⟩
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hε₁ε])
  have hDd : ∀ d ∈ divisorsIn (lcmUpTo (Real.log Y ^ B)) (Y ^ θ) ε, (d : ℝ) ≤ Y ^ θ ∧ 1 ≤ d := by
    intro d hd
    rw [divisorsIn, Finset.mem_filter] at hd
    exact ⟨hd.2.2, Nat.pos_of_mem_divisors hd.1⟩
  obtain ⟨hS1, hS2⟩ := p244e_S_lower Y (Y ^ θ) θ _ b₁ δ' _ _ hY1 rfl hbb₁ hb₁0 hθ₀ hDd hsub hcard
  rw [hexpS] at hS1
  exact p244e_ap_core Y θ g ε Cτ _ hY4 hθ₀ hθ₁ hg hCτ1 hε hDd
    (fun d hd hdY => hY₁ Y hY₁' d hd hdY) hS1 hS2 hτ (hYf Y hYf') (hYb Y hYb') (hYc Y hYc')
    (hYd Y hYd') (hYe Y hYe') (hYg Y hYg')

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_montgomery_APstar (hM : HypothesisM) (θ B : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hB : max 1 (2 * θ) < B) : APStarB θ B :=
  p244e_ap_main hM θ B hθ₀ hθ₁ hB
