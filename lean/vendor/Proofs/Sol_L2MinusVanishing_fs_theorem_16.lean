/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.fs_theorem_16`, Prove2Me theorem ab479a83-7cca-5d87-ae4e-3a992e15d718
  https://prove2.me/theorems/ab479a83-7cca-5d87-ae4e-3a992e15d718
Submission f509c428-854e-485e-8ee2-2f091ceedeef by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:08 UTC.
Statement by vincentmele, published 2026-12-26 20:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_fs_theorem_16`;
  15 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_fs_prop_8
import Theorems.Thm_L2MinusVanishing_p245a_local_iff
import Theorems.Thm_L2MinusVanishing_p245a_crt_sum
import Theorems.Thm_L2MinusVanishing_p245a_jacobi_factor

open L2MinusVanishing Polynomial
namespace T16Aux

private lemma deg (a b : ℤ) : (quadPoly a b).degree = 2 := by
  unfold quadPoly; compute_degree!

private lemma discr_eq (a b : ℤ) : (quadPoly a b).discr = a ^ 2 - 4 * b := by
  rw [discr_of_degree_eq_two (deg a b)]
  simp only [quadPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma notdvd_of_unit (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (Δ : ℤ)
    (hu : IsUnit ((Δ : ℤ) : ZMod (p ^ r))) : ¬ (p : ℤ) ∣ Δ := by
  intro hd
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 := hu.map (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p))
  rw [map_intCast] at h1
  have h2 : ((Δ : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).2 hd
  rw [h2] at h1
  exact not_isUnit_zero h1

/-- the local test depends only on the residues -/
private lemma T_mod (n p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (a b : ℕ) :
    LocalMinusTest n p r (a : ℤ) (b : ℤ) ↔
      LocalMinusTest n p r ((a % p ^ r : ℕ) : ℤ) ((b % p ^ r : ℕ) : ℤ) := by
  rw [p245a_local_iff, p245a_local_iff]
  have e1 : (((a % p ^ r : ℕ) : ℤ) : ZMod (p ^ r)) = ((a : ℤ) : ZMod (p ^ r)) := by
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_mod]
  have e2 : (((b % p ^ r : ℕ) : ℤ) : ZMod (p ^ r)) = ((b : ℤ) : ZMod (p ^ r)) := by
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_mod]
  have e3 : (p : ℤ) ∣ ((b % p ^ r : ℕ) : ℤ) ↔ (p : ℤ) ∣ (b : ℤ) := by
    rw [Int.natCast_dvd_natCast, Int.natCast_dvd_natCast]
    exact Nat.dvd_mod_iff (dvd_pow_self p (by omega : r ≠ 0))
  rw [e1, e2, e3]

private lemma jac_mod (p r : ℕ) (hr : 1 ≤ r) (a b : ℕ) :
    jacobiSym (((a % p ^ r : ℕ) : ℤ) ^ 2 - 4 * ((b % p ^ r : ℕ) : ℤ)) p =
      jacobiSym ((a : ℤ) ^ 2 - 4 * (b : ℤ)) p := by
  apply jacobiSym.mod_left'
  have hdvd : (p : ℤ) ∣ ((p ^ r : ℕ) : ℤ) := by
    rw [Int.natCast_dvd_natCast]; exact dvd_pow_self p (by omega)
  have ha : ((a % p ^ r : ℕ) : ℤ) ≡ (a : ℤ) [ZMOD p] := by
    have : ((a % p ^ r : ℕ) : ℤ) ≡ (a : ℤ) [ZMOD (p ^ r : ℕ)] := by
      rw [Int.natCast_mod]; exact Int.mod_modEq _ _
    exact this.of_dvd hdvd
  have hb : ((b % p ^ r : ℕ) : ℤ) ≡ (b : ℤ) [ZMOD p] := by
    have : ((b % p ^ r : ℕ) : ℤ) ≡ (b : ℤ) [ZMOD (p ^ r : ℕ)] := by
      rw [Int.natCast_mod]; exact Int.mod_modEq _ _
    exact this.of_dvd hdvd
  exact ((ha.pow 2).sub (hb.mul_left 4))

open Classical in
private noncomputable def wt (n p : ℕ) (z : ℕ × ℕ) : ℚ :=
  if LocalMinusTest n p (n.factorization p) (z.1 : ℤ) (z.2 : ℤ) then 1 else 0

private noncomputable def st (p : ℕ) (z : ℕ × ℕ) : ℚ := ((jacobiSym ((z.1 : ℤ) ^ 2 - 4 * (z.2 : ℤ)) p : ℤ) : ℚ)

open Classical in
private noncomputable def ft (n p : ℕ) (z : ℕ × ℕ) : ℚ :=
  if Odd (n.factorization p) then wt n p z * st p z else wt n p z

private lemma T_ne_zero (n p : ℕ) (hp : p.Prime) (hr : 1 ≤ n.factorization p) (z : ℕ × ℕ)
    (hT : LocalMinusTest n p (n.factorization p) (z.1 : ℤ) (z.2 : ℤ)) :
    jacobiSym ((z.1 : ℤ) ^ 2 - 4 * (z.2 : ℤ)) p = 1 ∨ jacobiSym ((z.1 : ℤ) ^ 2 - 4 * (z.2 : ℤ)) p = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hu := hT.1
  rw [discr_eq] at hu
  have hnd := notdvd_of_unit p _ hp hr _ hu
  rcases jacobiSym.trichotomy ((z.1 : ℤ) ^ 2 - 4 * (z.2 : ℤ)) p with h | h | h
  · exfalso
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff] at h
    exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h)
  · exact Or.inl h
  · exact Or.inr h

open Classical in
private lemma pw_w (n p : ℕ) (hp : p.Prime) (hr : 1 ≤ n.factorization p) (z : ℕ × ℕ) :
    wt n p z = (if (jacobiSym (quadPoly z.1 z.2).discr p = 1 ∧
        LocalMinusTest n p (n.factorization p) (z.1 : ℤ) (z.2 : ℤ)) then 1 else 0) +
      (if (jacobiSym (quadPoly z.1 z.2).discr p = -1 ∧
        LocalMinusTest n p (n.factorization p) (z.1 : ℤ) (z.2 : ℤ)) then 1 else 0) ∧
    wt n p z * st p z = (if (jacobiSym (quadPoly z.1 z.2).discr p = 1 ∧
        LocalMinusTest n p (n.factorization p) (z.1 : ℤ) (z.2 : ℤ)) then 1 else 0) -
      (if (jacobiSym (quadPoly z.1 z.2).discr p = -1 ∧
        LocalMinusTest n p (n.factorization p) (z.1 : ℤ) (z.2 : ℤ)) then 1 else 0) := by
  rw [discr_eq]
  by_cases hT : LocalMinusTest n p (n.factorization p) (z.1 : ℤ) (z.2 : ℤ)
  · have h1 : wt n p z = 1 := by simp [wt, hT]
    rcases T_ne_zero n p hp hr z hT with h | h
    · simp [h1, hT, st, h]
    · simp [h1, hT, st, h]
  · have h1 : wt n p z = 0 := by simp [wt, hT]
    simp [h1, hT]

open Classical in
private lemma sum_w (n p : ℕ) (hp : p.Prime) (hr : 1 ≤ n.factorization p) :
    ∑ z ∈ Finset.range (p ^ n.factorization p) ×ˢ Finset.range (p ^ n.factorization p), wt n p z =
      (LmPlus n p : ℚ) + LmMinus n p := by
  unfold LmPlus LmMinus
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  exact (pw_w n p hp hr z).1

open Classical in
private lemma sum_f (n p : ℕ) (hp : p.Prime) (hr : 1 ≤ n.factorization p) :
    ∑ z ∈ Finset.range (p ^ n.factorization p) ×ˢ Finset.range (p ^ n.factorization p), ft n p z =
      if Odd (n.factorization p) then (LmPlus n p : ℚ) - LmMinus n p else (LmPlus n p : ℚ) + LmMinus n p := by
  by_cases ho : Odd (n.factorization p)
  · rw [if_pos ho]
    unfold LmPlus LmMinus
    rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [ft, if_pos ho]
    exact (pw_w n p hp hr z).2
  · rw [if_neg ho, ← sum_w n p hp hr]
    apply Finset.sum_congr rfl
    intro z _
    rw [ft, if_neg ho]

private lemma liar_iff (n : ℕ) (hn : IsOddComposite n) (a b : ℤ) :
    IsMinusLiar n a b ↔ (jacobiSym (quadPoly a b).discr n = -1 ∧
      ∀ p ∈ n.primeFactors, LocalMinusTest n p (n.factorization p) a b) := by
  unfold IsMinusLiar
  constructor
  · rintro ⟨hJ, hF⟩
    exact ⟨hJ, (fs_prop_8 n hn a b hJ).1 hF⟩
  · rintro ⟨hJ, hall⟩
    exact ⟨hJ, (fs_prop_8 n hn a b hJ).2 hall⟩

private lemma fac_pos (n p : ℕ) (hn0 : 0 < n) (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p :=
  Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn0.ne' (Nat.dvd_of_mem_primeFactors hp)

open Classical in
private lemma key (n : ℕ) (hn : IsOddComposite n) (hn0 : 0 < n) (x : ℕ × ℕ) :
    (if IsMinusLiar n x.1 x.2 then (1 : ℚ) else 0) =
      (1 / 2) * (∏ p : ↥n.primeFactors,
          wt n p.1 (x.1 % p.1 ^ n.factorization p.1, x.2 % p.1 ^ n.factorization p.1) -
        ∏ p : ↥n.primeFactors,
          ft n p.1 (x.1 % p.1 ^ n.factorization p.1, x.2 % p.1 ^ n.factorization p.1)) := by
  have hw : ∀ p : ↥n.primeFactors,
      wt n p.1 (x.1 % p.1 ^ n.factorization p.1, x.2 % p.1 ^ n.factorization p.1) = wt n p.1 x := by
    intro p
    have hpp := Nat.prime_of_mem_primeFactors p.2
    have hr := fac_pos n p.1 hn0 p.2
    unfold wt
    simp only
    by_cases hT : LocalMinusTest n p.1 (n.factorization p.1) (x.1 : ℤ) (x.2 : ℤ)
    · have := (T_mod n p.1 _ hpp hr x.1 x.2).1 hT
      rw [if_pos this, if_pos hT]
    · have : ¬ LocalMinusTest n p.1 (n.factorization p.1)
          ((x.1 % p.1 ^ n.factorization p.1 : ℕ) : ℤ) ((x.2 % p.1 ^ n.factorization p.1 : ℕ) : ℤ) :=
        fun h => hT ((T_mod n p.1 _ hpp hr x.1 x.2).2 h)
      rw [if_neg this, if_neg hT]
  have hs : ∀ p : ↥n.primeFactors,
      st p.1 (x.1 % p.1 ^ n.factorization p.1, x.2 % p.1 ^ n.factorization p.1) = st p.1 x := by
    intro p
    have hr := fac_pos n p.1 hn0 p.2
    unfold st
    simp only
    rw [jac_mod p.1 _ hr x.1 x.2]
  have hf : ∀ p : ↥n.primeFactors,
      ft n p.1 (x.1 % p.1 ^ n.factorization p.1, x.2 % p.1 ^ n.factorization p.1) = ft n p.1 x := by
    intro p
    unfold ft
    rw [hw p, hs p]
  simp only [hw, hf]
  rw [liar_iff n hn]
  by_cases hall : ∀ p ∈ n.primeFactors, LocalMinusTest n p (n.factorization p) (x.1 : ℤ) (x.2 : ℤ)
  · have hw1 : ∀ p : ↥n.primeFactors, wt n p.1 x = 1 := by
      intro p; simp [wt, hall p.1 p.2]
    simp only [hw1, Finset.prod_const_one]
    have hpm : ∀ p : ↥n.primeFactors, st p.1 x = 1 ∨ st p.1 x = -1 := by
      intro p
      have := T_ne_zero n p.1 (Nat.prime_of_mem_primeFactors p.2) (fac_pos n p.1 hn0 p.2) x (hall p.1 p.2)
      unfold st
      rcases this with h | h <;> simp [h]
    have hfp : ∀ p : ↥n.primeFactors, ft n p.1 x = (st p.1 x) ^ n.factorization p.1 := by
      intro p
      unfold ft
      rw [hw1 p, one_mul]
      by_cases ho : Odd (n.factorization p.1)
      · rw [if_pos ho]
        rcases hpm p with h | h
        · rw [h]; simp
        · rw [h]; exact (Odd.neg_one_pow ho).symm
      · rw [if_neg ho]
        have he : Even (n.factorization p.1) := Nat.not_odd_iff_even.1 ho
        rcases hpm p with h | h
        · rw [h]; simp
        · rw [h, he.neg_one_pow]
    have hJ := p245a_jacobi_factor ((x.1 : ℤ) ^ 2 - 4 * (x.2 : ℤ)) n hn0.ne'
    have hJq : (jacobiSym ((x.1 : ℤ) ^ 2 - 4 * (x.2 : ℤ)) n : ℚ) = ∏ p : ↥n.primeFactors, ft n p.1 x := by
      rw [hJ]; push_cast
      rw [← Finset.prod_coe_sort]
      exact Finset.prod_congr rfl (fun p _ => (hfp p).symm)
    have hpm' : (∏ p : ↥n.primeFactors, ft n p.1 x) = 1 ∨ (∏ p : ↥n.primeFactors, ft n p.1 x) = -1 := by
      refine Finset.prod_induction _ (fun q : ℚ => q = 1 ∨ q = -1) ?_ (Or.inl rfl) ?_
      · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      · intro p _
        rw [hfp p]
        rcases hpm p with h | h
        · rw [h]; simp
        · rw [h]
          rcases Nat.even_or_odd (n.factorization p.1) with he | ho
          · rw [he.neg_one_pow]; simp
          · rw [ho.neg_one_pow]; simp
    rw [discr_eq]
    simp only [and_iff_left hall]
    rcases hpm' with h | h
    · have hJ1 : jacobiSym ((x.1 : ℤ) ^ 2 - 4 * (x.2 : ℤ)) n = 1 := by
        rw [h] at hJq; exact_mod_cast hJq
      rw [hJ1, h]; norm_num
    · have hJ1 : jacobiSym ((x.1 : ℤ) ^ 2 - 4 * (x.2 : ℤ)) n = -1 := by
        rw [h] at hJq; exact_mod_cast hJq
      rw [hJ1, h]; norm_num
  · push Not at hall
    obtain ⟨p0, hp0, hnT⟩ := hall
    have hw0 : wt n p0 x = 0 := by simp [wt, hnT]
    have hz1 : ∏ p : ↥n.primeFactors, wt n p.1 x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨p0, hp0⟩) hw0
    have hz2 : ∏ p : ↥n.primeFactors, ft n p.1 x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨p0, hp0⟩) (by unfold ft; simp only [hw0]; split_ifs <;> simp)
    rw [hz1, hz2, if_neg]
    · norm_num
    · rintro ⟨_, h⟩
      exact hnT (h p0 hp0)

end T16Aux

open T16Aux Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_fs_theorem_16 (n : ℕ) (hn : IsOddComposite n) :
    (L2minus n : ℚ) =
      (1 / 2) * ∏ p ∈ n.primeFactors, ((LmPlus n p : ℚ) + LmMinus n p) -
        (1 / 2) * (∏ p ∈ Epart n, ((LmPlus n p : ℚ) + LmMinus n p)) *
          ∏ p ∈ Opart n, ((LmPlus n p : ℚ) - LmMinus n p) := by
  have hn0 : 0 < n := by have := hn.2.1; omega
  set H : (↥n.primeFactors → ℕ × ℕ) → ℚ := fun y =>
    (1 / 2) * (∏ p : ↥n.primeFactors, wt n p.1 (y p) - ∏ p : ↥n.primeFactors, ft n p.1 (y p)) with hH
  have h1 : (L2minus n : ℚ) = ∑ x ∈ Finset.range n ×ˢ Finset.range n,
      H (fun p => (x.1 % p.1 ^ n.factorization p.1, x.2 % p.1 ^ n.factorization p.1)) := by
    unfold L2minus
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro x _
    exact key n hn hn0 x
  rw [h1, p245a_crt_sum n hn0 H]
  simp only [hH]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.prod_univ_sum, ← Finset.prod_univ_sum]
  have hw : ∀ p : ↥n.primeFactors, ∑ z ∈ Finset.range (p.1 ^ n.factorization p.1) ×ˢ
      Finset.range (p.1 ^ n.factorization p.1), wt n p.1 z = (LmPlus n p.1 : ℚ) + LmMinus n p.1 := fun p =>
    sum_w n p.1 (Nat.prime_of_mem_primeFactors p.2) (fac_pos n p.1 hn0 p.2)
  have hf : ∀ p : ↥n.primeFactors, ∑ z ∈ Finset.range (p.1 ^ n.factorization p.1) ×ˢ
      Finset.range (p.1 ^ n.factorization p.1), ft n p.1 z =
      if Odd (n.factorization p.1) then (LmPlus n p.1 : ℚ) - LmMinus n p.1
      else (LmPlus n p.1 : ℚ) + LmMinus n p.1 := fun p =>
    sum_f n p.1 (Nat.prime_of_mem_primeFactors p.2) (fac_pos n p.1 hn0 p.2)
  simp only [hw, hf]
  rw [Finset.prod_coe_sort n.primeFactors (fun p => (LmPlus n p : ℚ) + LmMinus n p),
    Finset.prod_coe_sort n.primeFactors (fun p => if Odd (n.factorization p) then (LmPlus n p : ℚ) - LmMinus n p
      else (LmPlus n p : ℚ) + LmMinus n p), Finset.prod_ite]
  have e1 : n.primeFactors.filter (fun p => Odd (n.factorization p)) = Opart n := rfl
  have e2 : n.primeFactors.filter (fun p => ¬ Odd (n.factorization p)) = Epart n := by
    unfold Epart
    exact Finset.filter_congr (fun p _ => Nat.not_odd_iff_even)
  rw [e1, e2]
  ring
