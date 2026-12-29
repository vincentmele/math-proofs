/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.prop_3_1_density`, Prove2Me theorem effaa358-570e-5bf8-b567-4cbe2a673843
  https://prove2.me/theorems/effaa358-570e-5bf8-b567-4cbe2a673843
Submission 4a2ebaa2-6e72-49d0-8efd-0e791b8b5704 by vincentmele,
  submitted 2026-12-27 02:33 UTC, accepted 2026-12-27 02:36 UTC.
Statement by vincentmele, published 2026-12-26 20:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_prop_3_1_density`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_thm_1_2_mod12

open L2MinusVanishing

namespace P245CDens

private lemma card_mod (N r : ℕ) (hr1 : 1 ≤ r) (hr : r < 12) :
    ((Finset.Icc 1 N).filter (fun n => n % 12 = r)).card = (N + 12 - r) / 12 := by
  induction N with
  | zero => simp; omega
  | succ N ih =>
    have e : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [e, Finset.filter_insert]
    by_cases h : (N + 1) % 12 = r
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [if_neg h, ih]; omega

private lemma card_mod_real (x : ℝ) (hx : 0 ≤ x) (r : ℕ) (hr1 : 1 ≤ r) (hr : r < 12) :
    |(((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 12 = r)).card : ℝ) - x / 12| ≤ 2 := by
  rw [card_mod _ _ hr1 hr]
  obtain ⟨c, hc⟩ : ∃ c, c = (⌊x⌋₊ + 12 - r) / 12 := ⟨_, rfl⟩
  rw [← hc]
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h3 : 12 * c + r ≤ ⌊x⌋₊ + 12 := by omega
  have h4 : ⌊x⌋₊ + 12 < 12 * c + r + 12 := by omega
  have h3' : (12 * c : ℝ) + r ≤ ⌊x⌋₊ + 12 := by exact_mod_cast h3
  have h4' : (⌊x⌋₊ : ℝ) + 12 < 12 * c + r + 12 := by exact_mod_cast h4
  have hr' : (r : ℝ) < 12 := by exact_mod_cast hr
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  rw [abs_le]
  constructor <;> linarith

private lemma pi_eq (N : ℕ) : Nat.primeCounting N = ((Finset.Icc 1 N).filter Nat.Prime).card := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

private lemma piAP_eq (x : ℝ) : piAP x 12 1 =
    ((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 12 = 1)).card := by
  unfold piAP
  congr 1
  apply Finset.filter_congr
  intro p _
  have : ((p : ℤ) ≡ 1 [ZMOD ((12 : ℕ) : ℤ)]) ↔ p % 12 = 1 := by
    have := (Int.natCast_modEq_iff (a := p) (b := 1) (n := 12))
    rw [Int.natCast_one] at this
    rw [this]
    unfold Nat.ModEq
    simp
  rw [this]

private lemma facts (n : ℕ) (hn : 1 ≤ n) :
    (n % 12 = 9 → IsOddComposite n ∧ L2minus n = 0) ∧
    (n % 12 = 3 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 → ¬ n.Prime → L2minus n ≠ 0) ∧
    (n.Prime → n = 2 ∨ n % 2 = 1) ∧
    (n % 12 = 9 → ¬ n.Prime) := by
  have h9 : n % 12 = 9 → ¬ n.Prime := by
    intro h hp
    have := hp.eq_one_or_self_of_dvd 3 (by omega)
    omega
  refine ⟨?_, ?_, fun hp => hp.eq_two_or_odd, h9⟩
  · intro h
    have hc : IsOddComposite n := ⟨by rw [Nat.odd_iff]; omega, by omega, h9 h⟩
    exact ⟨hc, (thm_1_2_mod12 n hc).2.2.2.1 h⟩
  · intro h hnp
    have hc : IsOddComposite n := ⟨by rw [Nat.odd_iff]; omega, by omega, hnp⟩
    obtain ⟨t1, t2, -⟩ := thm_1_2_mod12 n hc
    rcases h with h | h | h | h
    · have := (t1 (by omega)).2; omega
    · have := (t2 (by omega)).2; omega
    · have := (t1 (by omega)).2; omega
    · have := (t1 (by omega)).2; omega

private lemma part1 (x : ℝ) (hx : 3 ≤ x) :
    (Zcount x : ℤ) = (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 9)).card : ℤ) +
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 1)).card : ℤ) - 1 - (piAP x 12 1 : ℤ) -
          (V1count x : ℤ) := by
  classical
  have hN : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  rw [piAP_eq]
  unfold Zcount V1count
  simp only [Finset.natCast_card_filter]
  have h1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n = 1 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']; simp; linarith
  conv_rhs => arg 1; arg 1; arg 2; rw [← h1]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  obtain ⟨f1, f2, f3, f4⟩ := facts n hn1
  by_cases hp : n.Prime
  · have hp1 : n ≠ 1 := hp.ne_one
    have hp2 := f3 hp
    have hp3 : 1 < n := hp.one_lt
    simp [IsOddComposite, hp, hp1]
    exact fun h => f4 h hp
  · by_cases hL : L2minus n = 0
    · have hl3 : ¬ (n % 12 = 3 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11) := fun h' => f2 h' hp hL
      simp [IsOddComposite, hp, hL, Nat.odd_iff]
      split_ifs <;> omega
    · have h9 : n % 12 ≠ 9 := fun h' => hL (f1 h').2
      simp [IsOddComposite, hp, hL, Nat.odd_iff]
      split_ifs <;> omega

private lemma part3_id (x : ℝ) (hx : 3 ≤ x) :
    (Vstar x : ℤ) = (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 3)).card : ℤ) +
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 5)).card : ℤ) +
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 7)).card : ℤ) +
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 11)).card : ℤ) -
      (Nat.primeCounting ⌊x⌋₊ : ℤ) + 1 + (piAP x 12 1 : ℤ) + (V1count x : ℤ) := by
  classical
  have hN : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  rw [piAP_eq, pi_eq]
  unfold Vstar V1count
  simp only [Finset.natCast_card_filter]
  have h1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n = 2 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']; simp; omega
  conv_rhs => arg 1; arg 1; arg 2; rw [← h1]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  obtain ⟨f1, f2, f3, f4⟩ := facts n hn1
  by_cases hp : n.Prime
  · have hp1 : n ≠ 1 := hp.ne_one
    have hp2 := f3 hp
    have hp3 : 1 < n := hp.one_lt
    have h9 : n % 12 ≠ 9 := fun h => f4 h hp
    simp [IsOddComposite, hp]
    split_ifs <;> omega
  · have hn2 : n ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
    by_cases hL : L2minus n = 0
    · have hl3 : ¬ (n % 12 = 3 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11) := fun h' => f2 h' hp hL
      simp [IsOddComposite, hp, hL, Nat.odd_iff]
      split_ifs <;> omega
    · have h9 : n % 12 ≠ 9 := fun h' => hL (f1 h').2
      simp [IsOddComposite, hp, hL, Nat.odd_iff]
      split_ifs <;> omega

private lemma cnt_le (x : ℝ) (hx : 0 ≤ x) (hx3 : x < 3) (P : ℕ → Prop) (_ : DecidablePred P) :
    (((Finset.Icc 1 ⌊x⌋₊).filter P).card : ℝ) ≤ 2 := by
  have h1 : ⌊x⌋₊ < 3 := (Nat.floor_lt hx).2 (by exact_mod_cast hx3)
  have h2 := Finset.card_filter_le (Finset.Icc 1 ⌊x⌋₊) P
  rw [Nat.card_Icc] at h2
  have : ((Finset.Icc 1 ⌊x⌋₊).filter P).card ≤ 2 := by omega
  exact_mod_cast this

private lemma part2 : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(Zcount x : ℝ) - (x / 6 - (piAP x 12 1 : ℝ) - (V1count x : ℝ))| ≤ C := by
  refine ⟨7, fun x hx => ?_⟩
  by_cases h3 : 3 ≤ x
  · have e := part1 x h3
    have e' : (Zcount x : ℝ) = (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 9)).card : ℝ) +
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 1)).card : ℝ) - 1 - (piAP x 12 1 : ℝ) -
          (V1count x : ℝ) := by exact_mod_cast e
    have a9 := card_mod_real x (by linarith) 9 (by norm_num) (by norm_num)
    have a1 := card_mod_real x (by linarith) 1 (by norm_num) (by norm_num)
    rw [e']
    rw [abs_le] at a9 a1 ⊢
    constructor <;> linarith [a9.1, a9.2, a1.1, a1.2]
  · rw [not_le] at h3
    have hx0 : 0 ≤ x := by linarith
    have z1 : (Zcount x : ℝ) ≤ 2 := by unfold Zcount; exact cnt_le x hx0 h3 _ _
    have z2 : (piAP x 12 1 : ℝ) ≤ 2 := by unfold piAP; exact cnt_le x hx0 h3 _ _
    have z3 : (V1count x : ℝ) ≤ 2 := by unfold V1count; exact cnt_le x hx0 h3 _ _
    have n1 : (0 : ℝ) ≤ Zcount x := Nat.cast_nonneg _
    have n2 : (0 : ℝ) ≤ piAP x 12 1 := Nat.cast_nonneg _
    have n3 : (0 : ℝ) ≤ V1count x := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith

private lemma part3 : ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      |(Vstar x : ℝ) - (x / 3 - (Nat.primeCounting ⌊x⌋₊ : ℝ) + (piAP x 12 1 : ℝ) + (V1count x : ℝ))| ≤ C := by
  refine ⟨9, fun x h3 => ?_⟩
  have e := part3_id x h3
  have e' : (Vstar x : ℝ) = (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 3)).card : ℝ) +
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 5)).card : ℝ) +
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 7)).card : ℝ) +
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 11)).card : ℝ) -
      (Nat.primeCounting ⌊x⌋₊ : ℝ) + 1 + (piAP x 12 1 : ℝ) + (V1count x : ℝ) := by exact_mod_cast e
  have a3 := card_mod_real x (by linarith) 3 (by norm_num) (by norm_num)
  have a5 := card_mod_real x (by linarith) 5 (by norm_num) (by norm_num)
  have a7 := card_mod_real x (by linarith) 7 (by norm_num) (by norm_num)
  have a11 := card_mod_real x (by linarith) 11 (by norm_num) (by norm_num)
  rw [e']
  rw [abs_le] at a3 a5 a7 a11 ⊢
  constructor <;> linarith [a3.1, a3.2, a5.1, a5.2, a7.1, a7.2, a11.1, a11.2]

end P245CDens

theorem _root_.P2MRelease.sol_L2MinusVanishing_prop_3_1_density :
    (∀ x : ℝ, 3 ≤ x →
      (Zcount x : ℤ) = (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 9)).card : ℤ) +
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 1)).card : ℤ) - 1 - (piAP x 12 1 : ℤ) -
          (V1count x : ℤ)) ∧
    (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(Zcount x : ℝ) - (x / 6 - (piAP x 12 1 : ℝ) - (V1count x : ℝ))| ≤ C) ∧
    (∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      |(Vstar x : ℝ) - (x / 3 - (Nat.primeCounting ⌊x⌋₊ : ℝ) + (piAP x 12 1 : ℝ) + (V1count x : ℝ))| ≤ C) :=
  ⟨P245CDens.part1, P245CDens.part2, P245CDens.part3⟩
