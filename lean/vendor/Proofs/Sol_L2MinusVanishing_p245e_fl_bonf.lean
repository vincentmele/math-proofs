/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_fl_bonf`, Prove2Me theorem 06606e80-7782-5704-a5dd-d59d107e05da
  https://prove2.me/theorems/06606e80-7782-5704-a5dd-d59d107e05da
Submission d344f2a8-935e-4d80-bb52-a2d0eae0cdb1 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC.
Statement by vincentmele, published 2026-12-27 01:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_bonf`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

/-!
# Bonferroni's inequalities with the first omitted term (child `p245e_fl_bonf`)

For a finite set `T` and weights `0 ≤ y p ≤ 1`, the truncated sum
`G_m = ∑_{S ⊆ T, |S| ≤ m} (-1)^{|S|} ∏_{p ∈ S} y p` satisfies
`0 ≤ (-1)^m (G_m - ∏_{p ∈ T} (1 - y p)) ≤ e_{m+1}(y) ≤ (∑ y)^{m+1} / (m+1)!`,
`e_k` being the `k`-th elementary symmetric sum. Proof by induction on `T`:
`(-1)^{m+1} Δ_{m+1}(T ∪ {q}) = (-1)^{m+1} Δ_{m+1}(T) + y_q (-1)^m Δ_m(T)`.
-/

open Finset

namespace P245eBonf

private noncomputable def G (T : Finset ℕ) (m : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ S ∈ T.powerset, if S.card ≤ m then (-1 : ℝ) ^ S.card * ∏ p ∈ S, y p else 0

private noncomputable def E (T : Finset ℕ) (k : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ S ∈ T.powerset, if S.card = k then ∏ p ∈ S, y p else 0

private lemma G_zero (T : Finset ℕ) (y : ℕ → ℝ) : G T 0 y = 1 := by
  unfold G
  rw [Finset.sum_eq_single (∅ : Finset ℕ)]
  · simp
  · intro b _ hb
    have : b.card ≠ 0 := by
      intro h; exact hb (Finset.card_eq_zero.mp h)
    simp [Nat.pos_of_ne_zero this, Nat.le_zero, this]
  · intro h; exact absurd (Finset.empty_mem_powerset T) h

private lemma E_zero (T : Finset ℕ) (y : ℕ → ℝ) : E T 0 y = 1 := by
  unfold E
  rw [Finset.sum_eq_single (∅ : Finset ℕ)]
  · simp
  · intro b _ hb
    have : b.card ≠ 0 := by
      intro h; exact hb (Finset.card_eq_zero.mp h)
    simp [this]
  · intro h; exact absurd (Finset.empty_mem_powerset T) h

private lemma G_empty (m : ℕ) (y : ℕ → ℝ) : G ∅ m y = 1 := by
  simp [G]

private lemma E_empty_succ (k : ℕ) (y : ℕ → ℝ) : E ∅ (k + 1) y = 0 := by
  simp [E]

private lemma G_insert_succ {q : ℕ} {T : Finset ℕ} (hq : q ∉ T) (m : ℕ) (y : ℕ → ℝ) :
    G (insert q T) (m + 1) y = G T (m + 1) y - y q * G T m y := by
  unfold G
  rw [Finset.sum_powerset_insert hq, sub_eq_add_neg]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hqt : q ∉ t := fun h => hq (Finset.mem_powerset.mp ht h)
  rw [Finset.card_insert_of_notMem hqt, Finset.prod_insert hqt]
  by_cases h : t.card ≤ m
  · rw [if_pos (by omega), if_pos h]; ring
  · rw [if_neg (by omega), if_neg h]; ring

private lemma E_insert_succ {q : ℕ} {T : Finset ℕ} (hq : q ∉ T) (k : ℕ) (y : ℕ → ℝ) :
    E (insert q T) (k + 1) y = E T (k + 1) y + y q * E T k y := by
  unfold E
  rw [Finset.sum_powerset_insert hq]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hqt : q ∉ t := fun h => hq (Finset.mem_powerset.mp ht h)
  rw [Finset.card_insert_of_notMem hqt, Finset.prod_insert hqt]
  by_cases h : t.card = k
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]; ring

private lemma prod_one_sub_mem {T : Finset ℕ} {y : ℕ → ℝ} (hy : ∀ p ∈ T, 0 ≤ y p ∧ y p ≤ 1) :
    0 ≤ ∏ p ∈ T, (1 - y p) ∧ ∏ p ∈ T, (1 - y p) ≤ 1 := by
  constructor
  · apply Finset.prod_nonneg; intro p hp; linarith [(hy p hp).2]
  · apply Finset.prod_le_one
    · intro p hp; linarith [(hy p hp).2]
    · intro p hp; linarith [(hy p hp).1]

private lemma bonf_aux (y : ℕ → ℝ) (T : Finset ℕ) (hy : ∀ p ∈ T, 0 ≤ y p ∧ y p ≤ 1) :
    ∀ m : ℕ, 0 ≤ (-1 : ℝ) ^ m * (G T m y - ∏ p ∈ T, (1 - y p)) ∧
      (-1 : ℝ) ^ m * (G T m y - ∏ p ∈ T, (1 - y p)) ≤ E T (m + 1) y := by
  induction T using Finset.induction_on with
  | empty =>
    intro m
    simp [G_empty, E_empty_succ]
  | insert q T hq ih =>
    have hyT : ∀ p ∈ T, 0 ≤ y p ∧ y p ≤ 1 := fun p hp => hy p (Finset.mem_insert_of_mem hp)
    have hyq := hy q (Finset.mem_insert_self q T)
    have ih' := ih hyT
    intro m
    rw [Finset.prod_insert hq]
    cases m with
    | zero =>
      have h0 := ih' 0
      rw [G_zero] at h0 ⊢
      rw [E_insert_succ hq 0 y, E_zero]
      have hP := prod_one_sub_mem hyT
      simp only [pow_zero, one_mul] at h0 ⊢
      constructor
      · nlinarith [hP.1, hP.2, hyq.1, hyq.2]
      · nlinarith [hP.1, hP.2, hyq.1, hyq.2, h0.2]
    | succ m' =>
      have ha := ih' (m' + 1)
      have hb := ih' m'
      rw [G_insert_succ hq m' y, E_insert_succ hq (m' + 1) y]
      have key : (-1 : ℝ) ^ (m' + 1) *
          (G T (m' + 1) y - y q * G T m' y - (1 - y q) * ∏ p ∈ T, (1 - y p)) =
          (-1 : ℝ) ^ (m' + 1) * (G T (m' + 1) y - ∏ p ∈ T, (1 - y p)) +
            y q * ((-1 : ℝ) ^ m' * (G T m' y - ∏ p ∈ T, (1 - y p))) := by
        rw [pow_succ]; ring
      rw [key]
      constructor
      · have := mul_nonneg hyq.1 hb.1
        linarith [ha.1]
      · have := mul_le_mul_of_nonneg_left hb.2 hyq.1
        linarith [ha.2]

private lemma pow_succ_add_le (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    s ^ (n + 1) + (n + 1) * t * s ^ n ≤ (s + t) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ s + t := by linarith
    have h2 : (s + t) ^ (n + 1 + 1) = (s + t) * (s + t) ^ (n + 1) := by ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left ih h1
    have h4 : 0 ≤ (n + 1 : ℝ) * t * t * s ^ n := by positivity
    have e : (s + t) * (s ^ (n + 1) + (n + 1) * t * s ^ n) =
        s ^ (n + 1 + 1) + (n + 1 + 1) * t * s ^ (n + 1) + (n + 1) * t * t * s ^ n := by ring
    push_cast
    linarith [h3, h4, e]

private lemma E_le (y : ℕ → ℝ) (T : Finset ℕ) (hy : ∀ p ∈ T, 0 ≤ y p) :
    ∀ k : ℕ, E T k y ≤ (∑ p ∈ T, y p) ^ k / (k.factorial : ℝ) := by
  induction T using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp [E_zero]
    | succ k => simp [E_empty_succ]
  | insert q T hq ih =>
    have hyT : ∀ p ∈ T, 0 ≤ y p := fun p hp => hy p (Finset.mem_insert_of_mem hp)
    have hyq := hy q (Finset.mem_insert_self q T)
    have ih' := ih hyT
    intro k
    cases k with
    | zero => simp [E_zero]
    | succ k =>
      rw [E_insert_succ hq k y, Finset.sum_insert hq]
      set s := ∑ p ∈ T, y p with hs
      have hs0 : 0 ≤ s := Finset.sum_nonneg hyT
      have h1 := ih' (k + 1)
      have h2 := mul_le_mul_of_nonneg_left (ih' k) hyq
      have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hf1 : ((k + 1).factorial : ℝ) = (k + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h3 := pow_succ_add_le s (y q) hs0 hyq k
      have hf2 : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      have h4 : s ^ (k + 1) / ((k + 1).factorial : ℝ) + y q * (s ^ k / (k.factorial : ℝ)) ≤
          (y q + s) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [hf1, add_comm (y q) s]
        rw [div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
        have : y q * (s ^ k / (k.factorial : ℝ)) * ((k + 1) * (k.factorial : ℝ)) =
            (k + 1) * y q * s ^ k := by
          field_simp
        linarith [this, h3]
      linarith [h1, h2, h4]

end P245eBonf

open P245eBonf in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_fl_bonf (T : Finset ℕ) (m : ℕ) (y : ℕ → ℝ) (hy : ∀ p ∈ T, 0 ≤ y p ∧ y p ≤ 1) :
    0 ≤ (-1 : ℝ) ^ m * ((∑ S ∈ T.powerset with S.card ≤ m, (-1 : ℝ) ^ S.card * ∏ p ∈ S, y p) -
        ∏ p ∈ T, (1 - y p)) ∧
    (-1 : ℝ) ^ m * ((∑ S ∈ T.powerset with S.card ≤ m, (-1 : ℝ) ^ S.card * ∏ p ∈ S, y p) -
        ∏ p ∈ T, (1 - y p)) ≤ (∑ p ∈ T, y p) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hG : (∑ S ∈ T.powerset with S.card ≤ m, (-1 : ℝ) ^ S.card * ∏ p ∈ S, y p) = G T m y := by
    rw [Finset.sum_filter]; rfl
  rw [hG]
  have h := bonf_aux y T hy m
  have hE := E_le y T (fun p hp => (hy p hp).1) (m + 1)
  exact ⟨h.1, h.2.trans hE⟩
