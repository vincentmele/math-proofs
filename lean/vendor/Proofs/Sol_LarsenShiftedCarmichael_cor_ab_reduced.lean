/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_ab_reduced`, Prove2Me theorem ed7cee5c-caef-5e35-a48e-4fdc2e54944c
  https://prove2.me/theorems/ed7cee5c-caef-5e35-a48e-4fdc2e54944c
Submission 0aac4ac4-7d1c-4dcb-aa4c-257d7567eef5 by vincentmele,
  submitted 2026-12-31 03:02 UTC, accepted 2026-12-31 03:10 UTC.
Statement by vincentmele, published 2026-12-31 02:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 03:10 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_ab_reduced`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Theorems.Thm_LarsenShiftedCarmichael_thm_ab_iff
import Theorems.Thm_LarsenShiftedCarmichael_thm_ab_compat

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_ab_reduced (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ), Int.gcd r m = 1 →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ)) ↔
    ((a = 1 ∧ (b ≡ 1 [ZMOD 12] ∨ b ≡ 11 [ZMOD 12])) ∨ (a = -1 ∧ b ≡ 11 [ZMOD 12])) := by
  obtain ⟨c, hc⟩ := hb
  constructor
  · intro H
    by_contra hcon
    have hcomp : ∀ r : ℤ, Int.gcd r ((12 : ℕ) : ℤ) = 1 → IsABCompatible a b r 12 := by
      intro r hr
      exact (thm_ab_iff a b ha ⟨c, hc⟩ 12 (by norm_num) r).2.2 (H 12 (by norm_num) r hr)
    rcases ha with rfl | rfl
    · -- a = 1
      have hb' : b % 12 = 3 ∨ b % 12 = 5 ∨ b % 12 = 7 ∨ b % 12 = 9 := by
        unfold Int.ModEq at hcon
        omega
      have key : ∀ r : ℤ, Int.gcd r ((12 : ℕ) : ℤ) = 1 → (4 : ℤ) ∣ 12 → ¬ (4 : ℤ) ∣ r - b →
          ((3 : ℤ) ∣ b ∨ ¬ (3 : ℤ) ∣ r - b) → ¬ PlusMinusOne12 r → False := by
        intro r hr h4 h4' h3 hpm
        have h := (hcomp r hr)
        unfold IsABCompatible at h
        rw [hr] at h
        have := h.2.2.2.2.2.2.2 rfl ⟨by norm_num, h4'⟩ (by
          rcases h3 with h3 | h3
          · exact Or.inl h3
          · exact Or.inr ⟨by norm_num, h3⟩) (by norm_num)
        apply hpm
        simpa using this
      rcases hb' with h | h | h | h
      · exact key 5 (by decide) (by norm_num) (by omega) (Or.inl (by omega)) (by
          unfold PlusMinusOne12 Int.ModEq; omega)
      · exact key 7 (by decide) (by norm_num) (by omega) (Or.inr (by omega)) (by
          unfold PlusMinusOne12 Int.ModEq; omega)
      · exact key 5 (by decide) (by norm_num) (by omega) (Or.inr (by omega)) (by
          unfold PlusMinusOne12 Int.ModEq; omega)
      · exact key 7 (by decide) (by norm_num) (by omega) (Or.inl (by omega)) (by
          unfold PlusMinusOne12 Int.ModEq; omega)
    · -- a = -1
      have hb' : b % 4 = 1 ∨ (b % 4 = 3 ∧ b % 3 ≠ 2) := by
        unfold Int.ModEq at hcon
        omega
      rcases hb' with h | ⟨h4, h3⟩
      · have h7 := hcomp 7 (by decide)
        unfold IsABCompatible at h7
        rw [show Int.gcd 7 ((12 : ℕ) : ℤ) = 1 by decide] at h7
        have := (h7.2.2.2.2.2.2.1 rfl).1 ⟨by norm_num, by omega⟩
        unfold Int.ModEq at this
        simp at this
      · have h5 := hcomp 5 (by decide)
        unfold IsABCompatible at h5
        rw [show Int.gcd 5 ((12 : ℕ) : ℤ) = 1 by decide] at h5
        have hN3 : ABN3 b 5 12 := by
          rcases (by omega : (3 : ℤ) ∣ b ∨ ¬ (3 : ℤ) ∣ b) with h3b | h3b
          · exact Or.inl h3b
          · exact Or.inr ⟨by norm_num, by omega⟩
        have := (h5.2.2.2.2.2.2.1 rfl).2 hN3 (by norm_num)
        unfold Int.ModEq at this
        simp at this
  · intro hcond m hm r hr ε hε
    refine thm_ab_compat a b ha ⟨c, hc⟩ m hm r ?_ ε hε
    unfold IsABCompatible
    rw [hr]
    have hl : lambdaA a 1 = 2 := by simp [lambdaA]
    rw [hl]
    have h2m : (2 : ℤ) ∣ (m : ℤ) → ¬ (2 : ℤ) ∣ r := by
      intro h2 h2r
      have := Int.dvd_coe_gcd h2r h2
      rw [hr] at this
      omega
    have h3m : (3 : ℤ) ∣ (m : ℤ) → ¬ (3 : ℤ) ∣ r := by
      intro h2 h2r
      have := Int.dvd_coe_gcd h2r h2
      rw [hr] at this
      omega
    have h4m : (4 : ℤ) ∣ (m : ℤ) → ¬ (2 : ℤ) ∣ r := fun h => h2m (dvd_trans (by norm_num) h)
    refine ⟨odd_one, squarefree_one, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · -- (b, 2) = 1
      have h := Nat.coprime_two_right.2 (Int.natAbs_odd.2 (⟨c, hc⟩ : Odd b))
      simpa [Int.gcd] using h
    · -- C2
      have h1 : Nat.gcd 2 m ∣ 2 := Nat.gcd_dvd_left 2 m
      rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
      · rw [h]; simp
      · rw [h]
        have h2 : 2 ∣ m := by rw [← h]; exact Nat.gcd_dvd_right 2 m
        have := h2m (by exact_mod_cast h2)
        push_cast
        omega
    · -- C3, a = -1
      intro hA
      simp only [Nat.cast_one, Int.ediv_one, Nat.div_one]
      have hb11 : b % 12 = 11 := by
        rcases hcond with ⟨h1, -⟩ | ⟨-, h11⟩
        · rw [hA] at h1; norm_num at h1
        · unfold Int.ModEq at h11; omega
      refine ⟨fun hN => ?_, fun hN h3 => ?_⟩
      · obtain ⟨h4, h4'⟩ := hN
        have := h4m (by exact_mod_cast h4)
        unfold Int.ModEq
        omega
      · have h3' : (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h3
        have := h3m h3'
        unfold Int.ModEq
        rcases hN with h3b | ⟨-, h3r⟩
        · omega
        · omega
    · -- C3, a = 1
      intro hA hN4 hN3 h3
      simp only [Nat.cast_one, Int.ediv_one, Nat.div_one] at h3 ⊢
      have hb12 : b % 12 = 1 ∨ b % 12 = 11 := by
        rcases hcond with ⟨-, h1⟩ | ⟨h1, -⟩
        · unfold Int.ModEq at h1; omega
        · rw [hA] at h1; norm_num at h1
      obtain ⟨h4, h4'⟩ := hN4
      have hr2 := h4m (by exact_mod_cast h4)
      have h3' : (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h3
      have hr3 := h3m h3'
      unfold PlusMinusOne12 Int.ModEq
      have hr12 : r % 12 = 0 ∨ r % 12 = 1 ∨ r % 12 = 2 ∨ r % 12 = 3 ∨ r % 12 = 4 ∨ r % 12 = 5 ∨
          r % 12 = 6 ∨ r % 12 = 7 ∨ r % 12 = 8 ∨ r % 12 = 9 ∨ r % 12 = 10 ∨ r % 12 = 11 := by omega
      rcases hN3 with h3b | ⟨-, h3r⟩
      · omega
      · rcases hb12 with hb | hb <;>
          rcases hr12 with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
