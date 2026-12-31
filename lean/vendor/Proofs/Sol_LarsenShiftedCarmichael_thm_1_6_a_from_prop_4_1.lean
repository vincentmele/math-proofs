/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_1_6_a_from_prop_4_1`, Prove2Me theorem bacde737-6d8e-56c6-8523-2419e47e73f4
  https://prove2.me/theorems/bacde737-6d8e-56c6-8523-2419e47e73f4
Submission 4f9d4440-9d97-442e-b7ee-5652766cbf62 by vincentmele,
  submitted 2026-12-28 01:36 UTC, accepted 2026-12-28 01:36 UTC.
Statement by vincentmele, published 2026-12-27 18:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:36 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_6_a_from_prop_4_1`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_carmichael_class_step
import Theorems.Thm_LarsenShiftedCarmichael_p246b_transfer

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_6_a_from_prop_4_1 (hseed : SeedProperty (1 / 108)) (m : ℕ) (hm : 1 ≤ m) (r : ℤ)
    (hr : Int.gcd r m = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.ncard : ℝ) := by
  -- Dirichlet: a prime p₀ > max m 3 with p₀ ≡ r (mod m)
  haveI : NeZero m := ⟨by omega⟩
  have hunit : IsUnit (r : ZMod m) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hr
  obtain ⟨p₀, hgt, hp₀, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (max m 3)
  have hp₀m : m < p₀ := lt_of_le_of_lt (le_max_left _ _) hgt
  have hp₀3 : 3 < p₀ := lt_of_le_of_lt (le_max_right _ _) hgt
  have hp₀r : (p₀ : ℤ) ≡ r [ZMOD m] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simpa using hmod
  have hp0 : 0 < p₀ := hp₀.pos
  set q₀ : ℕ := Nat.lcm 4 (Nat.lcm m (p₀ - 1)) with hq₀
  have hq0 : 0 < q₀ := Nat.lcm_pos (by norm_num) (Nat.lcm_pos (by omega) (by omega))
  have h4q : 4 ∣ q₀ := Nat.dvd_lcm_left _ _
  have hqeven : Even q₀ := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h4q)
  have hodd : Odd p₀ := hp₀.odd_of_ne_two (by omega)
  have hnotE : ¬ InE (1 * (p₀ : ℤ)) := by
    rintro ⟨s, -, h | h⟩ <;> nlinarith [sq_nonneg s, (by exact_mod_cast hp0 : (0 : ℤ) < p₀)]
  have hg1 : Int.gcd ((q₀ : ℤ) - 1) q₀ = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    exact ⟨-1, 1, by ring⟩
  have hg2 : Int.gcd (((q₀ : ℤ) - 1) - 1) q₀ = 2 := by
    have h1 : ((Int.gcd (((q₀ : ℤ) - 1) - 1) q₀ : ℕ) : ℤ) ∣ (q₀ : ℤ) := Int.gcd_dvd_right _ _
    have h2 : ((Int.gcd (((q₀ : ℤ) - 1) - 1) q₀ : ℕ) : ℤ) ∣ ((q₀ : ℤ) - 1) - 1 := Int.gcd_dvd_left _ _
    have h3 : ((Int.gcd (((q₀ : ℤ) - 1) - 1) q₀ : ℕ) : ℤ) ∣ 2 := by
      have := dvd_sub h1 h2
      have e : (q₀ : ℤ) - (((q₀ : ℤ) - 1) - 1) = 2 := by ring
      rwa [e] at this
    have h3' : Int.gcd (((q₀ : ℤ) - 1) - 1) q₀ ∣ 2 := by exact_mod_cast h3
    have h4 : 2 ∣ Int.gcd (((q₀ : ℤ) - 1) - 1) q₀ := by
      apply Int.dvd_gcd
      · have : (2 : ℤ) ∣ q₀ := by exact_mod_cast even_iff_two_dvd.1 hqeven
        omega
      · exact_mod_cast even_iff_two_dvd.1 hqeven
    exact Nat.dvd_antisymm h3' h4
  have hseed' := hseed 1 1 p₀ q₀ ((q₀ : ℤ) - 1) 2 (Or.inl rfl) odd_one hp0 hodd hp₀.squarefree
    (by simp) hnotE hq0 hqeven hg1 hg2 (by norm_num) (by norm_num) (by intro h; norm_num at h)
  refine p246b_transfer p₀ hp0
    (fun y => {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ y ∧ Nat.Coprime N (2 * (1 : ℤ).natAbs * p₀ * q₀) ∧
      N.primeFactors.card ≡ 2 [MOD 2] ∧
      ∀ p ∈ N.primeFactors, (p : ℤ) ≡ (q₀ : ℤ) - 1 [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((p₀ : ℤ) * N - 1)})
    (fun x => {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x})
    (fun ε hε => by simpa only [seedCount] using hseed' ε hε)
    (fun y N hN => hN.2.1) (fun x n hn => hn.2.2) ?_ ε hε
  intro y N hN hN1
  obtain ⟨hNsq, hNy, hNcop, hNω, hNp⟩ := hN
  have hcop : Nat.Coprime N (2 * p₀) :=
    Nat.Coprime.coprime_dvd_right ⟨q₀, by simp⟩ hNcop
  obtain ⟨h1, h2⟩ := carmichael_class_step m hm r hr p₀ hp₀ hp₀m hp₀3 hp₀r q₀ hq₀ N hN1 hNsq hcop hNω hNp
  refine ⟨h1, h2, ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_left hNy (Nat.cast_nonneg _)
