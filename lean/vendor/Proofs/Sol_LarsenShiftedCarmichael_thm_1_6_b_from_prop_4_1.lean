/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_1_6_b_from_prop_4_1`, Prove2Me theorem 82cd01a7-a7e4-54ea-8b3a-bf8b323a9a33
  https://prove2.me/theorems/82cd01a7-a7e4-54ea-8b3a-bf8b323a9a33
Submission 7dcfaf89-a46c-436c-b4d9-49909c6efba2 by vincentmele,
  submitted 2026-12-28 01:37 UTC, accepted 2026-12-28 01:38 UTC.
Statement by vincentmele, published 2026-12-27 18:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:38 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_6_b_from_prop_4_1`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_lucas_carmichael_class_step
import Theorems.Thm_LarsenShiftedCarmichael_p246b_transfer

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_6_b_from_prop_4_1 (hseed : SeedProperty (1 / 108)) (m : ℕ) (hm : 1 ≤ m) (r : ℤ)
    (hr : Int.gcd r m = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.ncard : ℝ) := by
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
  set q₀ : ℕ := Nat.lcm 4 (Nat.lcm m (p₀ + 1)) with hq₀
  have hq0 : 0 < q₀ := Nat.lcm_pos (by norm_num) (Nat.lcm_pos (by omega) (by omega))
  have h4q : 4 ∣ q₀ := Nat.dvd_lcm_left _ _
  have hqeven : Even q₀ := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h4q)
  have hodd : Odd p₀ := hp₀.odd_of_ne_two (by omega)
  -- `-p₀ ∉ E`: p₀ is a prime above 3
  have hnotE : ¬ InE ((-1 : ℤ) * (p₀ : ℤ)) := by
    rintro ⟨s, -, h | h⟩
    · have h1 : (p₀ : ℤ) = ((s.natAbs : ℕ) : ℤ) ^ 2 := by rw [Int.natAbs_sq]; linarith
      have h2 : p₀ = s.natAbs ^ 2 := by exact_mod_cast h1
      rcases hp₀.eq_one_or_self_of_dvd s.natAbs ⟨s.natAbs, by rw [h2]; ring⟩ with h3 | h3
      · rw [h3] at h2; omega
      · rw [h3] at h2; nlinarith
    · have h1 : (p₀ : ℤ) = 3 * ((s.natAbs : ℕ) : ℤ) ^ 2 := by rw [Int.natAbs_sq]; linarith
      have h2 : p₀ = 3 * s.natAbs ^ 2 := by exact_mod_cast h1
      rcases hp₀.eq_one_or_self_of_dvd s.natAbs ⟨3 * s.natAbs, by rw [h2]; ring⟩ with h3 | h3
      · rw [h3] at h2; omega
      · rw [h3] at h2; nlinarith
  have hg2 : Int.gcd (1 - (-1 : ℤ)) q₀ = 2 := by
    have : (1 - (-1 : ℤ)) = ((2 : ℕ) : ℤ) := by norm_num
    rw [this, Int.gcd_natCast_natCast]
    exact Nat.gcd_eq_left (even_iff_two_dvd.1 hqeven)
  have hseed' := hseed (-1) (-1) p₀ q₀ 1 2 (Or.inr rfl) ⟨-1, by norm_num⟩ hp0 hodd hp₀.squarefree
    (by simp) hnotE hq0 hqeven (by simp) hg2 (by norm_num) (by norm_num) (fun _ => by norm_num)
  refine p246b_transfer p₀ hp0
    (fun y => {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ y ∧ Nat.Coprime N (2 * (-1 : ℤ).natAbs * p₀ * q₀) ∧
      N.primeFactors.card ≡ 2 [MOD 2] ∧
      ∀ p ∈ N.primeFactors, (p : ℤ) ≡ 1 [ZMOD q₀] ∧ ((p : ℤ) - -1) ∣ ((p₀ : ℤ) * N - -1)})
    (fun x => {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x})
    (fun ε hε => by simpa only [seedCount] using hseed' ε hε)
    (fun y N hN => hN.2.1) (fun x n hn => hn.2.2) ?_ ε hε
  intro y N hN hN1
  obtain ⟨hNsq, hNy, hNcop, hNω, hNp⟩ := hN
  have hcop : Nat.Coprime N (2 * p₀ * q₀) := by simpa using hNcop
  have hNp' : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ 1 [ZMOD q₀] ∧ ((p : ℤ) + 1) ∣ ((p₀ : ℤ) * N + 1) := by
    intro p hp
    have := hNp p hp
    simpa only [sub_neg_eq_add] using this
  obtain ⟨h1, h2⟩ := lucas_carmichael_class_step m hm r hr p₀ hp₀ hp₀m hp₀3 hp₀r q₀ hq₀ N hN1 hNsq hcop hNω hNp'
  refine ⟨h1, h2, ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_left hNy (Nat.cast_nonneg _)
