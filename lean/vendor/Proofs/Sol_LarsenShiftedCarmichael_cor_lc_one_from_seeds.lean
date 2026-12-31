/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_lc_one_from_seeds`, Prove2Me theorem adb99a18-473f-5dfb-8d41-45fd2313fa52
  https://prove2.me/theorems/adb99a18-473f-5dfb-8d41-45fd2313fa52
Submission 1890903d-32ae-4eb0-b897-be8055203b6d by vincentmele,
  submitted 2026-12-30 19:37 UTC, accepted 2026-12-30 19:40 UTC.
Statement by vincentmele, published 2026-12-30 18:58 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 19:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_one_from_seeds`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_lc_witness_odd_from_seeds

namespace P261C
open LarsenShiftedCarmichael

private lemma lc_kor {n : ℕ} (h : ABCarmichael.IsABCarmichael (-1) (-1) n) :
    ∀ p ∈ n.primeFactors, p + 1 ∣ n + 1 := by
  intro p hp
  have h1 := h.2.2.2.2 p hp
  have h2 : ((p + 1 : ℕ) : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by
    push_cast
    simpa [sub_neg_eq_add] using h1
  exact_mod_cast h2

private lemma lc_odd {n : ℕ} (h : ABCarmichael.IsABCarmichael (-1) (-1) n) : Odd n := by
  by_contra hev
  have h2 : 2 ∣ n := by
    rcases Nat.even_or_odd n with he | ho
    · exact even_iff_two_dvd.1 he
    · exact absurd ho hev
  have hn1 : 1 < n := h.1
  have hnp : ¬ n.Prime := h.2.1
  have hsq : Squarefree n := h.2.2.1
  have hn4 : 4 ≤ n := by
    rcases h2 with ⟨k, hk⟩
    have : k ≠ 1 := by
      rintro rfl
      exact hnp (by rw [hk]; exact Nat.prime_two)
    omega
  obtain ⟨k, hk⟩ := h2
  have hk2 : 2 ≤ k := by omega
  set q := k.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqk : q ∣ k := Nat.minFac_dvd k
  have hqn : q ∣ n := by rw [hk]; exact Dvd.dvd.mul_left hqk 2
  have hq2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hqk
    obtain ⟨j, hj⟩ := hqk
    have : 2 * 2 ∣ n := ⟨j, by rw [hk, hj]; ring⟩
    have := hsq 2 this
    exact absurd this (by norm_num)
  have hmem : q ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]; exact ⟨hqp, hqn, by omega⟩
  have h3 := lc_kor h q hmem
  have hodd := hqp.odd_of_ne_two hq2
  have h4 : 2 ∣ q + 1 := by
    obtain ⟨j, hj⟩ := hodd
    exact ⟨j + 1, by omega⟩
  have h5 := h4.trans h3
  omega

private lemma lam_dvd_iff (M L : ℕ) :
    lambdaA (-1) M ∣ L ↔ (M = 1 → 2 ∣ L) ∧ ∀ p ∈ M.primeFactors, p + 1 ∣ L := by
  unfold lambdaA
  by_cases hM : M = 1
  · subst hM; simp
  · simp only [if_neg hM, Finset.lcm_dvd_iff]
    constructor
    · intro h
      refine ⟨fun h1 => absurd h1 hM, fun p hp => ?_⟩
      have := h p hp
      have e : (((p : ℤ) - (-1)).natAbs) = p + 1 := by omega
      rwa [e] at this
    · rintro ⟨-, h⟩ p hp
      have e : (((p : ℤ) - (-1)).natAbs) = p + 1 := by omega
      rw [e]; exact h p hp

private lemma lam_dvd_self {n : ℕ} (h : ABCarmichael.IsABCarmichael (-1) (-1) n) :
    lambdaA (-1) n ∣ n + 1 := by
  have hn0 : n ≠ 0 := by have := h.1; omega
  refine (lam_dvd_iff n (n + 1)).2 ⟨fun _ => ?_, fun p hp => ?_⟩
  · obtain ⟨j, hj⟩ := lc_odd h
    exact ⟨j + 1, by omega⟩
  · exact lc_kor h p hp

/-- Congruent integers have the same gcd with the modulus. -/
private theorem gcd_congr_mod (x y : ℤ) (n : ℕ) (h : x ≡ y [ZMOD n]) : Int.gcd x n = Int.gcd y n := by
  have key : ∀ x y : ℤ, (n : ℤ) ∣ y - x → Int.gcd y n ∣ Int.gcd x n := by
    intro x y hxy
    have hy : ((Int.gcd y n : ℕ) : ℤ) ∣ y := Int.gcd_dvd_left y n
    have hn : ((Int.gcd y n : ℕ) : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_right y n
    have h2 : ((Int.gcd y n : ℕ) : ℤ) ∣ x := by
      have : x = y - (y - x) := by ring
      rw [this]; exact dvd_sub hy (dvd_trans hn hxy)
    have h3 := Int.dvd_coe_gcd h2 hn
    exact_mod_cast h3
  have h1 : (n : ℤ) ∣ y - x := Int.modEq_iff_dvd.1 h
  have h1' : (n : ℤ) ∣ x - y := by
    have := dvd_neg.2 h1
    rwa [neg_sub] at this
  exact Nat.dvd_antisymm (key y x h1') (key x y h1)

private lemma wit_of_lc {m : ℕ} (hm : 0 < m) {r : ℤ} {n₁ : ℕ}
    (h : ABCarmichael.IsABCarmichael (-1) (-1) n₁) (hr : (n₁ : ℤ) ≡ r [ZMOD m]) :
    LCOddOrderWitness r m n₁ := by
  have hn0 : 0 < n₁ := by have := h.1; omega
  have hlam := lam_dvd_self h
  have hodd := lc_odd h
  have hgcd : Nat.gcd n₁ m = Int.gcd r m := by
    have := gcd_congr_mod (n₁ : ℤ) r m hr
    rw [← this]
    exact (Int.gcd_natCast_natCast n₁ m).symm
  have hbase : LCWitnessBase r m n₁ := by
    refine ⟨hn0, by have := h.1; omega, ?_, h.2.2.1, ?_, hgcd⟩
    · rintro rfl; exact h.2.1 Nat.prime_three
    · refine Nat.Coprime.mul_right (Nat.coprime_two_right.2 hodd) ?_
      have hc : Nat.Coprime n₁ (n₁ + 1) := by simp
      exact Nat.Coprime.coprime_dvd_right hlam hc
  refine ⟨hbase, 1, ⟨?_, ?_⟩, ?_⟩
  · have h1 : (lambdaA (-1) n₁ : ℤ) ∣ ((n₁ + 1 : ℕ) : ℤ) := by exact_mod_cast hlam
    refine Int.modEq_iff_dvd.2 ?_
    have := dvd_neg.2 h1
    have e : -((n₁ + 1 : ℕ) : ℤ) = -1 - 1 * (n₁ : ℤ) := by push_cast; ring
    rwa [e] at this
  · have hmr : (m : ℤ) ∣ r - n₁ := Int.modEq_iff_dvd.1 hr
    have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
    have hgr : ((Int.gcd r m : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left r m
    have hgn : Int.gcd r m ∣ n₁ := by rw [← hgcd]; exact Nat.gcd_dvd_left _ _
    have hgpos : 0 < Int.gcd r m := Nat.pos_of_dvd_of_pos hgm hm
    obtain ⟨M', hM'⟩ := hgn
    obtain ⟨m', hm'⟩ := hgm
    obtain ⟨r', hr'⟩ := hgr
    set g := Int.gcd r m with hg
    have e1 : n₁ / g = M' := by rw [hM']; exact Nat.mul_div_cancel_left _ hgpos
    have e2 : m / g = m' := by rw [hm']; exact Nat.mul_div_cancel_left _ hgpos
    have e3 : r / (g : ℤ) = r' := by rw [hr']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')
    rw [e1, e2, e3]
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have h1 : (g : ℤ) * (m' : ℤ) ∣ (g : ℤ) * (r' - M') := by
      have e4 : (m : ℤ) = (g : ℤ) * (m' : ℤ) := by rw [hm']; push_cast; ring
      have e5 : r - (n₁ : ℤ) = (g : ℤ) * (r' - M') := by
        rw [hM', hr']; push_cast; ring
      rw [← e4, ← e5]; exact hmr
    have h2 := (mul_dvd_mul_iff_left hg0).1 h1
    refine Int.modEq_iff_dvd.2 ?_
    simpa using h2
  · simp

private lemma count_ge {m : ℕ} {r : ℤ} (M : ℕ) (x : ℝ) :
    ({n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧
      (n : ℝ) ≤ x}.ncard : ℝ) ≤ (lcCountAP r m x : ℝ) := by
  unfold lcCountAP
  have hfin : {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧
      (n : ℝ) ≤ x}.Finite := by
    refine (Set.finite_Iic ⌊x⌋₊).subset ?_
    intro n hn
    exact Nat.le_floor hn.2.2
  have hsub : {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧
      (n : ℝ) ≤ x} ⊆ {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧
      (n : ℝ) ≤ x} := fun n hn => ⟨hn.1, hn.2.1, hn.2.2.2⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin

end P261C

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_one_from_seeds (hS : SeedProperty (1 / 108)) :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ),
      (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael (-1) (-1) n₁ ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP r m x : ℝ)) ∧
    (∀ (d n₁ : ℕ), 0 < d → ABCarmichael.IsABCarmichael (-1) (-1) n₁ → d ∣ n₁ →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP 0 d x : ℝ)) := by
  have part1 : ∀ (m : ℕ), 0 < m → ∀ (r : ℤ),
      (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael (-1) (-1) n₁ ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP r m x : ℝ) := by
    intro m hm r ⟨n₁, h, hr⟩ ε hε
    obtain ⟨x₀, hx₀⟩ := lc_witness_odd_from_seeds hS m hm r n₁ (P261C.wit_of_lc hm h hr) ε hε
    exact ⟨x₀, fun x hx => lt_of_lt_of_le (hx₀ x hx) (P261C.count_ge n₁ x)⟩
  refine ⟨part1, ?_⟩
  intro d n₁ hd h hdn ε hε
  exact part1 d hd 0 ⟨n₁, h, Int.modEq_zero_iff_dvd.2 (by exact_mod_cast hdn)⟩ ε hε
