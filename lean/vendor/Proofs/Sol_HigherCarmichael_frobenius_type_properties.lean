/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.frobenius_type_properties`, Prove2Me theorem be77a6ae-7609-53a9-9aae-11c1aaf50b23
  https://prove2.me/theorems/be77a6ae-7609-53a9-9aae-11c1aaf50b23
Submission 036e71bb-973f-412a-a93b-a26baf8b3d83 by vincentmele,
  submitted 2026-12-24 16:47 UTC, accepted 2026-12-24 17:00 UTC.
Statement by vincentmele, published 2026-12-24 16:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:00 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_frobenius_type_properties`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_howe_theorem_1
open Real Filter
open scoped Topology

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_frobenius_type_properties (n : ℕ) (h : IsFrobeniusType n) :
    ShuniaWilliams.IsCarmichaelOfOrder 3 n ∧ ¬ IsRigidCarmichael 3 n ∧
      ShuniaWilliams.IsWilliamsNumber n := by
  obtain ⟨hsq, hn1, hnp, hF⟩ := h
  have hp1 : ∀ p : ℕ, p.Prime → p - 1 ∣ (p + 1) * (p ^ 3 - 1) := by
    intro p hp
    refine Dvd.dvd.mul_left ?_ _
    exact Nat.sub_one_dvd_pow_sub_one p 3
  have hp3 : ∀ p : ℕ, p ^ 3 - 1 ∣ (p + 1) * (p ^ 3 - 1) := fun p => dvd_mul_left _ _
  have hp2 : ∀ p : ℕ, p.Prime → p ^ 2 - 1 ∣ (p + 1) * (p ^ 3 - 1) := by
    intro p hp
    have h1 : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      have : 1 ≤ p := hp.one_lt.le
      have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
      zify [this, h2]; ring
    rw [h1]
    exact mul_dvd_mul_left _ (by exact Nat.sub_one_dvd_pow_sub_one p 3)
  have hcrit : HoweCriterion 3 n := by
    refine ⟨hsq, fun p hp r hr1 hr3 => ⟨1, ?_⟩⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hmod := hF p hp
    rw [pow_one]
    have hd : p ^ r - 1 ∣ (p + 1) * (p ^ 3 - 1) := by
      interval_cases r
      · simpa using hp1 p hpp
      · exact hp2 p hpp
      · exact hp3 p
    exact Nat.ModEq.of_dvd hd hmod
  have hcar : ShuniaWilliams.IsCarmichaelOfOrder 3 n :=
    (howe_theorem_1 3 n (by norm_num) hn1 hnp).2 hcrit
  refine ⟨hcar, ?_, ?_⟩
  · rintro ⟨-, hrig⟩
    obtain ⟨p, hpp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hpn, by omega⟩
    have h1 := hrig p hpm 3 (by norm_num) le_rfl
    have h2 : n ≡ p [MOD p ^ 3 - 1] := Nat.ModEq.of_dvd (hp3 p) (hF p hpm)
    have h3 : p ≡ 1 [MOD p ^ 3 - 1] := h2.symm.trans h1
    have hp2 := hpp.two_le
    have hbig : p + 1 < p ^ 3 - 1 := by
      have : p ^ 3 ≥ 4 * p := by nlinarith [pow_succ p 2, sq p]
      omega
    unfold Nat.ModEq at h3
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    omega
  · have hodd : Odd n := by
      by_contra hev
      have hev' : 2 ∣ n := by
        rcases Nat.even_or_odd n with h | h
        · exact even_iff_two_dvd.1 h
        · exact absurd h hev
      obtain ⟨k, hk⟩ := hev'
      have hk1 : k ≠ 1 := by
        rintro rfl
        exact hnp (by rw [hk]; exact Nat.prime_two)
      obtain ⟨q, hqp, hqk⟩ := Nat.exists_prime_and_dvd hk1
      have hqn : q ∣ n := hk ▸ Dvd.dvd.mul_left hqk 2
      have hq2 : q ≠ 2 := by
        rintro rfl
        obtain ⟨j, hj⟩ := hqk
        have : (2 * 2) ∣ n := ⟨j, by rw [hk, hj]; ring⟩
        exact absurd (hsq 2 this) (by norm_num)
      have hqm : q ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hqp, hqn, by omega⟩
      have hodd_q : Odd q := hqp.odd_of_ne_two hq2
      have hd : 2 ∣ (q + 1) * (q ^ 3 - 1) := by
        have : 2 ∣ q + 1 := by
          obtain ⟨t, ht⟩ := hodd_q
          exact ⟨t + 1, by omega⟩
        exact Dvd.dvd.mul_right this _
      have h2 : n ≡ q [MOD 2] := Nat.ModEq.of_dvd hd (hF q hqm)
      have : n % 2 = q % 2 := h2
      have hq1 : q % 2 = 1 := Nat.odd_iff.1 hodd_q
      have hn0 : n % 2 = 0 := by omega
      omega
    refine ⟨hodd, hsq, hn1, hnp, fun p hp => ?_⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp1' : 1 ≤ p := hpp.one_lt.le
    have hmod := hF p hp
    constructor
    · have h1 : n ≡ p [MOD p - 1] := Nat.ModEq.of_dvd (hp1 p hpp) hmod
      have h2 : 1 ≡ p [MOD p - 1] := (Nat.modEq_iff_dvd' hp1').2 dvd_rfl
      exact (Nat.modEq_iff_dvd' (by omega)).1 (h2.trans h1.symm)
    · have h1 : n ≡ p [MOD p + 1] := Nat.ModEq.of_dvd (Dvd.intro _ rfl) hmod
      have h2 : n + 1 ≡ 0 [MOD p + 1] :=
        (h1.add_right 1).trans ((Nat.modEq_zero_iff_dvd).2 dvd_rfl)
      exact (Nat.modEq_zero_iff_dvd).1 h2
