/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246c_shift_data`, Prove2Me theorem b8edbaa6-b1dd-52e8-bb09-858e28b33b87
  https://prove2.me/theorems/b8edbaa6-b1dd-52e8-bb09-858e28b33b87
Submission 701cf370-2245-48be-8faf-fe141037b100 by vincentmele,
  submitted 2026-12-28 01:13 UTC, accepted 2026-12-28 01:14 UTC.
Statement by vincentmele, published 2026-12-28 01:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:14 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_shift_data`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_shift_data (a : ℤ) (ha : a = 1 ∨ a = -1) (T n p : ℕ) (hn : 2 ^ 100 < n) (hp : p.Prime)
    (hnp : n ≤ p) (hp2 : p < 2 * n) (hT : InTT T (halfShift a p))
    (hmin : (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ)) :
    (p : ℤ) = 2 * (halfShift a p : ℤ) + a ∧ Odd p ∧ Odd (halfShift a p) ∧ halfShift a p ≤ n ∧
      (∀ ℓ ∈ (halfShift a p).primeFactors, (n : ℝ) ^ ((1 : ℝ) / 100) ≤ ℓ) ∧
      (halfShift a p).primeFactors.card ≤ 100 := by
  have h2n : 2 ^ 100 < p := lt_of_lt_of_le hn hnp
  have hpodd : Odd p := hp.odd_of_ne_two (by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ 100 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega)
  obtain ⟨k, hk⟩ := hpodd
  have hq : (halfShift a p : ℤ) = ((p : ℤ) - a) / 2 := by
    unfold halfShift
    apply Int.toNat_of_nonneg
    rcases ha with rfl | rfl <;> omega
  have hpq : (p : ℤ) = 2 * (halfShift a p : ℤ) + a := by
    rw [hq]
    rcases ha with rfl | rfl <;> omega
  have hqn : halfShift a p ≤ n := by
    have : (halfShift a p : ℤ) ≤ n := by
      rw [hq]; rcases ha with rfl | rfl <;> omega
    exact_mod_cast this
  have hq0 : 0 < halfShift a p := hT.1
  -- r = n^(1/100)
  set r : ℝ := (n : ℝ) ^ ((1 : ℝ) / 100) with hr
  have hr100 : r ^ 100 = n := by
    have := Real.rpow_inv_natCast_pow (x := (n : ℝ)) (n := 100) (Nat.cast_nonneg n) (by norm_num)
    rw [hr]
    simpa [one_div] using this
  have hr2 : (2 : ℝ) < r := by
    by_contra h
    push_neg at h
    have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have : r ^ 100 ≤ 2 ^ 100 := pow_le_pow_left₀ hr0 h 100
    rw [hr100] at this
    have h5 : (n : ℝ) ≤ ((2 ^ 100 : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat]; exact this
    have := Nat.cast_le.1 h5
    omega
  have hodd : Odd (halfShift a p) := by
    by_contra h
    have h2 : 2 ∣ halfShift a p := even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 h)
    have h3 : (halfShift a p).minFac ≤ 2 := Nat.minFac_le_of_dvd (le_refl 2) h2
    have h4 : ((halfShift a p).minFac : ℝ) ≤ 2 := by exact_mod_cast h3
    linarith
  have hpf : ∀ ℓ ∈ (halfShift a p).primeFactors, r ≤ ℓ := by
    intro ℓ hℓ
    have h1 : (halfShift a p).minFac ≤ ℓ :=
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hℓ).two_le (Nat.dvd_of_mem_primeFactors hℓ)
    have h2 : ((halfShift a p).minFac : ℝ) ≤ ℓ := by exact_mod_cast h1
    linarith
  refine ⟨hpq, ⟨k, hk⟩, hodd, hqn, hpf, ?_⟩
  by_contra hcard
  push_neg at hcard
  have hprod : ∏ ℓ ∈ (halfShift a p).primeFactors, ℓ ≤ n :=
    (Nat.le_of_dvd hq0 (Nat.prod_primeFactors_dvd _)).trans hqn
  have hprodR : ((∏ ℓ ∈ (halfShift a p).primeFactors, ℓ : ℕ) : ℝ) ≤ n := by exact_mod_cast hprod
  rw [Nat.cast_prod] at hprodR
  have h1 : r ^ (halfShift a p).primeFactors.card ≤ ∏ ℓ ∈ (halfShift a p).primeFactors, (ℓ : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by linarith) hpf
  have h2 : r ^ 101 ≤ r ^ (halfShift a p).primeFactors.card :=
    pow_le_pow_right₀ (by linarith) hcard
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hn)
  have h3 : r ^ 101 = r * n := by rw [pow_succ, hr100, mul_comm]
  nlinarith
