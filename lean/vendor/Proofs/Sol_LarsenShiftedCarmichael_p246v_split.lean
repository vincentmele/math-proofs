/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246v_split`, Prove2Me theorem e0cb7ed2-cb96-584c-88e7-e3b0c32228d2
  https://prove2.me/theorems/e0cb7ed2-cb96-584c-88e7-e3b0c32228d2
Submission d953c224-f237-492f-956f-2dd0f5b53ed1 by vincentmele,
  submitted 2026-12-29 21:19 UTC, accepted 2026-12-29 21:21 UTC.
Statement by vincentmele, published 2026-12-29 21:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_split`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
Larsen's four buckets. For odd `d` with `φ(d) ≥ d/2` and a modulus `q₁`, the weight `(q₁, 2d)/(φ(q₁)φ(2d))` is at
most `(4/d)(q₁/φ(q₁))` always, and at most `(4/d)(q₁/φ(q₁))/L` when `(q₁, 2d) ≤ 2q₁/L`. A modulus with
`(q₁, 2d) > 2q₁/L` and `L < q₁ ≤ E` is not a multiple of `s` (hypothesis `hs`), so every `q₁` falls in one of the
buckets `q₁ ≤ L`; `2 ≤ q₁ ≤ E, s ∤ q₁`; the weight `1/L`; `q₁ > E` with `(q₁, 2d) > 2q₁/L`.
-/

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_split (d : ℕ) (hd : 1 ≤ d) (hodd : ¬ 2 ∣ d) (hφ : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ))
    (Q L E : ℝ) (hL : 1 ≤ L) (s : ℕ)
    (hs : ∀ q₁ : ℕ, 1 ≤ q₁ → s ∣ q₁ → ¬ (2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)))
    (M : ℕ → ℝ) (hM : ∀ q₁, 0 ≤ M q₁) :
    ∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊,
        ((Nat.gcd q₁ (2 * d) : ℝ) / ((Nat.totient q₁ : ℝ) * (Nat.totient (2 * d) : ℝ))) * M q₁ ≤
      4 / d * ((∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q₁ : ℕ => (q₁ : ℝ) ≤ L),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) +
          (∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q₁ : ℕ => 2 ≤ q₁ ∧ (q₁ : ℝ) ≤ E ∧ ¬ s ∣ q₁),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) +
          1 / L * (∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊, ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) +
          (∑ q₁ ∈ (Finset.Icc 1 ⌊Q⌋₊).filter
              (fun q₁ : ℕ => E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁)) := by
  classical
  set I := Finset.Icc 1 ⌊Q⌋₊
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hL0 : 0 < L := by linarith
  -- `φ(2d) = φ(d) ≥ d/2`
  have hφ2 : Nat.totient (2 * d) = Nat.totient d := by
    have hcop : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd
    rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
  have hinv : 1 / (Nat.totient (2 * d) : ℝ) ≤ 2 / d := by
    rw [hφ2, div_le_div_iff₀ (by have := hdpos; nlinarith) hdpos]
    linarith
  -- the indicator form of the right side
  set ind : ℕ → ℝ := fun q₁ =>
    (if (q₁ : ℝ) ≤ L then 1 else 0) + (if 2 ≤ q₁ ∧ (q₁ : ℝ) ≤ E ∧ ¬ s ∣ q₁ then 1 else 0) + 1 / L +
      (if E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ) then 1 else 0) with hind
  have hrhs : 4 / d * ((∑ q₁ ∈ I.filter (fun q₁ : ℕ => (q₁ : ℝ) ≤ L), ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) +
          (∑ q₁ ∈ I.filter (fun q₁ : ℕ => 2 ≤ q₁ ∧ (q₁ : ℝ) ≤ E ∧ ¬ s ∣ q₁),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) +
          1 / L * (∑ q₁ ∈ I, ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) +
          (∑ q₁ ∈ I.filter (fun q₁ : ℕ => E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁)) =
      ∑ q₁ ∈ I, 4 / d * (((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) * ind q₁ := by
    simp only [Finset.sum_filter, hind, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1; congr 1
    · refine Finset.sum_congr rfl fun q₁ _ => ?_; split_ifs <;> ring
    · refine Finset.sum_congr rfl fun q₁ _ => ?_; split_ifs <;> ring
    · refine Finset.sum_congr rfl fun q₁ _ => ?_; ring
    · refine Finset.sum_congr rfl fun q₁ _ => ?_; split_ifs <;> ring
  rw [hrhs]
  refine Finset.sum_le_sum fun q₁ hq₁ => ?_
  rw [Finset.mem_Icc] at hq₁
  have hq1 : (0 : ℝ) < q₁ := by exact_mod_cast hq₁.1
  have hφq : (0 : ℝ) < Nat.totient q₁ := by exact_mod_cast Nat.totient_pos.2 hq₁.1
  have hφ2d : (0 : ℝ) < Nat.totient (2 * d) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  set base := 4 / d * (((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * M q₁) with hbase
  have hbase0 : 0 ≤ base := by have := hM q₁; positivity
  have hW : (Nat.gcd q₁ (2 * d) : ℝ) / ((Nat.totient q₁ : ℝ) * (Nat.totient (2 * d) : ℝ)) =
      (Nat.gcd q₁ (2 * d) : ℝ) / (Nat.totient q₁ : ℝ) * (1 / (Nat.totient (2 * d) : ℝ)) := by
    field_simp
  -- the two bounds for the weight
  have hgle : (Nat.gcd q₁ (2 * d) : ℝ) ≤ q₁ := by exact_mod_cast Nat.gcd_le_left _ hq₁.1
  have hbound1 : ((Nat.gcd q₁ (2 * d) : ℝ) / ((Nat.totient q₁ : ℝ) * (Nat.totient (2 * d) : ℝ))) * M q₁ ≤
      base / 2 := by
    rw [hW, hbase]
    have h1 : (Nat.gcd q₁ (2 * d) : ℝ) / (Nat.totient q₁ : ℝ) ≤ (q₁ : ℝ) / (Nat.totient q₁ : ℝ) :=
      div_le_div_of_nonneg_right hgle hφq.le
    have h2 : (Nat.gcd q₁ (2 * d) : ℝ) / (Nat.totient q₁ : ℝ) * (1 / (Nat.totient (2 * d) : ℝ)) ≤
        (q₁ : ℝ) / (Nat.totient q₁ : ℝ) * (2 / d) :=
      mul_le_mul h1 hinv (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right h2 (hM q₁)
    calc _ ≤ (q₁ : ℝ) / (Nat.totient q₁ : ℝ) * (2 / d) * M q₁ := this
      _ = 4 / d * ((q₁ : ℝ) / (Nat.totient q₁ : ℝ) * M q₁) / 2 := by ring
  have hbound2 : ¬ (2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)) →
      ((Nat.gcd q₁ (2 * d) : ℝ) / ((Nat.totient q₁ : ℝ) * (Nat.totient (2 * d) : ℝ))) * M q₁ ≤
        base * (1 / L) := by
    intro hnot
    push_neg at hnot
    rw [hW, hbase]
    have h1 : (Nat.gcd q₁ (2 * d) : ℝ) / (Nat.totient q₁ : ℝ) ≤ 2 * (q₁ : ℝ) / L / (Nat.totient q₁ : ℝ) :=
      div_le_div_of_nonneg_right hnot hφq.le
    have h2 : (Nat.gcd q₁ (2 * d) : ℝ) / (Nat.totient q₁ : ℝ) * (1 / (Nat.totient (2 * d) : ℝ)) ≤
        2 * (q₁ : ℝ) / L / (Nat.totient q₁ : ℝ) * (2 / d) :=
      mul_le_mul h1 hinv (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right h2 (hM q₁)
    calc _ ≤ 2 * (q₁ : ℝ) / L / (Nat.totient q₁ : ℝ) * (2 / d) * M q₁ := this
      _ = 4 / d * ((q₁ : ℝ) / (Nat.totient q₁ : ℝ) * M q₁) * (1 / L) := by ring
  -- each indicator is nonnegative
  have hi1 : (0 : ℝ) ≤ (if (q₁ : ℝ) ≤ L then 1 else 0) := by split_ifs <;> norm_num
  have hi2 : (0 : ℝ) ≤ (if 2 ≤ q₁ ∧ (q₁ : ℝ) ≤ E ∧ ¬ s ∣ q₁ then 1 else 0) := by split_ifs <;> norm_num
  have hi3 : (0 : ℝ) ≤ 1 / L := by positivity
  have hi4 : (0 : ℝ) ≤ (if E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ) then 1 else 0) := by
    split_ifs <;> norm_num
  simp only [hind]
  by_cases hA : (q₁ : ℝ) ≤ L
  · rw [if_pos hA]
    calc _ ≤ base / 2 := hbound1
      _ ≤ base * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hbase0
  · by_cases hB : 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ)
    · by_cases hC : (q₁ : ℝ) ≤ E
      · have hsq : ¬ s ∣ q₁ := fun h => hs q₁ hq₁.1 h hB
        have h2 : 2 ≤ q₁ := by
          push_neg at hA
          have : (1 : ℝ) < q₁ := lt_of_le_of_lt hL hA
          exact_mod_cast this
        rw [if_pos (show 2 ≤ q₁ ∧ (q₁ : ℝ) ≤ E ∧ ¬ s ∣ q₁ from ⟨h2, hC, hsq⟩)]
        calc _ ≤ base / 2 := hbound1
          _ ≤ base * 1 := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hbase0
      · push_neg at hC
        rw [if_pos (show E < (q₁ : ℝ) ∧ 2 * (q₁ : ℝ) / L < (Nat.gcd q₁ (2 * d) : ℝ) from ⟨hC, hB⟩)]
        calc _ ≤ base / 2 := hbound1
          _ ≤ base * 1 := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hbase0
    · calc _ ≤ base * (1 / L) := hbound2 hB
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hbase0
