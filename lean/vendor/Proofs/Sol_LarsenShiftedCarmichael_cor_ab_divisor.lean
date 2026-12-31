/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_ab_divisor`, Prove2Me theorem 0b2296a9-550f-5d69-813d-62de91f3ed55
  https://prove2.me/theorems/0b2296a9-550f-5d69-813d-62de91f3ed55
Submission 0c1b55d7-8275-4944-b83b-05bdf5c815b4 by vincentmele,
  submitted 2026-12-31 03:00 UTC, accepted 2026-12-31 03:10 UTC.
Statement by vincentmele, published 2026-12-31 02:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 03:10 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_ab_divisor`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Theorems.Thm_LarsenShiftedCarmichael_thm_ab_iff
import Theorems.Thm_LarsenShiftedCarmichael_thm_ab_compat

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_ab_divisor (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (d : ℕ) (hd : 0 < d) :
    (Odd d ∧ Squarefree d ∧ Int.gcd b d = 1 ∧ Nat.Coprime d (lambdaA a d) ∧ Int.gcd b (lambdaA a d) = 1) ↔
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b 0 d x : ℝ) := by
  have hg : Int.gcd 0 (d : ℤ) = d := by simp
  constructor
  · rintro ⟨hodd, hsq, hbd, hcop, hbl⟩ ε hε
    refine thm_ab_compat a b ha hb d hd 0 ?_ ε hε
    unfold IsABCompatible
    rw [hg]
    have hd4 : ¬ 4 ∣ d := by
      intro h4
      have : 2 ∣ d := dvd_trans (by norm_num) h4
      exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 this)
    have hdd : d / d = 1 := Nat.div_self hd
    refine ⟨hodd, hsq, hbd, hcop, hbl, ?_, ?_, ?_⟩
    · have : Nat.gcd (lambdaA a d) d = 1 := Nat.Coprime.symm hcop
      rw [this]; simp
    · intro _
      refine ⟨fun h => absurd h.1 hd4, fun _ h3 => ?_⟩
      rw [hdd] at h3
      omega
    · intro _ h4
      exact absurd h4.1 hd4
  · intro h
    have hc : IsABCompatible a b 0 d := (thm_ab_iff a b ha hb d hd 0).2.2 h
    unfold IsABCompatible at hc
    rw [hg] at hc
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
