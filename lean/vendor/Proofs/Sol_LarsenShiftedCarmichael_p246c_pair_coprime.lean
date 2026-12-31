/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246c_pair_coprime`, Prove2Me theorem 07214552-dfd8-5a19-aced-f48bc33f6cad
  https://prove2.me/theorems/07214552-dfd8-5a19-aced-f48bc33f6cad
Submission 48a63663-fc45-48f0-bc89-9c154fe2e1e9 by vincentmele,
  submitted 2026-12-28 01:38 UTC, accepted 2026-12-28 01:39 UTC.
Statement by vincentmele, published 2026-12-28 01:08 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_coprime`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246c_modulus
import Theorems.Thm_LarsenShiftedCarmichael_p246c_pair_data

open LarsenShiftedCarmichael

private lemma p246c_coprime_of_gt (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (h : ∀ ℓ ∈ q.primeFactors, m < ℓ) :
    Nat.Coprime q m := by
  apply Nat.coprime_of_dvd
  intro k hk hkq hkm
  have := h k (Nat.mem_primeFactors.2 ⟨hk, hkq, hq.ne'⟩)
  have := Nat.le_of_dvd hm hkm
  omega

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_coprime (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0) (T n₂ n₃ : ℕ)
    (hn₂ : 2 ^ 100 < n₂) (hbn : (b.natAbs : ℝ) < (n₂ : ℝ) ^ ((1 : ℝ) / 100))
    (hn₃ : (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100)) (p₂ p₃ : ℕ)
    (hp₂ : p₂ ∈ P2set a T n₂) (hp₃ : p₃ ∈ P3set a b T n₂ n₃) :
    Nat.Coprime (multModulus a (p₂ * p₃)) (b.natAbs * (p₂ * p₃)) := by
  obtain ⟨h2, h3, h23, hp3, hbp, e2, e3, o2, o3, q2p3, f2, f3, c2, c3⟩ :=
    p246c_pair_data a b ha hb T n₂ n₃ hn₂ hbn hn₃ p₂ p₃ hp₂ hp₃
  rw [p246c_modulus a ha p₂ p₃ h2 h3 h23.ne hp3 (by omega)]
  have hbpos : 0 < b.natAbs := Int.natAbs_pos.2 hb
  refine Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _) ?_
  refine Nat.Coprime.mul_left ?_ ?_
  · refine Nat.Coprime.mul_right (p246c_coprime_of_gt _ _ o2.pos hbpos f2) (Nat.Coprime.mul_right c2 ?_)
    exact (Nat.Prime.coprime_iff_not_dvd h3).2 (fun h => by
      have := Nat.le_of_dvd o2.pos h
      omega) |>.symm
  · refine Nat.Coprime.mul_right (p246c_coprime_of_gt _ _ o3.pos hbpos
      (fun ℓ hℓ => lt_trans hbp (f3 ℓ hℓ))) (Nat.Coprime.mul_right ?_ c3)
    exact p246c_coprime_of_gt _ _ o3.pos (by omega) f3
