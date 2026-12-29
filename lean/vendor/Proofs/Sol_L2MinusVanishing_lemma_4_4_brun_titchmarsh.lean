/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.lemma_4_4_brun_titchmarsh`, Prove2Me theorem fe24d97a-df52-5459-bad7-64d01a79633d
  https://prove2.me/theorems/fe24d97a-df52-5459-bad7-64d01a79633d
Submission 43cc8b11-f3b0-4fda-941e-211dbe5c934b by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:57 UTC.
Statement by vincentmele, published 2026-12-26 20:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:57 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_lemma_4_4_brun_titchmarsh`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_ABCarmichael_brun_titchmarsh_mv

open L2MinusVanishing

theorem _root_.P2MRelease.sol_L2MinusVanishing_lemma_4_4_brun_titchmarsh (k : ℕ) (l : ℤ) (x : ℝ) (hk : 1 ≤ k) (hkx : (k : ℝ) < x)
    (hkl : IsCoprime (k : ℤ) l) :
    (piAP x k l : ℝ) < 3 * x / ((Nat.totient k : ℝ) * Real.log (x / k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 < x := lt_trans hk0 hkx
  have hlog : 0 < Real.log (x / k) := Real.log_pos ((one_lt_div hk0).2 hkx)
  have hphi : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.2 hk
  have hD : 0 < (Nat.totient k : ℝ) * Real.log (x / k) := mul_pos hphi hlog
  have hbt := ABCarmichael.brun_titchmarsh_mv k l 0 x hk hkx hkl.symm le_rfl
  have hset : {p : ℕ | p.Prime ∧ (0 : ℝ) < p ∧ (p : ℝ) ≤ 0 + x ∧ (p : ℤ) ≡ l [ZMOD k]} =
      ↑((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ l [ZMOD k]) := by
    ext p
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Icc, zero_add]
    constructor
    · rintro ⟨hp, -, hpx, hm⟩
      exact ⟨⟨hp.one_lt.le, Nat.le_floor hpx⟩, hp, hm⟩
    · rintro ⟨⟨h1, h2⟩, hp, hm⟩
      exact ⟨hp, by exact_mod_cast hp.pos, (Nat.le_floor_iff hx.le).1 h2, hm⟩
  rw [hset, Set.ncard_coe_finset] at hbt
  have : (piAP x k l : ℝ) ≤ 2 * x / ((Nat.totient k : ℝ) * Real.log (x / k)) := hbt
  refine lt_of_le_of_lt this ?_
  rw [div_lt_div_iff_of_pos_right hD]
  linarith
