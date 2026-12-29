import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_ABCarmichael_brun_titchmarsh_mv

open L2MinusVanishing

theorem solution (k : ℕ) (l : ℤ) (x : ℝ) (hk : 1 ≤ k) (hkx : (k : ℝ) < x)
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
