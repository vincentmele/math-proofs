/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246c_pair_order`, Prove2Me theorem 877b7f7f-ffb8-58a9-a752-222db167521e
  https://prove2.me/theorems/877b7f7f-ffb8-58a9-a752-222db167521e
Submission 8c2691e9-3523-402f-9ea3-1e50843a62c8 by vincentmele,
  submitted 2026-12-28 01:42 UTC, accepted 2026-12-28 01:43 UTC.
Statement by vincentmele, published 2026-12-28 01:09 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:43 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_order`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246c_modulus
import Theorems.Thm_LarsenShiftedCarmichael_p246c_pair_data
import Theorems.Thm_LarsenShiftedCarmichael_p246c_pair_coprime

open LarsenShiftedCarmichael

private lemma p246c_coprime_of_gt (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (h : ∀ ℓ ∈ q.primeFactors, m < ℓ) :
    Nat.Coprime q m := by
  apply Nat.coprime_of_dvd
  intro k hk hkq hkm
  have := h k (Nat.mem_primeFactors.2 ⟨hk, hkq, hq.ne'⟩)
  have := Nat.le_of_dvd hm hkm
  omega

/-- `(p : ZMod q) = a` when `p = 2q + a`. -/
private lemma p246c_cast_eq (a : ℤ) (p q : ℕ) (h : (p : ℤ) = 2 * (q : ℤ) + a) : ((p : ℤ) : ZMod q) = (a : ZMod q) := by
  rw [h]
  push_cast
  simp [ZMod.natCast_self]

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_order (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0) (T n₂ n₃ : ℕ)
    (hn₂ : 2 ^ 100 < n₂) (hbn : (b.natAbs : ℝ) < (n₂ : ℝ) ^ ((1 : ℝ) / 100))
    (hn₃ : (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100)) (p₂ p₃ : ℕ)
    (hp₂ : p₂ ∈ P2set a T n₂) (hp₃ : p₃ ∈ P3set a b T n₂ n₃)
    (hord : Odd (orderOf (((a * b : ℤ) : ZMod (halfShift a p₃))⁻¹ * (p₂ : ZMod (halfShift a p₃))))) :
    Odd (orderOf ((b : ZMod (multModulus a (p₂ * p₃))) *
      ((p₂ * p₃ : ℕ) : ZMod (multModulus a (p₂ * p₃)))⁻¹)) := by
  have hcop := p246c_pair_coprime a b ha hb T n₂ n₃ hn₂ hbn hn₃ p₂ p₃ hp₂ hp₃
  -- the class condition and the divisibility q₂ ∣ N₂
  have hp₃' := hp₃
  simp only [P3set, Finset.mem_filter, Finset.mem_Ico] at hp₃'
  have hcls : (p₃ : ℤ) ≡ a * b [ZMOD (N2 a T n₂)] := hp₃'.2.2.2.2
  have hq2N : halfShift a p₂ ∣ N2 a T n₂ := Finset.dvd_lcm hp₂
  obtain ⟨h2, h3, h23, hp3, hbp, e2, e3, o2, o3, q2p3, f2, f3, c2, c3⟩ :=
    p246c_pair_data a b ha hb T n₂ n₃ hn₂ hbn hn₃ p₂ p₃ hp₂ hp₃
  have hM := p246c_modulus a ha p₂ p₃ h2 h3 h23.ne hp3 (by omega)
  generalize multModulus a (p₂ * p₃) = M at hM hcop ⊢
  have hbpos : 0 < b.natAbs := Int.natAbs_pos.2 hb
  -- P is a unit modulo M
  have hPu : IsUnit ((p₂ * p₃ : ℕ) : ZMod M) :=
    (ZMod.isUnit_iff_coprime (p₂ * p₃) M).2
      (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hcop).symm
  -- ab is a unit modulo q₃
  have hcb : Nat.Coprime (halfShift a p₃) b.natAbs :=
    p246c_coprime_of_gt _ _ o3.pos hbpos (fun ℓ hℓ => lt_trans hbp (f3 ℓ hℓ))
  have hcu : IsUnit (((a * b : ℤ)) : ZMod (halfShift a p₃)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one]
    have : (a * b).natAbs = b.natAbs := by rcases ha with rfl | rfl <;> simp
    simpa [Int.gcd, this, Nat.coprime_comm] using hcb
  set o := orderOf (((a * b : ℤ) : ZMod (halfShift a p₃))⁻¹ * (p₂ : ZMod (halfShift a p₃))) with ho
  have hgo : (((a * b : ℤ) : ZMod (halfShift a p₃))⁻¹ * (p₂ : ZMod (halfShift a p₃))) ^ o = 1 :=
    pow_orderOf_eq_one _
  -- p₂^o = (ab)^o modulo q₃
  have hp2o : ((p₂ : ZMod (halfShift a p₃))) ^ o = (((a * b : ℤ)) : ZMod (halfShift a p₃)) ^ o := by
    have h1 : (((a * b : ℤ)) : ZMod (halfShift a p₃)) ^ o *
        ((((a * b : ℤ)) : ZMod (halfShift a p₃))⁻¹ * (p₂ : ZMod (halfShift a p₃))) ^ o =
        (((a * b : ℤ)) : ZMod (halfShift a p₃)) ^ o := by rw [hgo, mul_one]
    rw [← mul_pow, ← mul_assoc, ZMod.mul_inv_of_unit _ hcu, one_mul] at h1
    exact h1
  -- the divisibility by q₃
  have hq3 : ((halfShift a p₃ : ℕ) : ℤ) ∣ ((p₂ * p₃ : ℕ) : ℤ) ^ o - b ^ o := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hp3a : ((p₃ : ℤ) : ZMod (halfShift a p₃)) = (a : ZMod (halfShift a p₃)) := p246c_cast_eq a p₃ _ e3
    have ha2 : (a : ZMod (halfShift a p₃)) ^ 2 = 1 := by rcases ha with rfl | rfl <;> simp
    push_cast at hp3a hp2o ⊢
    rw [mul_pow, hp3a, hp2o, mul_pow]
    have h4 : (a : ZMod (halfShift a p₃)) ^ o * (a : ZMod (halfShift a p₃)) ^ o = 1 := by
      rw [← mul_pow, ← sq, ha2, one_pow]
    have h5 : (a : ZMod (halfShift a p₃)) ^ o * (b : ZMod (halfShift a p₃)) ^ o *
        (a : ZMod (halfShift a p₃)) ^ o = (b : ZMod (halfShift a p₃)) ^ o := by
      calc _ = ((a : ZMod (halfShift a p₃)) ^ o * (a : ZMod (halfShift a p₃)) ^ o) *
            (b : ZMod (halfShift a p₃)) ^ o := by ring
        _ = _ := by rw [h4, one_mul]
    rw [h5, sub_self]
  -- the divisibility by q₂
  have hq2 : ((halfShift a p₂ : ℕ) : ℤ) ∣ ((p₂ * p₃ : ℕ) : ℤ) ^ o - b ^ o := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hp2a : ((p₂ : ℤ) : ZMod (halfShift a p₂)) = (a : ZMod (halfShift a p₂)) :=
      p246c_cast_eq a p₂ _ e2
    have hp3b : ((p₃ : ℤ) : ZMod (halfShift a p₂)) = ((a * b : ℤ) : ZMod (halfShift a p₂)) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).2 (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hq2N) hcls)
    have ha2 : (a : ZMod (halfShift a p₂)) ^ 2 = 1 := by rcases ha with rfl | rfl <;> simp
    push_cast at hp2a hp3b ⊢
    rw [mul_pow, hp2a, hp3b, mul_pow]
    have h4 : (a : ZMod (halfShift a p₂)) ^ o * (a : ZMod (halfShift a p₂)) ^ o = 1 := by
      rw [← mul_pow, ← sq, ha2, one_pow]
    have h5 : (a : ZMod (halfShift a p₂)) ^ o * ((a : ZMod (halfShift a p₂)) ^ o *
        (b : ZMod (halfShift a p₂)) ^ o) = (b : ZMod (halfShift a p₂)) ^ o := by
      calc _ = ((a : ZMod (halfShift a p₂)) ^ o * (a : ZMod (halfShift a p₂)) ^ o) *
            (b : ZMod (halfShift a p₂)) ^ o := by ring
        _ = _ := by rw [h4, one_mul]
    rw [h5, sub_self]
  have hdvdM : (M : ℤ) ∣ ((p₂ * p₃ : ℕ) : ℤ) ^ o - b ^ o := by
    rw [hM]
    exact Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 hq2) (Int.natCast_dvd.1 hq3))
  have hPb : ((p₂ * p₃ : ℕ) : ZMod M) ^ o = (b : ZMod M) ^ o := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvdM
    push_cast at this
    rw [Nat.cast_mul]
    exact sub_eq_zero.1 this
  have hyo : ((b : ZMod M) * ((p₂ * p₃ : ℕ) : ZMod M)⁻¹) ^ o = 1 := by
    rw [mul_pow, ← hPb, ← mul_pow, ZMod.mul_inv_of_unit _ hPu, one_pow]
  exact Odd.of_dvd_nat hord (orderOf_dvd_of_pow_eq_one hyo)
