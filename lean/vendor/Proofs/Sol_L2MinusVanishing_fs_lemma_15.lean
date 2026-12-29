/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.fs_lemma_15`, Prove2Me theorem 1f58a4fd-3683-5d2e-8ecd-d793b1c453a8
  https://prove2.me/theorems/1f58a4fd-3683-5d2e-8ecd-d793b1c453a8
Submission 73584f84-d692-4499-86fe-9543611634da by vincentmele,
  submitted 2026-12-27 02:17 UTC, accepted 2026-12-27 02:20 UTC.
Statement by vincentmele, published 2026-12-26 20:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_fs_lemma_15`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245a_local_iff
import Theorems.Thm_L2MinusVanishing_p245a_unit_iff
import Theorems.Thm_L2MinusVanishing_p245a_range_card
import Theorems.Thm_L2MinusVanishing_p245a_inert_count

open L2MinusVanishing Polynomial
namespace L15Aux

private lemma deg (a b : ℤ) : (quadPoly a b).degree = 2 := by
  unfold quadPoly; compute_degree!

private lemma discr_eq (a b : ℤ) : (quadPoly a b).discr = a ^ 2 - 4 * b := by
  rw [discr_of_degree_eq_two (deg a b)]
  simp only [quadPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma notdvd_iff (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0) (b : ℤ) :
    ¬ (p : ℤ) ∣ b ↔ IsUnit ((b : ℤ) : ZMod (p ^ r)) := by
  rw [p245a_unit_iff p r Fact.out hr, map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- the pointwise equivalence, sign `-1` -/
private lemma pw (n p r : ℕ) [Fact p.Prime] (hr : r ≠ 0) (a b : ℤ) :
    (jacobiSym (quadPoly a b).discr p = -1 ∧ LocalMinusTest n p r a b) ↔
      (IsUnit ((a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r))) ∧
        ¬ IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) ((a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r)))) ∧
        IsUnit (b : ZMod (p ^ r)) ∧
        (X ^ 2 + C (a : ZMod (p ^ r)) * X + C (b : ZMod (p ^ r))) ∣ (X ^ n + X + C (a : ZMod (p ^ r)))) := by
  rw [p245a_local_iff, discr_eq, notdvd_iff p r hr]
  have hπ : ZMod.castHom (dvd_pow_self p hr) (ZMod p) ((a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r))) =
      ((a ^ 2 - 4 * b : ℤ) : ZMod p) := by
    have e : ((a ^ 2 - 4 * b : ℤ) : ZMod (p ^ r)) = (a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r)) := by
      push_cast; ring
    rw [← e, map_intCast]
  have hJ : jacobiSym (a ^ 2 - 4 * b) p = -1 ↔
        ¬ IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) ((a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r)))) := by
    rw [hπ, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff p]
  constructor
  · rintro ⟨hJ1, hu, hb, hd⟩
    exact ⟨hu, hJ.1 hJ1, hb, hd⟩
  · rintro ⟨hu, hs, hb, hd⟩
    exact ⟨hJ.2 hs, hu, hb, hd⟩

private lemma gcd_eq (p n : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) :
    Nat.gcd (Nat.gcd (p ^ 2 - 1) (n ^ 2 - 1)) ((n : ℤ) - p).natAbs = Nat.gcd (p ^ 2 - 1) (n - p) := by
  have h1 : ((n : ℤ) - p).natAbs = n - p := by omega
  rw [h1]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hpn
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp
  have e : (p + t) ^ 2 - 1 = (p ^ 2 - 1) + t * (2 * p + t) := by
    have : (p + t) ^ 2 = p ^ 2 + t * (2 * p + t) := by ring
    omega
  simp only [Nat.add_sub_cancel_left]
  rw [Nat.gcd_assoc, e, Nat.gcd_add_mul_left_left, ← Nat.gcd_assoc, Nat.gcd_self]

end L15Aux

open L15Aux Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_fs_lemma_15 (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    (LmMinus n p : ℚ) =
      (1 / 2) * ((Nat.gcd (Nat.gcd (p ^ 2 - 1) (n ^ 2 - 1)) ((n : ℤ) - p).natAbs : ℚ) -
        Nat.gcd (n - 1) (p - 1)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := by have := hn.2.1; omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hn.1) (even_iff_two_dvd.2 hpn)
  have hr : n.factorization p ≠ 0 := (Nat.Prime.factorization_pos_of_dvd hp hn0.ne' hpn).ne'
  obtain ⟨r, hr_def⟩ : ∃ r, r = n.factorization p := ⟨_, rfl⟩
  rw [← hr_def] at hr
  have h1 : LmMinus n p =
      (Finset.univ.filter fun xy : ZMod (p ^ r) × ZMod (p ^ r) =>
        IsUnit (xy.1 ^ 2 - 4 * xy.2) ∧
        ¬ IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) (xy.1 ^ 2 - 4 * xy.2)) ∧ IsUnit xy.2 ∧
        (X ^ 2 + C xy.1 * X + C xy.2) ∣ (X ^ n + X + C xy.1)).card := by
    unfold LmMinus
    rw [← hr_def]
    refine Eq.trans ?_ (p245a_range_card (p ^ r) (fun x y : ZMod (p ^ r) =>
        IsUnit (x ^ 2 - 4 * y) ∧
        ¬ IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) (x ^ 2 - 4 * y)) ∧ IsUnit y ∧
        (X ^ 2 + C x * X + C y) ∣ (X ^ n + X + C x)))
    congr 1
    apply Finset.filter_congr
    intro ab _
    have := pw n p r hr (ab.1 : ℤ) (ab.2 : ℤ)
    simpa only [Int.cast_natCast] using this
  have h2 := p245a_inert_count p r n hp2 hr hn0 hpn
  rw [← h1] at h2
  have hpn' : p ≤ n := Nat.le_of_dvd hn0 hpn
  rw [gcd_eq p n hp.pos hpn']
  have h3 : ((2 * LmMinus n p + Nat.gcd (n - 1) (p - 1) : ℕ) : ℚ) = (Nat.gcd (p ^ 2 - 1) (n - p) : ℕ) := by
    exact_mod_cast h2
  push_cast at h3
  linarith
