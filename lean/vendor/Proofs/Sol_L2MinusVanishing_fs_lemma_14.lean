/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.fs_lemma_14`, Prove2Me theorem 88558f87-8dc9-5c00-a630-fb59bba43e4e
  https://prove2.me/theorems/88558f87-8dc9-5c00-a630-fb59bba43e4e
Submission 1f5ba041-4ed6-43c9-985a-187d93b6328d by vincentmele,
  submitted 2026-12-27 02:12 UTC, accepted 2026-12-27 02:14 UTC.
Statement by vincentmele, published 2026-12-26 20:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:14 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_fs_lemma_14`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245a_local_iff
import Theorems.Thm_L2MinusVanishing_p245a_unit_iff
import Theorems.Thm_L2MinusVanishing_p245a_range_card
import Theorems.Thm_L2MinusVanishing_p245a_split_count

open L2MinusVanishing Polynomial
namespace L14Aux

private lemma deg (a b : ℤ) : (quadPoly a b).degree = 2 := by
  unfold quadPoly; compute_degree!

private lemma discr_eq (a b : ℤ) : (quadPoly a b).discr = a ^ 2 - 4 * b := by
  rw [discr_of_degree_eq_two (deg a b)]
  simp only [quadPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

private lemma notdvd_iff (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0) (b : ℤ) :
    ¬ (p : ℤ) ∣ b ↔ IsUnit ((b : ℤ) : ZMod (p ^ r)) := by
  rw [p245a_unit_iff p r Fact.out hr, map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- the pointwise equivalence, sign `+1` -/
private lemma pw (n p r : ℕ) [Fact p.Prime] (hr : r ≠ 0) (a b : ℤ) :
    (jacobiSym (quadPoly a b).discr p = 1 ∧ LocalMinusTest n p r a b) ↔
      (IsUnit ((a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r))) ∧
        IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) ((a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r)))) ∧
        IsUnit (b : ZMod (p ^ r)) ∧
        (X ^ 2 + C (a : ZMod (p ^ r)) * X + C (b : ZMod (p ^ r))) ∣ (X ^ n + X + C (a : ZMod (p ^ r)))) := by
  rw [p245a_local_iff, discr_eq, notdvd_iff p r hr]
  have hπ : ZMod.castHom (dvd_pow_self p hr) (ZMod p) ((a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r))) =
      ((a ^ 2 - 4 * b : ℤ) : ZMod p) := by
    have e : ((a ^ 2 - 4 * b : ℤ) : ZMod (p ^ r)) = (a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r)) := by
      push_cast; ring
    rw [← e, map_intCast]
  have hJ : ∀ hu : IsUnit ((a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r))),
      jacobiSym (a ^ 2 - 4 * b) p = 1 ↔
        IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) ((a : ZMod (p ^ r)) ^ 2 - 4 * (b : ZMod (p ^ r)))) := by
    intro hu
    have hne : ((a ^ 2 - 4 * b : ℤ) : ZMod p) ≠ 0 := by
      rw [← hπ]; exact (p245a_unit_iff p r Fact.out hr _).1 hu
    rw [hπ, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff p hne]
  constructor
  · rintro ⟨hJ1, hu, hb, hd⟩
    exact ⟨hu, (hJ hu).1 hJ1, hb, hd⟩
  · rintro ⟨hu, hs, hb, hd⟩
    exact ⟨(hJ hu).2 hs, hu, hb, hd⟩

end L14Aux

open L14Aux Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_fs_lemma_14 (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    (LmPlus n p : ℚ) = (1 / 2) * ((Nat.gcd (n ^ 2 - 1) (p - 1) : ℚ) - Nat.gcd (n - 1) (p - 1)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := by have := hn.2.1; omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hn.1) (even_iff_two_dvd.2 hpn)
  have hr : n.factorization p ≠ 0 := (Nat.Prime.factorization_pos_of_dvd hp hn0.ne' hpn).ne'
  obtain ⟨r, hr_def⟩ : ∃ r, r = n.factorization p := ⟨_, rfl⟩
  rw [← hr_def] at hr
  have h1 : LmPlus n p =
      (Finset.univ.filter fun xy : ZMod (p ^ r) × ZMod (p ^ r) =>
        IsUnit (xy.1 ^ 2 - 4 * xy.2) ∧
        IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) (xy.1 ^ 2 - 4 * xy.2)) ∧ IsUnit xy.2 ∧
        (X ^ 2 + C xy.1 * X + C xy.2) ∣ (X ^ n + X + C xy.1)).card := by
    unfold LmPlus
    rw [← hr_def]
    refine Eq.trans ?_ (p245a_range_card (p ^ r) (fun x y : ZMod (p ^ r) =>
        IsUnit (x ^ 2 - 4 * y) ∧
        IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) (x ^ 2 - 4 * y)) ∧ IsUnit y ∧
        (X ^ 2 + C x * X + C y) ∣ (X ^ n + X + C x)))
    congr 1
    apply Finset.filter_congr
    intro ab _
    have := pw n p r hr (ab.1 : ℤ) (ab.2 : ℤ)
    simpa only [Int.cast_natCast] using this
  have h2 := p245a_split_count p r n hp2 hr hn0 hpn
  rw [← h1] at h2
  have h3 : ((2 * LmPlus n p + Nat.gcd (n - 1) (p - 1) : ℕ) : ℚ) = (Nat.gcd (n ^ 2 - 1) (p - 1) : ℕ) := by
    exact_mod_cast h2
  push_cast at h3
  linarith
