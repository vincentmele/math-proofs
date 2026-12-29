/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.frobenius_inert_instances`, Prove2Me theorem c11bea01-6b65-52ab-b834-2977dcfa0c9e
  https://prove2.me/theorems/c11bea01-6b65-52ab-b834-2977dcfa0c9e
Submission 8cbb3952-2b1a-48ff-a043-15ca350ec81a by vincentmele,
  submitted 2026-12-24 19:27 UTC, accepted 2026-12-24 19:27 UTC.
Statement by vincentmele, published 2026-12-24 16:51 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 19:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_frobenius_inert_instances`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

private theorem jac_neg_one_aux (p : ℕ) (h4 : p % 4 = 3) : jacobiSym (-1) p = -1 := by
  have hodd : Odd p := Nat.odd_iff.2 (by omega)
  rw [jacobiSym.at_neg_one hodd]
  exact ZMod.χ₄_nat_three_mod_four h4

private theorem jac_two_aux (p : ℕ) (h8 : p % 8 = 3) : jacobiSym 2 p = -1 := by
  have hodd : Odd p := Nat.odd_iff.2 (by omega)
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_neg (by omega)]

private theorem jac_three_aux (p : ℕ) (h4 : p % 4 = 3) (h3 : p % 3 = 2) : jacobiSym 3 p = 1 := by
  have hodd : Odd p := Nat.odd_iff.2 (by omega)
  have := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := p) (by norm_num) h4
  have h2 : jacobiSym (p : ℤ) 3 = -1 := by
    rw [jacobiSym.mod_left]
    have : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
    rw [this]
    exact jac_two_aux 3 (by norm_num)
  push_cast at this
  rw [this, h2]; norm_num

private theorem part_one_aux (p : ℕ) (h : p % 48 = 35) :
    jacobiSym (-4) p = -1 ∧ jacobiSym 8 p = -1 ∧ jacobiSym (-3) p = -1 ∧ jacobiSym 24 p = -1 := by
  have h4 : p % 4 = 3 := by omega
  have h8 : p % 8 = 3 := by omega
  have h3 : p % 3 = 2 := by omega
  have a := jac_neg_one_aux p h4
  have b := jac_two_aux p h8
  have c := jac_three_aux p h4 h3
  have e4 : (-4 : ℤ) = (-1) * 2 ^ 2 := by norm_num
  have e8 : (8 : ℤ) = 2 ^ 3 := by norm_num
  have e3 : (-3 : ℤ) = (-1) * 3 := by norm_num
  have e24 : (24 : ℤ) = 2 ^ 3 * 3 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e4, jacobiSym.mul_left, jacobiSym.pow_left, a, b]; norm_num
  · rw [e8, jacobiSym.pow_left, b]; norm_num
  · rw [e3, jacobiSym.mul_left, a, c]; norm_num
  · rw [e24, jacobiSym.mul_left, jacobiSym.pow_left, b, c]; norm_num

private theorem part_two_aux (r : ℕ) (hr : r.Prime) (h8 : r % 8 = 5) (t : ℕ) (ht : r ∣ t ^ 2 + 1)
    (p : ℕ) (hp : p.Prime) (h48 : p % 48 = 35) (hpt : p % r = t % r) :
    jacobiSym (r : ℤ) p = -1 := by
  haveI : Fact r.Prime := ⟨hr⟩
  have hpodd : Odd p := Nat.odd_iff.2 (by omega)
  have hr4 : r % 4 = 1 := by omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hr4 hpodd, jacobiSym.mod_left]
  have e : (p : ℤ) % (r : ℤ) = (t : ℤ) % (r : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hpt
    simpa [Int.natCast_mod] using this
  rw [e, ← jacobiSym.mod_left, ← jacobiSym.legendreSym.to_jacobiSym]
  have htz : ((t : ℤ) : ZMod r) ^ 2 = -1 := by
    have : ((t ^ 2 + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ht
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this
    rw [Int.cast_natCast]
    linear_combination this
  have hne : ((t : ℤ) : ZMod r) ≠ 0 := by
    intro h0; rw [h0] at htz
    have h1 : (1 : ZMod r) = 0 := by linear_combination htz
    exact one_ne_zero h1
  have hpow := legendreSym.eq_pow r (t : ℤ)
  have hexp : r / 2 = 2 * (2 * (r / 8) + 1) := by omega
  have hval : ((legendreSym r (t : ℤ) : ℤ) : ZMod r) = -1 := by
    rw [hpow, hexp, pow_mul, htz]
    rw [Odd.neg_one_pow ⟨r / 8, rfl⟩]
  have hr2 : 2 < r := by have := hr.two_le; omega
  haveI : Fact (2 < r) := ⟨hr2⟩
  rcases legendreSym.eq_one_or_neg_one r hne with h1 | h1
  · rw [h1] at hval
    exact absurd (by simpa using hval) (ZMod.neg_one_ne_one (n := r)).symm
  · exact h1

theorem _root_.P2MRelease.sol_WilliamsVariants_frobenius_inert_instances :
    (∀ p : ℕ, p.Prime → p % 48 = 35 →
      jacobiSym (-4) p = -1 ∧ jacobiSym 8 p = -1 ∧ jacobiSym (-3) p = -1 ∧ jacobiSym 24 p = -1) ∧
    (∀ r : ℕ, r.Prime → r % 8 = 5 → ∀ t : ℕ, r ∣ t ^ 2 + 1 →
      ∀ p : ℕ, p.Prime → p % 48 = 35 → p % r = t % r → jacobiSym (r : ℤ) p = -1) :=
  ⟨fun p _ h => part_one_aux p h, fun r hr h8 t ht p hp h48 hpt => part_two_aux r hr h8 t ht p hp h48 hpt⟩
