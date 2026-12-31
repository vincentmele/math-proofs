/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `LarsenShiftedCarmichaelSq`, Prove2Me definition eb5ab1f5-bbda-5e18-b9ee-25d69f2ac186
  https://prove2.me/api/v1/definitions/eb5ab1f5-bbda-5e18-b9ee-25d69f2ac186
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-30 17:55 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-30 17:55 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# Larsen's method for `(±1, b)`-Carmichael numbers: square multipliers

A definition for the statements that extend the mission on V. Mele, *Larsen's method for $(\pm1,b)$-Carmichael
numbers, Carmichael numbers in every compatible progression, and the exponent $1/108$* (preprint, version of
28 December 2026) from the odd `b` with an admissible multiplier to every odd `b`. The mission was launched with the
definitions of version 1 (`Def_LarsenShiftedCarmichael`); this file imports them unchanged, and the one name below is
new in the namespace `LarsenShiftedCarmichael`.

A *square multiplier* is an admissible multiplier (Definition 1.2 of the source, `AdmissibleMultiplier`) with
condition (iii), "`b P⁻¹` has odd multiplicative order modulo `M_P`", replaced by "`b P⁻¹` is a square modulo `M_P`".
Every admissible multiplier is a square multiplier: a unit of odd order `o` is the square of its `((o + 1)/2)`-th
power.

Conventions, as in `AdmissibleMultiplier`:
* `M_P = λ_a(P)/2` is `multModulus a P`, and `b P⁻¹` is computed in `ZMod (multModulus a P)`. By condition (ii), `P`
  and `b` are units there, so `⁻¹` is the inverse and a square root of `b P⁻¹` is a unit.
* For `P = 1`, `M_1 = 1` and `ZMod 1` has one element, so conditions (i)–(iii′) hold trivially and (iv) says `b ∉ E`.
-/

namespace LarsenShiftedCarmichael

/-- **Square multiplier.** For `a ∈ {1, −1}` and an odd integer `b`, a *square multiplier* for `(a, b)` is a positive
squarefree odd integer `P` such that
(i) every prime `r ∣ P` satisfies `r ∤ b` and `r ≡ a + 2 (mod 4)`;
(ii) `M_P = λ_a(P)/2` is prime to `bP`;
(iii′) `b P⁻¹` is a square in `ℤ/M_P ℤ`;
(iv) `bP ∉ E`.
This is `AdmissibleMultiplier` with its odd-order conjunct replaced by `IsSquare`. -/
def SquareMultiplier (a b : ℤ) (P : ℕ) : Prop :=
  0 < P ∧ Squarefree P ∧ Odd P ∧
    (∀ r ∈ P.primeFactors, ¬ (r : ℤ) ∣ b ∧ (r : ℤ) ≡ a + 2 [ZMOD 4]) ∧
    Int.gcd (multModulus a P) (b * P) = 1 ∧
    IsSquare ((b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹) ∧
    ¬ InE (b * P)

end LarsenShiftedCarmichael
