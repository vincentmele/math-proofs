/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `LarsenShiftedCarmichaelLC`, Prove2Me definition 36f3b237-02e1-5da7-87df-20280d9b9ea5
  https://prove2.me/api/v1/definitions/36f3b237-02e1-5da7-87df-20280d9b9ea5
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-30 18:55 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-30 18:55 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# Larsen's method for `(±1, b)`-Carmichael numbers: Lucas–Carmichael numbers in progressions

Definitions for the statements on Lucas–Carmichael numbers in arithmetic progressions that extend the mission on
V. Mele, *Larsen's method for $(\pm1,b)$-Carmichael numbers, Carmichael numbers in every compatible progression, and
the exponent $1/108$* (preprint, version of 28 December 2026). The mission was launched with the definitions of
version 1 (`Def_LarsenShiftedCarmichael`); this file imports them unchanged, and every name below is new in the
namespace `LarsenShiftedCarmichael`.

Lucas–Carmichael numbers are the mission's `ABCarmichael.IsABCarmichael (-1) (-1)`, and `λ₊(g) = lcm{p + 1 : p ∣ g}`
is the mission's `lambdaA (-1) g`. For `g = 1` this is `2` (the convention of `lambdaA`), where `λ₊(1) = 1` would be the
natural value; this changes none of the definitions below: for `g = (r, m) = 1` and `m` even, `r` is odd, so
`(2, m) ∣ r + 1` holds anyway, and the condition "`t` odd" that `LCClass` then adds is implied by `t ≡ 1 (mod 12)`
wherever it is used.
-/

namespace LarsenShiftedCarmichael

/-- **LC compatibility.** With `g = (r, m)` (`= m` for `r = 0`) and `λ₊ = lambdaA (-1)`:
(C1) `g` is squarefree and prime to `2 λ₊(g)`;
(C2) `(λ₊(g), m) ∣ r + 1`;
(C3) if `3 ∣ g` and `9 ∣ m`, then `r ≡ 3 (mod 9)`. -/
def IsLCCompatible (r : ℤ) (m : ℕ) : Prop :=
  Squarefree (Int.gcd r m) ∧ Nat.Coprime (Int.gcd r m) (2 * lambdaA (-1) (Int.gcd r m)) ∧
    ((Nat.gcd (lambdaA (-1) (Int.gcd r m)) m : ℕ) : ℤ) ∣ r + 1 ∧
    (3 ∣ Int.gcd r m → 9 ∣ m → r ≡ 3 [ZMOD 9])

/-- The number of Lucas–Carmichael numbers `n ≤ x` with `n ≡ r (mod m)`. -/
noncomputable def lcCountAP (r : ℤ) (m : ℕ) (x : ℝ) : ℕ :=
  {n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.ncard

/-- (W1) and (W2) of the definition of a witness: `M` is squarefree, `M ∉ {1, 3}`, `(M, 2λ₊(M)) = 1`, and
`(M, m) = g`. -/
def LCWitnessBase (r : ℤ) (m M : ℕ) : Prop :=
  0 < M ∧ M ≠ 1 ∧ M ≠ 3 ∧ Squarefree M ∧ Nat.Coprime M (2 * lambdaA (-1) M) ∧ Nat.gcd M m = Int.gcd r m

/-- The system (W3) of the definition of a witness: `t ≡ −M⁻¹ (mod λ₊(M))` and `t ≡ (r/g)(M/g)⁻¹ (mod m/g)`, written
`tM ≡ −1 (mod λ₊(M))` and `t (M/g) ≡ r/g (mod m/g)`. -/
def LCWitnessSystem (r : ℤ) (m M : ℕ) (t : ℤ) : Prop :=
  t * (M : ℤ) ≡ -1 [ZMOD (lambdaA (-1) M : ℕ)] ∧
    t * ((M / Int.gcd r m : ℕ) : ℤ) ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)]

/-- **Odd-order witness** for `r mod m`: (W1), (W2), and a solution `t` of (W3) of odd order modulo
`Q = lcm(λ₊(M), m/g)`. -/
def LCOddOrderWitness (r : ℤ) (m M : ℕ) : Prop :=
  LCWitnessBase r m M ∧ ∃ t : ℤ, LCWitnessSystem r m M t ∧
    Odd (orderOf (t : ZMod (Nat.lcm (lambdaA (-1) M) (m / Int.gcd r m))))

/-- **Square witness** for `r mod m`: (W1), (W2), and a solution `t` of (W3) that is a square modulo
`Q = lcm(λ₊(M), m/g)`. -/
def LCSquareWitness (r : ℤ) (m M : ℕ) : Prop :=
  LCWitnessBase r m M ∧ ∃ t : ℤ, LCWitnessSystem r m M t ∧
    IsSquare (t : ZMod (Nat.lcm (lambdaA (-1) M) (m / Int.gcd r m)))

/-- The class of `r mod m` with `g = (r, m)`: `t ≡ r/g (mod m/g)` and `t g ≡ −1 (mod λ₊(g))`. -/
def LCClass (r : ℤ) (m : ℕ) (t : ℤ) : Prop :=
  t ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)] ∧
    t * (Int.gcd r m : ℤ) ≡ -1 [ZMOD (lambdaA (-1) (Int.gcd r m) : ℕ)]

/-- **The conclusion of the multiplier lemma, as a property.** For every reduced class `a mod q` that contains
integers `≡ 1 (mod 12)` and every positive odd squarefree `g` there is a squarefree odd `P` with at least two prime
factors, all `≡ 1 (mod 4)` and none dividing `g`, such that `λ₊(P)/2` is odd and prime to `q` and to `gP`,
`a⁻¹P ≡ 1 (mod q)`, and `−gP` is a square modulo `λ₊(P)/2`. -/
def LCSquareMultiplierProperty : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (a : ℤ), Int.gcd a q = 1 → (∃ n : ℤ, n ≡ a [ZMOD q] ∧ n ≡ 1 [ZMOD 12]) →
    ∀ (g : ℕ), 0 < g → Odd g → Squarefree g →
      ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
        (∀ p ∈ P.primeFactors, p % 4 = 1 ∧ ¬ p ∣ g) ∧
        Odd (lambdaA (-1) P / 2) ∧ Nat.Coprime (lambdaA (-1) P / 2) q ∧
        Nat.Coprime (lambdaA (-1) P / 2) (g * P) ∧
        (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (-((g * P : ℕ) : ZMod (lambdaA (-1) P / 2)))

end LarsenShiftedCarmichael
