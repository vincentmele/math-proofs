/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `LarsenShiftedCarmichaelV3`, Prove2Me definition c278ef47-9c69-5f0e-a050-ddcc8f532ff1
  https://prove2.me/api/v1/definitions/c278ef47-9c69-5f0e-a050-ddcc8f532ff1
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-29 17:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-29 17:57 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# Larsen's method for `(±1, b)`-Carmichael numbers: definitions added by version 3 of the source

Definitions for the statements that version 3 of the source adds to the mission on V. Mele, *Larsen's method for
$(\pm1,b)$-Carmichael numbers, Carmichael numbers in every compatible progression, and the exponent $1/108$*
(preprint, version of 28 December 2026), which builds on D. Larsen, *Carmichael numbers in all possible arithmetic
progressions* (arXiv:2504.09056v2). The mission was launched with the definitions of version 1
(`Def_LarsenShiftedCarmichael`); this file imports them unchanged, and every name below is new in the namespace
`LarsenShiftedCarmichael`.

Contents: Carmichael's function `λ(n)`; Larsen's Carmichael compatible progressions (Section 1.3); the count of
Carmichael numbers in a progression (Theorem 1.8); the count of Theorems 1.5 and 1.7 and the two properties
"Theorem 1.5 holds with exponent `c₀`" and "Theorem 1.7 holds with exponent `c₀`"; the two conditions (9.8) modulo
`12`; odd-order and square witnesses (Definition 9.8); and the conclusion of Lemma 9.6 as a property.

Conventions where Lean must say more than the source:
* Carmichael numbers are counted in Korselt's form `ABCarmichael.IsABCarmichael 1 1 n` (squarefree, composite,
  `n ≠ 1`, `p − 1 ∣ n − 1` for every prime `p ∣ n`), as in Theorem 1.6 of the mission.
* `g = (r, m)` is `Int.gcd r m`; for `r = 0` it is `m`, as Definition 9.8 asks.
* `r/g` is integer division, exact because `g ∣ r`.
* `t ≡ g⁻¹ (mod d)` is written `t g ≡ 1 (mod d)`.
-/

namespace LarsenShiftedCarmichael

/-- Carmichael's function `λ(n)`: the exponent of the group `(ℤ/nℤ)^×` (Notation of the source). -/
noncomputable def carLam (n : ℕ) : ℕ :=
  Monoid.exponent (ZMod n)ˣ

/-- **Section 1.3 (Larsen's definition, his p. 5).** With `g = (r, m)` and `h = (λ(g), m)`, the progression
`r mod m` is *Carmichael incompatible* if `(g, 2φ(g)) > 1`, or `h ∤ r − 1`, or `36 ∣ m`, `r ≡ 3 (mod 12)` and
`r/g ≡ 5` or `7 (mod 12)`; it is *Carmichael compatible* otherwise. -/
def IsCompatible (r : ℤ) (m : ℕ) : Prop :=
  Nat.gcd (Int.gcd r m) (2 * Nat.totient (Int.gcd r m)) = 1 ∧
  ((Nat.gcd (carLam (Int.gcd r m)) m : ℕ) : ℤ) ∣ r - 1 ∧
  ¬ (36 ∣ m ∧ r ≡ 3 [ZMOD 12] ∧
      (r / (Int.gcd r m : ℤ) ≡ 5 [ZMOD 12] ∨ r / (Int.gcd r m : ℤ) ≡ 7 [ZMOD 12]))

/-- The number of Carmichael numbers `n ≤ x` with `n ≡ r (mod m)` (Theorem 1.8). -/
noncomputable def carmichaelCountAP (r : ℤ) (m : ℕ) (x : ℝ) : ℕ :=
  {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.ncard

/-- The count of Theorems 1.5 and 1.7: the number of squarefree `Π ≤ x`, prime to `2m₀`, with
`ω(Π) ≡ 2 (mod ℓ₀)`, such that every prime `p ∣ Π` has `p ≡ a₀ (mod q₀)` and `p − 1 ∣ m₀Π − 1`. -/
noncomputable def prop1Count (m₀ q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (x : ℝ) : ℕ :=
  {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m₀) ∧
    N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
    ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((m₀ : ℤ) * N - 1)}.ncard

/-- **Theorem 1.5 with exponent `c₀`** (Larsen's Proposition 1, with `p − 1 ∣ m₀Π − 1`): for every positive odd
squarefree `m₀`, every positive `ℓ₀` with `4 ∤ ℓ₀`, every `q₀ > 0` and every `a₀` prime to `q₀` with
`(a₀ − 1, q₀) = 2`, and every `ε > 0`, the count `prop1Count` exceeds `x^{c₀ − ε}` for all large `x`. The argument
order is that of the mission's `thm_1_5`. -/
def Prop1Holds (c₀ : ℝ) : Prop :=
  ∀ (m₀ : ℕ), 0 < m₀ → Odd m₀ → Squarefree m₀ → ∀ (ℓ₀ : ℕ), 0 < ℓ₀ → ¬ 4 ∣ ℓ₀ →
    ∀ (q₀ : ℕ), 0 < q₀ → ∀ (a₀ : ℤ), Int.gcd a₀ q₀ = 1 → Int.gcd (a₀ - 1) q₀ = 2 →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ (c₀ - ε) < (prop1Count m₀ q₀ a₀ ℓ₀ x : ℝ)

/-- **Theorem 1.7 with exponent `c₀`**: `Prop1Holds c₀` without the hypothesis `4 ∤ ℓ₀`. -/
def Prop1HoldsAllL0 (c₀ : ℝ) : Prop :=
  ∀ (m₀ : ℕ), 0 < m₀ → Odd m₀ → Squarefree m₀ → ∀ (ℓ₀ : ℕ), 0 < ℓ₀ →
    ∀ (q₀ : ℕ), 0 < q₀ → ∀ (a₀ : ℤ), Int.gcd a₀ q₀ = 1 → Int.gcd (a₀ - 1) q₀ = 2 →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ (c₀ - ε) < (prop1Count m₀ q₀ a₀ ℓ₀ x : ℝ)

/-- The first condition of (9.8) for `r mod m` and an integer `t`: `t ≡ r/g (mod d₁)`, with `g = (r, m)` and
`d₁ = (m/g, 12)`. -/
def Mod12First (r : ℤ) (m : ℕ) (t : ℤ) : Prop :=
  t ≡ r / (Int.gcd r m : ℤ) [ZMOD (Nat.gcd (m / Int.gcd r m) 12 : ℕ)]

/-- The second condition of (9.8) for `r mod m` and an integer `t`: `t ≡ g⁻¹ (mod d₂)`, written `t g ≡ 1 (mod d₂)`,
with `g = (r, m)` and `d₂ = (λ(g), 12)`. -/
def Mod12Second (r : ℤ) (m : ℕ) (t : ℤ) : Prop :=
  t * (Int.gcd r m : ℤ) ≡ 1 [ZMOD (Nat.gcd (carLam (Int.gcd r m)) 12 : ℕ)]

/-- `t ≡ 1` or `t ≡ 11 (mod 12)`, that is, `t ≡ ±1 (mod 12)`. -/
def PlusMinusOne12 (t : ℤ) : Prop :=
  t ≡ 1 [ZMOD 12] ∨ t ≡ 11 [ZMOD 12]

/-- Conditions (W1) and (W2) of **Definition 9.8** for `r mod m` and `M`, with `g = (r, m)`: `M` is positive, odd and
squarefree, `(M, φ(M)) = 1`, and `(M, m) = g`. -/
def WitnessBase (r : ℤ) (m M : ℕ) : Prop :=
  0 < M ∧ Odd M ∧ Squarefree M ∧ Nat.Coprime M (Nat.totient M) ∧ Nat.gcd M m = Int.gcd r m

/-- The system (W3) of **Definition 9.8**: `t ≡ M⁻¹ (mod λ(M))` and `t ≡ (r/g)(M/g)⁻¹ (mod m/g)`, written
`tM ≡ 1 (mod λ(M))` and `t (M/g) ≡ r/g (mod m/g)`. -/
def WitnessSystem (r : ℤ) (m M : ℕ) (t : ℤ) : Prop :=
  t * (M : ℤ) ≡ 1 [ZMOD (carLam M : ℕ)] ∧
    t * ((M / Int.gcd r m : ℕ) : ℤ) ≡ r / (Int.gcd r m : ℤ) [ZMOD ((m / Int.gcd r m : ℕ) : ℤ)]

/-- **Definition 9.8 (odd-order witness).** (W1), (W2), and a solution `t` of the system (W3) has odd multiplicative
order modulo `Q = lcm(λ(M), m/g)`. -/
def OddOrderWitness (r : ℤ) (m M : ℕ) : Prop :=
  WitnessBase r m M ∧ ∃ t : ℤ, WitnessSystem r m M t ∧
    Odd (orderOf (t : ZMod (Nat.lcm (carLam M) (m / Int.gcd r m))))

/-- **Definition 9.8 (square witness).** (W1), (W2), and a solution `t` of the system (W3) is a square modulo
`Q = lcm(λ(M), m/g)`. -/
def SquareWitness (r : ℤ) (m M : ℕ) : Prop :=
  WitnessBase r m M ∧ ∃ t : ℤ, WitnessSystem r m M t ∧
    IsSquare (t : ZMod (Nat.lcm (carLam M) (m / Int.gcd r m)))

/-- **The conclusion of Lemma 9.6, as a property.** For every reduced class `a mod q` that contains integers
`≡ 1` or `11 (mod 12)` and every positive odd squarefree `g` there is a squarefree odd `P` with at least two prime
factors, all `≡ 3 (mod 4)` and none dividing `g`, such that `λ(P)/2` is odd and prime to `q` and to `gP`,
`a⁻¹P ≡ 1 (mod q)`, and `gP` is a square modulo `λ(P)/2`. -/
def SquareMultiplierProperty : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (a : ℤ), Int.gcd a q = 1 → (∃ n : ℤ, n ≡ a [ZMOD q] ∧ PlusMinusOne12 n) →
    ∀ (g : ℕ), 0 < g → Odd g → Squarefree g →
      ∃ P : ℕ, Squarefree P ∧ Odd P ∧ 2 ≤ P.primeFactors.card ∧
        (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ g) ∧
        Odd (carLam P / 2) ∧ Nat.Coprime (carLam P / 2) q ∧ Nat.Coprime (carLam P / 2) (g * P) ∧
        (a : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((g * P : ℕ) : ZMod (carLam P / 2)))

end LarsenShiftedCarmichael
