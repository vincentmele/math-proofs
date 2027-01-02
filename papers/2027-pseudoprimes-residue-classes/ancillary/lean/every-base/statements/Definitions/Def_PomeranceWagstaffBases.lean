import Mathlib
import Definitions.Def_PomeranceWagstaff

/-!
# Pseudoprimes in residue classes for every base: the count, the base condition, the stable form, the inputs

Definitions for the statements of this mission. They are built on the definitions of the mission
`PomeranceWagstaff`, which are used unchanged: `coprimePart` (`n_a`), `ell` (`ℓ_a(n)`), `IsPseudoprime`, the
conditions `CondH` (i), `CondG` (ii), `CondJacobi` (iii), their conjunction `PWConditions`, `NoPseudoprimeInClass`
and `CondIIIstar`.

* `CountForm a r m`: the class `r (mod m)` contains more than `x ^ (1/108 - ε)` base-`a` pseudoprimes up to `x`,
  for every `ε > 0` and all large `x`.
* `sqfPart a` and `BaseCondition a`: the squarefree part of `a` and the condition on `a` under which the
  conditions (i), (ii), (iii) imply `CondIIIstar` in every class with `gcd(r, m)` even.
* `LiftPW`, `StablePW`, `Target`: refinements of a class to multiples of its modulus that satisfy (i), (ii), (iii),
  and the condition that characterises the classes having such a refinement modulo every multiple.
* `eM`, `Seeds`: the squarefree products of primes counted by the seed statement, for every positive modulus.
* `carmichaelLambda`, `ResidueFactorization`, `IsMultiplier`: Carmichael's function, factorisations of a residue
  class into units `≡ 3 (mod 4)` with a character condition, and the multipliers built from them.
* `IsAdmissible`: the units `u (mod q)` with `u ≡ 3 (mod 4)` and `u ≢ 1` modulo every odd prime of `q`.
-/

namespace PomeranceWagstaffBases

open PomeranceWagstaff

/-- The count form: for every `ε > 0` and all large real `x`, the class `r (mod m)` contains more than
`x ^ (1/108 - ε)` base-`a` pseudoprimes `n ≤ x` (the set counted is finite, as `n ≤ x`; `ncard` is its cardinality). -/
def CountForm (a r m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) <
    ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ IsPseudoprime a n}.ncard : ℝ)

/-- The squarefree part `sqf(a)` of `a`: the product of the primes `p` that divide `a` to an odd power (so that
`a = sqf(a) · b²` with `sqf(a)` squarefree, for `a ≥ 1`). -/
def sqfPart (a : ℕ) : ℕ := ∏ p ∈ a.primeFactors, if Odd (a.factorization p) then p else 1

/-- The base condition, with `s = sqf(a)`: "`s = 1`, or `s = 2`, or `s` is a prime `≡ 1 (mod 8)`; and `(s/q) = 1` for
every odd prime `q ∣ a` with `q ∤ s`" (`(s/q)` is the Jacobi, here Legendre, symbol). -/
def BaseCondition (a : ℕ) : Prop :=
  (sqfPart a = 1 ∨ sqfPart a = 2 ∨ ((sqfPart a).Prime ∧ sqfPart a % 8 = 1)) ∧
  ∀ q : ℕ, q.Prime → Odd q → q ∣ a → ¬ q ∣ sqfPart a →
    jacobiSym ((sqfPart a : ℕ) : ℤ) q = 1

/-- The class `r (mod m)` has a *refinement* to the modulus `M` satisfying (i), (ii), (iii): a natural number `r'`
with `r' ≡ r (mod m)` such that the class `r' (mod M)` satisfies `PWConditions` (the divisibility `m ∣ M` is a
hypothesis of the uses, not part of this definition). -/
def LiftPW (a r m M : ℕ) : Prop :=
  ∃ r' : ℕ, r' ≡ r [MOD m] ∧ PWConditions a r' M

/-- For every positive multiple `M` of `m`, some refinement of `r (mod m)` to `M` satisfies (i), (ii), (iii)
(some refinement for each `M`, not every refinement). -/
def StablePW (a r m : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → m ∣ M → LiftPW a r m M

/-- "(i) and (ii) hold for `r (mod m)` if `g = gcd(r, m)` is odd, and `CondIIIstar` holds if `g` is even". -/
def Target (a r m : ℕ) : Prop :=
  (¬ Even (Nat.gcd r m) ∧ CondH a r m ∧ CondG a r m) ∨
  (Even (Nat.gcd r m) ∧ CondIIIstar a r m)

/-- `e_m := gcd(m, 2)`. -/
def eM (m : ℕ) : ℕ := Nat.gcd m 2

/-- The seeds: the squarefree `Π ≤ x`, prime to `2 m q₀`, with `ω(Π) ≡ 2 (mod ℓ₀)`, such that every prime `p ∣ Π`
satisfies `p ≡ a₀ (mod q₀)` and `(p - 1)/e_m ∣ m Π - 1`.  (`ω` is the number of prime factors; the quotient
`(p - 1)/e_m` is taken in `ℤ`, and is exact for odd `p`.) -/
def Seeds (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (x : ℝ) : Set ℕ :=
  {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m * q₀) ∧
    N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
    ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) / (eM m : ℤ) ∣ (m : ℤ) * N - 1}

/-- Carmichael's function `λ(n)`: the exponent of the group `(ℤ/nℤ)^×`. -/
noncomputable def carmichaelLambda (n : ℕ) : ℕ :=
  Monoid.exponent (ZMod n)ˣ

/-- "There are `k ≥ 2` and units `a₁, …, a_k` modulo `q` with `aᵢ ≡ 3 (mod 4)`, `aᵢ ≢ 1` modulo every odd prime of
`q`, `χ(aᵢ) = 1` and `a₁ ⋯ a_k ≡ α (mod q)`."  (`χ(a) = 1` is read for the residue class of the integer `a` in
`ZMod q`.) -/
def ResidueFactorization (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) : Prop :=
  ∃ (k : ℕ) (u : Fin k → ℤ), 2 ≤ k ∧
    (∀ i, Int.gcd (u i) q = 1 ∧ u i ≡ 3 [ZMOD 4] ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (u i ≡ 1 [ZMOD ℓ])) ∧ χ ((u i : ℤ) : ZMod q) = 1) ∧
    ∏ i, u i ≡ α [ZMOD q]

/-- `P` is a multiplier for `(q, χ, α, G)`: squarefree, odd, prime to `q`, at least two prime factors, all
`≡ 3 (mod 4)`, none dividing `G`, with `χ(r) = 1` for every prime `r ∣ P`; `λ(P)/2` odd and prime to `q` and to
`G P`; `α⁻¹ P = 1` in `ZMod q`; and `G P` a square modulo `λ(P)/2`. -/
def IsMultiplier (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) (G P : ℕ) : Prop :=
  Squarefree P ∧ Odd P ∧ Nat.Coprime P q ∧ 2 ≤ P.primeFactors.card ∧
    (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ G ∧ χ ((p : ℕ) : ZMod q) = 1) ∧
    Odd (carmichaelLambda P / 2) ∧ Nat.Coprime (carmichaelLambda P / 2) q ∧
    Nat.Coprime (carmichaelLambda P / 2) (G * P) ∧
    (α : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((G * P : ℕ) : ZMod (carmichaelLambda P / 2)))

/-- A natural number `u` represents an *admissible* unit modulo `q`: `u` is prime to `q`, `u ≡ 3 (mod 4)`, and
`u ≢ 1` modulo every odd prime divisor of `q`. -/
def IsAdmissible (q u : ℕ) : Prop :=
  Nat.Coprime u q ∧ u % 4 = 3 ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ u ≡ 1 [MOD ℓ]

end PomeranceWagstaffBases
