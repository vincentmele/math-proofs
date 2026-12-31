/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `LarsenShiftedCarmichael`, Prove2Me definition b94b9333-9af0-55fd-9ac1-bf04784e89fc
  https://prove2.me/api/v1/definitions/b94b9333-9af0-55fd-9ac1-bf04784e89fc
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-26 21:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-26 21:27 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael

/-!
# Larsen's method for `(±1, b)`-Carmichael numbers: definitions

Definitions for the mission on V. Mele,
*Larsen's method for $(\pm1,b)$-Carmichael numbers, and the exponent $1/108$ in his propositions*
(preprint, version of 26 December 2026), which builds on D. Larsen, *Carmichael numbers in all possible arithmetic
progressions* (arXiv:2504.09056v2): the exceptional set `E`, the squarefree part,
the multiplier modulus `λ_a(P)` and admissible multipliers (Section 1.2, Definition 1.2), the modulus `K` of
Lemma 3.1, the count of seeds of Proposition 4.1, Table 1, the sets `P₂(n₂)`, `N₂`, `P₃(n₃)` and Hypothesis 5.3 of
Section 5.2, the phase `𝐞(u)` and the distance to the nearest integer (Notation, Section 7), and the prime-counting
and character sums of Larsen's Lemmas 2–6 (Section 2.2).

This file imports the platform bundle `ABCarmichael` (`IsABCarmichael`, `count`, `countPrimeTo`) and redefines none
of it. `(a, b)`-Carmichael numbers (Definition 1.1 of the source) are `ABCarmichael.IsABCarmichael a b`.

Conventions where Lean must say more than the source:
* `(p − a)/2` is the natural number `halfShift a p`; it is exact for odd `p`, which every statement ensures.
* `P⁻(m)`, the least prime factor, is `Nat.minFac m` (`Nat.minFac 1 = 1`).
* `u ∼ U` means `U ≤ u < 2U` (Notation of the source).
* The `limsup` of Hypothesis 5.3 is written as: for every `ε > 0`, the mean is at most `1/|P₂(n₂)| + ε` for all large
  admissible `n₃`.
* Real powers are `Real.rpow`; `π(X; q, c)` counts primes `p ≤ X` with `p ≡ c (mod q)`.
-/

namespace LarsenShiftedCarmichael

/-! ### Section 1.2: the exceptional set, the squarefree part, admissible multipliers -/

/-- The exceptional set `E = {−s² : s odd} ∪ {−3s² : s odd} = {−1, −3, −9, −25, −27, −49, …}` (Section 1.2). -/
def InE (t : ℤ) : Prop :=
  ∃ s : ℤ, Odd s ∧ (t = -s ^ 2 ∨ t = -3 * s ^ 2)

/-- `sqf(t)`, the squarefree part of `|t|`: the squarefree `t'` with `|t| = s² t'` (Section 1.2), that is, the
product of the primes that divide `|t|` to an odd power. (`sqf 0 = 1`; the source uses `t ≠ 0` only.) -/
def sqf (t : ℤ) : ℕ :=
  ∏ p ∈ t.natAbs.primeFactors, if Odd (padicValNat p t.natAbs) then p else 1

/-- The radical of `n`: the product of its distinct prime factors (`rad 1 = 1`). -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- `K = lcm(3, rad|t|)` (Lemma 3.1 (d)). -/
def Klcm (t : ℤ) : ℕ :=
  Nat.lcm 3 (rad t.natAbs)

/-- `λ_a(P) = lcm{r − a : r ∣ P prime}`, with `λ_a(1) = 2` (Section 1.2). -/
def lambdaA (a : ℤ) (P : ℕ) : ℕ :=
  if P = 1 then 2 else P.primeFactors.lcm fun r => ((r : ℤ) - a).natAbs

/-- `M_P = λ_a(P)/2` (Definition 1.2 (ii)). -/
def multModulus (a : ℤ) (P : ℕ) : ℕ :=
  lambdaA a P / 2

/-- **Definition 1.2.** For `a ∈ {1, −1}` and an odd integer `b`, an *admissible multiplier* for `(a, b)` is a positive
squarefree odd integer `P` such that
(i) every prime `r ∣ P` satisfies `r ∤ b` and `r ≡ a + 2 (mod 4)`;
(ii) `M_P = λ_a(P)/2` is prime to `bP`;
(iii) `b P⁻¹` has odd multiplicative order in `(ℤ/M_P ℤ)^×`;
(iv) `bP ∉ E`.
For `P = 1` conditions (i)–(iii) are empty (`M_1 = 1`) and (iv) says `b ∉ E`. -/
def AdmissibleMultiplier (a b : ℤ) (P : ℕ) : Prop :=
  0 < P ∧ Squarefree P ∧ Odd P ∧
    (∀ r ∈ P.primeFactors, ¬ (r : ℤ) ∣ b ∧ (r : ℤ) ≡ a + 2 [ZMOD 4]) ∧
    Int.gcd (multModulus a P) (b * P) = 1 ∧
    Odd (orderOf ((b : ZMod (multModulus a P)) * ((P : ZMod (multModulus a P)))⁻¹)) ∧
    ¬ InE (b * P)

/-! ### Proposition 4.1: the count of seeds -/

/-- The number of squarefree `N ≤ x`, prime to `2bmq₀`, with `ω(N) ≡ 2 (mod ℓ₀)`, such that every prime `p ∣ N`
satisfies `p ≡ a₀ (mod q₀)` and `p − a ∣ mN − b` (Proposition 4.1). `ω(N)` is the number of distinct prime
factors. -/
noncomputable def seedCount (a b : ℤ) (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (x : ℝ) : ℕ :=
  {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * b.natAbs * m * q₀) ∧
    N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
    ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - a) ∣ ((m : ℤ) * N - b)}.ncard

/-- **The conclusion of Proposition 4.1 with exponent `c₀`.** For `a ∈ {1, −1}`, an odd integer `b`, a positive odd
squarefree `m` with `gcd(b, m) = 1` and `bm ∉ E`, an even modulus `q₀ > 0`, an integer `a₀` prime to `q₀` with
`(a₀ − a, q₀) = 2`, and a positive integer `ℓ₀` with `4 ∤ ℓ₀`, and `ℓ₀ ≡ 2 (mod 4)` if `a = −1`: for every `ε > 0`
there is `x₀` such that for every `x ≥ x₀` there are more than `x^{c₀ − ε}` seeds (`seedCount`). Proposition 4.1 of
the source asserts this for `c₀ = 1/108` (and, a fortiori, for Larsen's `c₀ = 1/168`). -/
def SeedProperty (c₀ : ℝ) : Prop :=
  ∀ (a b : ℤ) (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ),
    (a = 1 ∨ a = -1) → Odd b → 0 < m → Odd m → Squarefree m → Int.gcd b m = 1 → ¬ InE (b * m) →
    0 < q₀ → Even q₀ → Int.gcd a₀ q₀ = 1 → Int.gcd (a₀ - a) q₀ = 2 →
    0 < ℓ₀ → ¬ 4 ∣ ℓ₀ → (a = -1 → ℓ₀ % 4 = 2) →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ (c₀ - ε) < (seedCount a b m q₀ a₀ ℓ₀ x : ℝ)

/-! ### Proposition 5.2: Table 1 -/

/-- **Table 1** of the source: the triples `(a, b, P)`, one for each `a ∈ {1, −1}` and each `b ∈ E` with
`|b| ≤ 1000`. -/
def multiplierTable : List (ℤ × ℤ × ℕ) :=
  [(1, -1, 161), (1, -3, 517), (1, -9, 11), (1, -25, 83), (1, -27, 3013), (1, -49, 11), (1, -75, 6049),
   (1, -81, 83), (1, -121, 59), (1, -147, 2461), (1, -169, 11), (1, -225, 59), (1, -243, 517), (1, -289, 11),
   (1, -361, 59), (1, -363, 3901), (1, -441, 59), (1, -507, 2461), (1, -529, 11), (1, -625, 161),
   (1, -675, 2461), (1, -729, 11), (1, -841, 161), (1, -867, 2461), (1, -961, 59),
   (-1, -1, 5), (-1, -3, 241), (-1, -9, 13), (-1, -25, 13), (-1, -27, 241), (-1, -49, 5), (-1, -75, 73),
   (-1, -81, 13), (-1, -121, 5), (-1, -147, 241), (-1, -169, 5), (-1, -225, 13), (-1, -243, 241),
   (-1, -289, 5), (-1, -361, 5), (-1, -363, 793), (-1, -441, 37), (-1, -507, 73), (-1, -529, 5),
   (-1, -625, 13), (-1, -675, 73), (-1, -729, 13), (-1, -841, 5), (-1, -867, 73), (-1, -961, 5)]

/-! ### Section 5.2: the sets of Larsen's Lemma 18 with the shift, and Hypothesis 5.3 -/

/-- `𝒯 = 𝒯_T`: the positive integers with no prime factor `≡ 1 (mod 2^T)` (Section 5.2). -/
def InTT (T m : ℕ) : Prop :=
  0 < m ∧ ∀ ℓ ∈ m.primeFactors, ¬ ℓ ≡ 1 [MOD 2 ^ T]

/-- `(p − a)/2` for a prime `p`, as a natural number (exact for odd `p`). -/
def halfShift (a : ℤ) (p : ℕ) : ℕ :=
  (((p : ℤ) - a) / 2).toNat

open Classical in
/-- `P₂(n₂) = {p ∼ n₂ prime : (p − a)/2 ∈ 𝒯, P⁻((p − a)/2) ≥ n₂^{1/100}}` (Section 5.2). -/
noncomputable def P2set (a : ℤ) (T n₂ : ℕ) : Finset ℕ :=
  (Finset.Ico n₂ (2 * n₂)).filter fun p =>
    p.Prime ∧ InTT T (halfShift a p) ∧ (n₂ : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ)

/-- `N₂ = lcm{(p − a)/2 : p ∈ P₂(n₂)}` (Section 5.2; `1` if `P₂(n₂)` is empty). -/
noncomputable def N2 (a : ℤ) (T n₂ : ℕ) : ℕ :=
  (P2set a T n₂).lcm (halfShift a)

open Classical in
/-- `P₃(n₃) = {p ∼ n₃ prime : (p − a)/2 ∈ 𝒯, P⁻((p − a)/2) ≥ n₃^{1/100}, p ≡ ab (mod N₂)}` (Section 5.2). -/
noncomputable def P3set (a b : ℤ) (T n₂ n₃ : ℕ) : Finset ℕ :=
  (Finset.Ico n₃ (2 * n₃)).filter fun p =>
    p.Prime ∧ InTT T (halfShift a p) ∧ (n₃ : ℝ) ^ ((1 : ℝ) / 100) ≤ ((halfShift a p).minFac : ℝ) ∧
      (p : ℤ) ≡ a * b [ZMOD (N2 a T n₂)]

open Classical in
/-- The non-principal Dirichlet characters `χ` modulo `q` with `χ^{2^T} = χ₀` (Section 5.2). -/
noncomputable def chars2T (T q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  Finset.univ.filter fun χ => χ ≠ 1 ∧ χ ^ (2 ^ T) = 1

/-- For a prime `p`, `Σ χ(p₂ p₂'⁻¹)` over the non-principal `χ mod (p − a)/2` with `χ^{2^T} = χ₀`
(the inner sum of Hypothesis 5.3). -/
noncomputable def charSumLS (a : ℤ) (T p p₂ p₂' : ℕ) : ℂ :=
  ∑ χ ∈ chars2T T (halfShift a p),
    χ ((p₂ : ZMod (halfShift a p)) * ((p₂' : ZMod (halfShift a p)))⁻¹)

/-- **Hypothesis 5.3** for `a`, `b` and `T`: for every large `n₂` and every pair of distinct primes
`p₂, p₂' ∈ P₂(n₂)`,
`limsup_{n₃} |(1/|P₃(n₃)|) Σ_{p ∈ P₃(n₃)} Σ_{χ mod (p−a)/2, χ ≠ χ₀, χ^{2^T} = χ₀} χ(p₂ p₂'⁻¹)| ≤ 1/|P₂(n₂)|`,
where `n₃` runs over the integers with `P₃(n₃) ≠ ∅` and `n₃^{1/100} > 2n₂`. The `limsup` is written as: for every
`ε > 0`, for all large such `n₃` the absolute value is at most `1/|P₂(n₂)| + ε`. Unproved; used only as a
hypothesis. -/
def HypothesisLS (a b : ℤ) (T : ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ n₂ : ℕ, N₀ ≤ n₂ → ∀ p₂ ∈ P2set a T n₂, ∀ p₂' ∈ P2set a T n₂, p₂ ≠ p₂' →
    ∀ ε : ℝ, 0 < ε → ∃ N₃ : ℕ, ∀ n₃ : ℕ, N₃ ≤ n₃ → (P3set a b T n₂ n₃).Nonempty →
      (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100) →
        ‖(∑ p ∈ P3set a b T n₂ n₃, charSumLS a T p p₂ p₂') / ((P3set a b T n₂ n₃).card : ℂ)‖ ≤
          1 / ((P2set a T n₂).card : ℝ) + ε

/-! ### Section 7: the phase and the distance to the nearest integer -/

/-- `𝐞(u) = exp(2πiu)` (Notation of the source). -/
noncomputable def ephase (u : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))

/-- `‖u‖`, the distance from `u` to the nearest integer (Notation of the source). -/
noncomputable def distNearestInt (u : ℝ) : ℝ :=
  |u - (round u : ℝ)|

/-! ### Section 2.2: primes in progressions and character sums (Larsen's Lemmas 2–6) -/

/-- `π(X; q, c)`: the number of primes `p ≤ X` with `p ≡ c (mod q)`. -/
noncomputable def piAP (X : ℝ) (q : ℕ) (c : ℤ) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ℝ) ≤ X ∧ (p : ℤ) ≡ c [ZMOD q]}.ncard

/-- `max_{(c,q)=1} |π(X; q, c) − π(X)/φ(q)|`, the maximum over the reduced residues `0 ≤ c < q`; `π(X)` is
`Nat.primeCounting ⌊X⌋₊`. -/
noncomputable def apError (X : ℝ) (q : ℕ) : ℝ :=
  ⨆ c : {c : ℕ // c < q ∧ Nat.Coprime c q},
    |(piAP X q c.1 : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / (Nat.totient q : ℝ)|

/-- `ψ(X, χ) = Σ_{n ≤ X} Λ(n) χ(n)`. -/
noncomputable def psiChar {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)

open Classical in
/-- `ψ'(X, χ)`: `ψ(X, χ)` for non-principal `χ` and `ψ(X, χ) − X` for the principal character (Section 2.2). -/
noncomputable def psiPrime {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) : ℂ :=
  psiChar χ X - (if χ = 1 then (X : ℂ) else 0)

open Classical in
/-- `Σ_{q ≤ Q} (q/φ(q)) Σ*_{χ mod q} max_{X' ∈ [X₁, X₂]} w(X') |ψ'(X', χ)|`, the sum over the primitive characters
`χ` modulo `q`, for moduli `q ∈ [1, Q]` with `s ∤ q` (no restriction for `s = 0`, since `0 ∤ q` for `q ≥ 1`) and a
weight `w`. Larsen's
Lemmas 4 and 5 take `w = 1`, `[X₁, X₂] = [0, X]`; Lemma 6 takes `w(X') = 1/X'` on `[√X, X]`. -/
noncomputable def vaughanSum (Q X₁ X₂ : ℝ) (s : ℕ) (w : ℝ → ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => ¬ s ∣ q),
    ((q : ℝ) / (Nat.totient q : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ⨆ X' : Set.Icc X₁ X₂, w X' * ‖psiPrime χ X'‖

end LarsenShiftedCarmichael
