/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `GP2aLowerHalfV2`, Prove2Me definition 992d9b63-7147-551e-aba0-e03d4c45edb7
  https://prove2.me/api/v1/definitions/992d9b63-7147-551e-aba0-e03d4c45edb7
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-27 02:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-27 02:18 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

/-!
# Carmichael numbers with `(log x)^ν` prime factors: definitions added for version 2 of the source

Definitions for the statements added to the mission on V. Mele, *Carmichael numbers with `(log x)^ν` prime factors:
lower bounds under the generalised Riemann hypothesis, and an unconditional upper bound* (preprint, version of
26 December 2026), in its version 2: `π(t; d, 1)` and `AP*(θ; B)` (Definition 1.2), `ψ(x; q, a)` and Hypothesis M
(Section 1.2), `c_θ(ν)` (Theorem 1.6), `λ(n)` and `C♭_k(x; β)` (Section 1.3), `Ψ*(x, y)` and `Ψ(x, y)` (Section 2),
and the parameters and hypotheses (C1)–(C4) of Proposition 8.1.

The mission was launched with the definitions of version 1, `Definitions.Def_GP2aLowerHalf`, which this file imports
and does not change; every name below is new in the namespace `GP2aLowerHalf` (none is defined there). Conventions as
in that file: `π(t)` for real `t` is `Nat.primeCounting ⌊t⌋₊`, `x ^ s` for real `s` is `Real.rpow`, `L_y` is
`lcmUpTo y`, and `C_k(x)` counts Carmichael numbers in Korselt's form (`carmichaelCount`); `C♭_k(x; β)` follows it.
-/

namespace GP2aLowerHalf

/-! ### Primes in progressions to divisors of `L_y`, Hypothesis M, the hierarchy, `λ(n)`, smooth numbers, and the
parameters of Proposition 8.1 -/

/-- `π(t; d, 1)`: the number of primes `p ≤ t` with `p ≡ 1 (mod d)` (Definition 1.2). -/
noncomputable def piOneMod (t : ℝ) (d : ℕ) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ℝ) ≤ t ∧ p ≡ 1 [MOD d]}.ncard

/-- The divisors `d` of `L` with `T^{1−ε} < d ≤ T` (the set `𝒟` of Definition 1.2 and Lemma 5.4, for `L = L_y`). -/
noncomputable def divisorsIn (L : ℕ) (T ε : ℝ) : Finset ℕ :=
  L.divisors.filter fun d => T ^ (1 - ε) < (d : ℝ) ∧ (d : ℝ) ≤ T

/-- `AP*(θ; B)` (Definition 1.2): for every `ε > 0` there is `Y₀` such that for every real `Y ≥ Y₀`, with
`T = Y^θ` and `𝒟 = {d ∣ L_{(log Y)^B} : T^{1−ε} < d ≤ T}`,
`∑_{d ∈ 𝒟} (π(Y; d, 1) − π(√Y; d, 1)) ≥ Y^{−ε} ∑_{d ∈ 𝒟} Y/d`. The source takes `0 < θ < 1` and `B > 1`; the
predicate is defined here for all real `θ`, `B`, and every statement that uses it assumes those ranges. -/
def APStarB (θ B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
    Y ^ (-ε) * ∑ d ∈ divisorsIn (lcmUpTo (Real.log Y ^ B)) (Y ^ θ) ε, Y / (d : ℝ) ≤
      ∑ d ∈ divisorsIn (lcmUpTo (Real.log Y ^ B)) (Y ^ θ) ε,
        ((piOneMod Y d : ℝ) - (piOneMod (Real.sqrt Y) d : ℝ))

/-- `AP*(θ)` (Definition 1.2): `AP*(θ; B)` holds for every `B > 1`. -/
def APStar (θ : ℝ) : Prop :=
  ∀ B : ℝ, 1 < B → APStarB θ B

/-- `ψ(x; q, a) = ∑_{n ≤ x, n ≡ a (mod q)} Λ(n)` (Section 1.2), with `Λ` the von Mangoldt function of Mathlib. -/
noncomputable def psiAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q]), ArithmeticFunction.vonMangoldt n

/-- **Hypothesis M** (Section 1.2): Montgomery's conjecture in the corrected form of Friedlander and Granville, as
Kandhil, Languasco and Moree state it (Conjecture 3, p. 9): "For any `ε > 0`, `(a, q) = 1`, uniformly for
`1 ≤ q < x` we have `ψ(x; q, a) − x/φ(q) ≪ √(x/q) x^ε`." The implied constant `C` depends on `ε` only. A conjecture;
it is used only as a hypothesis. -/
def HypothesisM : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, ∀ q a : ℕ, 1 ≤ q → (q : ℝ) < x → Nat.Coprime a q →
    |psiAP x q a - x / (Nat.totient q : ℝ)| ≤ C * Real.sqrt (x / q) * x ^ ε

/-- `c_θ(ν)` of Theorem 1.6: `θν` for `ν ≥ 1/(2θ)`, and `θ − (1 − ν)/(2ν)` for `ν < 1/(2θ)`. The source defines it
on `(1/(1+2θ), 1)`; it is defined here for every real `ν`, and every statement uses it on that interval only. -/
noncomputable def cTheta (θ ν : ℝ) : ℝ :=
  if 1 / (2 * θ) ≤ ν then θ * ν else θ - (1 - ν) / (2 * ν)

/-- Carmichael's function of a squarefree `n`: `λ(n) = lcm{p − 1 : p ∣ n}`, with `λ(1) = 1` (Section 1.3, before
Corollary 1.10; Section 9). -/
def carmLambda (n : ℕ) : ℕ :=
  n.primeFactors.lcm fun p => p - 1

/-- `C♭_k(x; β)` (Section 1.3, before Corollary 1.10): the number of Carmichael numbers `n ≤ x` with exactly `k`
prime factors and `λ(n) ≤ x^β`, in Korselt's form as `carmichaelCount`. -/
noncomputable def carmichaelCountFlat (k : ℕ) (x β : ℝ) : ℝ :=
  ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x ∧
    (carmLambda n : ℝ) ≤ x ^ β}.ncard : ℝ)

/-- `Ψ*(x, y)`: the number of integers `1 ≤ n ≤ x` with `P*(n) ≤ y` (Section 2, before Lemma 2.9). -/
noncomputable def PsiStar (x y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y).card

/-- `Ψ(x, y)`: the number of integers `1 ≤ n ≤ x` all of whose prime factors are at most `y` (`P⁺(n) ≤ y`;
Lemma 2.9). -/
noncomputable def PsiSmooth (x y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n => ∀ p : ℕ, p ∈ n.primeFactors → (p : ℝ) ≤ y).card

/-- Proposition 8.1: `K = 15Y/(η²Nλ)`, `λ = log Y`, for `N` controllers at scale `Y` with threshold `η`. -/
noncomputable def ctrlK (Y η : ℝ) (N : ℕ) : ℝ :=
  15 * Y / (η ^ 2 * (N : ℝ) * Real.log Y)

/-- Proposition 8.1: `κ = ⌈6 log(300K⁺)⌉` with `K⁺ = max(K, 1)`. -/
noncomputable def ctrlKappa (Y η : ℝ) (N : ℕ) : ℕ :=
  ⌈6 * Real.log (300 * max (ctrlK Y η N) 1)⌉₊

/-- Proposition 8.1: `D = MY^κ`. -/
noncomputable def ctrlD (Y η : ℝ) (N M : ℕ) : ℝ :=
  (M : ℝ) * Y ^ ctrlKappa Y η N

/-- Proposition 8.1: `ω₀ = ⌊2 log M/λ⌋`. -/
noncomputable def ctrlOmega0 (Y : ℝ) (M : ℕ) : ℕ :=
  ⌊2 * Real.log (M : ℝ) / Real.log Y⌋₊

/-- Proposition 8.1: `n' = N − 3κ − ω₀` (natural-number subtraction; exact under (C1), which gives
`3κ + ω₀ ≤ ηN ≤ N`). -/
noncomputable def ctrlNPrime (Y η : ℝ) (N M : ℕ) : ℕ :=
  N - 3 * ctrlKappa Y η N - ctrlOmega0 Y M

/-- Proposition 8.1: `L' = lcm(M, q₁ − 1, …, q_κ − 1)`. -/
def ctrlLprime {κ : ℕ} (M : ℕ) (qs : Fin κ → ℕ) : ℕ :=
  Nat.lcm M ((Finset.univ : Finset (Fin κ)).lcm fun j => qs j - 1)

/-- Proposition 8.1(b): the number of pairs `(B, I)` with `B ⊆ 𝒫'`, `I ⊆ {1, …, κ}`, `|B| + |I| = R` and
`∏_{p ∈ B} p ∏_{j ∈ I} q_j ≡ g (mod L')` (equality in `ZMod L'`). -/
noncomputable def ctrlPairCount {κ : ℕ} (P' : Finset ℕ) (qs : Fin κ → ℕ) (L' : ℕ) (g : ℤ) (R : ℕ) : ℕ :=
  ((P'.powerset ×ˢ (Finset.univ : Finset (Fin κ)).powerset).filter fun BI =>
    BI.1.card + BI.2.card = R ∧ ((((∏ p ∈ BI.1, p) * ∏ j ∈ BI.2, qs j : ℕ) : ZMod L') = (g : ZMod L'))).card

/-- Proposition 8.1(b): the lower bound `(n'/R)^{R−κ}/(10D(κ+1)√R)` (the exponent `R − κ` is a natural-number
subtraction, exact under (C3), which gives `R ≥ 2κ`). -/
noncomputable def ctrlBound (Y η : ℝ) (N M R : ℕ) : ℝ :=
  ((ctrlNPrime Y η N M : ℝ) / R) ^ (R - ctrlKappa Y η N) /
    (10 * ctrlD Y η N M * ((ctrlKappa Y η N : ℝ) + 1) * Real.sqrt R)

/-- The hypotheses of Proposition 8.1, with `C₁`, `X₀` the constants of Section 2 and the parameters above
(`N = |𝒫|`): `Y ≥ max(X₀, 16)`; `0 < η ≤ 1/4`; `𝒫` a set of `N ≥ 1` primes in `(√Y, Y]`; `M ≥ 1` an integer with
`p − 1 ∣ M` for every `p ∈ 𝒫`; and
* (C1) `3κ + ω₀ ≤ ηN`;
* (C2) `10⁴C₁√Yλ² log(3D) ≤ η²N`, `18κ²λ ≤ Y` and `61κω₀λ ≤ Y`;
* (C3) `2κ ≤ R ≤ ηn'`, `4(3κ + ω₀)R ≤ 0.18n'` and `R² ≤ 5η²n'`;
* (C4) `log(40e²(κ+1)) + log D + (1/2) log R ≤ ((3/4)R − κ/2 − 1)(log(1/η) − log 3)`. -/
def CtrlHyp (C₁ X₀ Y η : ℝ) (P : Finset ℕ) (M R : ℕ) : Prop :=
  (max X₀ 16 ≤ Y ∧ 0 < η ∧ η ≤ 1 / 4 ∧ (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) ∧ 1 ≤ P.card ∧
    1 ≤ M ∧ ∀ p ∈ P, (p - 1) ∣ M) ∧
  (3 * (ctrlKappa Y η P.card : ℝ) + ctrlOmega0 Y M ≤ η * P.card) ∧
  (10 ^ 4 * C₁ * Real.sqrt Y * Real.log Y ^ 2 * Real.log (3 * ctrlD Y η P.card M) ≤ η ^ 2 * P.card ∧
    18 * (ctrlKappa Y η P.card : ℝ) ^ 2 * Real.log Y ≤ Y ∧
    61 * (ctrlKappa Y η P.card : ℝ) * ctrlOmega0 Y M * Real.log Y ≤ Y) ∧
  (2 * ctrlKappa Y η P.card ≤ R ∧ (R : ℝ) ≤ η * ctrlNPrime Y η P.card M ∧
    4 * (3 * (ctrlKappa Y η P.card : ℝ) + ctrlOmega0 Y M) * R ≤ 0.18 * ctrlNPrime Y η P.card M ∧
    (R : ℝ) ^ 2 ≤ 5 * η ^ 2 * ctrlNPrime Y η P.card M) ∧
  (Real.log (40 * Real.exp 2 * ((ctrlKappa Y η P.card : ℝ) + 1)) + Real.log (ctrlD Y η P.card M) +
      1 / 2 * Real.log R ≤
    (3 / 4 * R - (ctrlKappa Y η P.card : ℝ) / 2 - 1) * (Real.log (1 / η) - Real.log 3))

end GP2aLowerHalf
