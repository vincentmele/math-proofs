/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `GP2aLowerHalf`, Prove2Me definition 88c32277-b81e-5df6-9c80-cb0f8044dafb
  https://prove2.me/api/v1/definitions/88c32277-b81e-5df6-9c80-cb0f8044dafb
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-26 21:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-26 21:03 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega

/-!
# Carmichael numbers with `(log x)^ν` prime factors, `1/2 < ν < 1`: definitions

Definitions for the mission on V. Mele, *Carmichael numbers with `(log x)^ν` prime factors, under the generalised
Riemann hypothesis and a hypothesis on powersmooth shifted primes* (preprint, version of 26 December 2026):
`P*(n)` and `Π*(x, y)` (Section 1.2, after Pollack, arXiv:2606.19132v1, p. 3), Pollack's Hypothesis U (Section 1.2),
`L_y` (Section 1.2), the supply `𝒮(Y, y)` and `VS(B)` (Definition 1.1), `ν_k(x)` and `C_k(x)` (Section 1.3), and the
parameters and admissibility conditions (U1)–(U6) of Definitions 6.1 and 6.2.

This file imports the platform bundles `ABCarmichael` (`GRHStatement`, `IsABCarmichael`, `exceptionalChars`, ...)
and `ABCarmichaelOmega` (`exactOmegaSet`, `subsetProductSizeProb`, `poolWeight`, `phase`) and redefines none of
them. The set `𝒩_R(Y)` of Section 1.3 is `ABCarmichaelOmega.exactOmegaSet 1 1 1 1 1 Y R` (the source says it is the
set `𝒩_R(Y; 1, 1, 1, 1, 1)` of the author's earlier paper, Definition 1.3).

Conventions where Lean must say more than the source:
* `HypothesisU` writes Pollack's `Π*(x, y) = π(x) exp(−(1 + o(1)) u log u)` (as `x`, `y`, `u → ∞` with
  `y ≥ (log x)^{1+ε}`) in the two-sided form: for every `δ > 0`, once `x, y, u ≥ M`,
  `π(x) e^{−(1+δ) u log u} ≤ Π*(x, y) ≤ π(x) e^{−(1−δ) u log u}`. The two are equivalent (for `u > 1`, `u log u > 0`);
  the two-sided form does not take the logarithm of `Π*(x, y)`, which could be `0`.
* `π(t)` for real `t` is `Nat.primeCounting ⌊t⌋₊`; `x ^ s` for real `s` is `Real.rpow`.
* `C_k(x)` counts Carmichael numbers in Korselt's form (`carmichaelCount`), as the platform's statements of the
  author's earlier paper do.
* `n' = N − 3κ` is a natural-number subtraction; it is exact on admissible scales, where (U2) gives `3κ ≤ ηN ≤ N`.
* `K = 15Y/(η²Nλ)`: the source takes `N ≥ 1` (a scale with `N = 0` is not admissible); at `N = 0` Lean's division
  gives `K = 0`, a value no statement uses.
* The constants `C₁`, `X₀` of Section 2 (Lemmas 2.1 and 2.2) are parameters of `Admissible`.
-/

namespace GP2aLowerHalf

/-- `P*(n)`: the largest prime power dividing `n`, with `P*(1) = 1` (Pollack, p. 3). For `n ≥ 2` it is the largest
`p ^ v_p(n)` over the primes `p ∣ n` (every prime power dividing `n` divides one of these). The outer `max 1` gives
`P*(1) = 1`; it also gives `P*(0) = 1`, a value never used (`P*` is applied to `p − 1` with `p` prime). -/
def primePowerPart (n : ℕ) : ℕ :=
  max 1 (n.primeFactors.sup fun p => p ^ n.factorization p)

/-- `Π*(x, y) = #{p ≤ x : P*(p − 1) ≤ y}` (Pollack, p. 3): the number of primes `p ≤ x` for which `p − 1` is
`y`-powersmooth. -/
noncomputable def PiStar (x y : ℝ) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ (primePowerPart (p - 1) : ℝ) ≤ y}.ncard

/-- **Pollack's Hypothesis U** (arXiv:2606.19132v1, p. 3): "Fix `ε > 0`. Whenever `x`, `y`, and `u := log x / log y`
tend to infinity with `y ≥ (log x)^{1+ε}`, we have `Π*(x, y) = π(x) exp(−(1 + o(1)) u log u)`." Written here as: for
every `ε > 0` and every `δ > 0` there is `M` such that for all real `x, y` with `x ≥ M`, `y ≥ M`, `u ≥ M` and
`y ≥ (log x)^{1+ε}`, `π(x) e^{−(1+δ) u log u} ≤ Π*(x, y) ≤ π(x) e^{−(1−δ) u log u}`. A conjecture; it is used only as
a hypothesis. -/
def HypothesisU : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ x y : ℝ, M ≤ x → M ≤ y →
    M ≤ Real.log x / Real.log y → Real.log x ^ (1 + ε) ≤ y →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) *
          Real.exp (-((1 + δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y))) ≤
        (PiStar x y : ℝ) ∧
      (PiStar x y : ℝ) ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) *
          Real.exp (-((1 - δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y)))

/-- `L_y = lcm{1, 2, …, ⌊y⌋}` for a real `y` (Mathlib's `Nat.lcmUpto`; it is `1` when `⌊y⌋ ≤ 1`). -/
noncomputable def lcmUpTo (y : ℝ) : ℕ :=
  Nat.lcmUpto ⌊y⌋₊

/-- The supply `𝒮(Y, y) = {p prime : √Y < p ≤ Y, p − 1 ∣ L_y}` (Definition 1.1). The range `p ≤ ⌊Y⌋₊` only makes
the set finite; the condition `p ≤ Y` is also written out. -/
noncomputable def supply (Y y : ℝ) : Finset ℕ :=
  (Finset.Iic ⌊Y⌋₊).filter fun p => p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ lcmUpTo y

/-- `VS(B)` (Definition 1.1): for every `c > 0` there is `Y(c)` such that `|𝒮(Y, (log Y)^B)| ≥ Y^{1 − 1/B − c}` for
every real `Y ≥ Y(c)`. The source defines it for real `B > 1`; the predicate is defined here for every real `B`, and
every statement that uses it assumes `B > 2`. -/
def VS (B : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Yc : ℝ, ∀ Y : ℝ, Yc ≤ Y →
    Y ^ (1 - 1 / B - c) ≤ ((supply Y (Real.log Y ^ B)).card : ℝ)

/-- `ν_k(x) = log k / log log x`, so that `k = (log x)^{ν_k(x)}` (Section 1.3; the source takes `k ≥ 1`, `x > e`). -/
noncomputable def nu (k : ℕ) (x : ℝ) : ℝ :=
  Real.log (k : ℝ) / Real.log (Real.log x)

/-- `C_k(x)`: the number of Carmichael numbers `n ≤ x` with exactly `k` prime factors. A Carmichael number is written
in Korselt's form: `ABCarmichael.IsABCarmichael 1 1 n` says that `n > 1` is squarefree and not prime and that
`p − 1 ∣ n − 1` for every prime `p ∣ n` (the clause `n ≠ 1` is then automatic); by Korselt's criterion these are
exactly the Carmichael numbers. `n.primeFactors.card` is `ω(n)`, which is `Ω(n)` for squarefree `n`. -/
noncomputable def carmichaelCount (k : ℕ) (x : ℝ) : ℝ :=
  ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x}.ncard : ℝ)

/-! ### The parameters at scale `Y` (Definition 6.1) and admissible scales (Definition 6.2)

Throughout Section 6 the data are reals `B > 2`, `τ > 0`, `0 < ε < 1/2`; `λ = log Y` is written `Real.log Y`. -/

/-- `γ = (1/2 − 1/B)/4`. -/
noncomputable def gammaB (B : ℝ) : ℝ :=
  (1 / 2 - 1 / B) / 4

/-- The smoothness `y = λ^B`, `λ = log Y`. -/
noncomputable def smoothY (B Y : ℝ) : ℝ :=
  Real.log Y ^ B

/-- The exceptional threshold `η = Y^{−γ}`. -/
noncomputable def etaY (B Y : ℝ) : ℝ :=
  Y ^ (-gammaB B)

/-- `R₋ = λ^{B − 1 + τ}`. -/
noncomputable def Rminus (B τ Y : ℝ) : ℝ :=
  Real.log Y ^ (B - 1 + τ)

/-- `R₊ = λ^{1/τ}`. -/
noncomputable def Rplus (τ Y : ℝ) : ℝ :=
  Real.log Y ^ (1 / τ)

/-- The supply at scale `Y`: `𝒫 = 𝒮(Y, y)`. -/
noncomputable def pool (B Y : ℝ) : Finset ℕ :=
  supply Y (smoothY B Y)

/-- `N = |𝒫|`. -/
noncomputable def Npool (B Y : ℝ) : ℕ :=
  (pool B Y).card

/-- The Korselt modulus `L = lcm{p − 1 : p ∈ 𝒫}` (`1` if `𝒫` is empty: `Finset.lcm` of the empty set is `1`). -/
noncomputable def Lpool (B Y : ℝ) : ℕ :=
  (pool B Y).lcm fun p => p - 1

/-- `K = 15Y/(η²Nλ)`. -/
noncomputable def Kexc (B Y : ℝ) : ℝ :=
  15 * Y / (etaY B Y ^ 2 * (Npool B Y : ℝ) * Real.log Y)

/-- `K⁺ = max(K, 1)`. -/
noncomputable def Kplus (B Y : ℝ) : ℝ :=
  max (Kexc B Y) 1

/-- The number of correction primes `κ = ⌈6 log(300K⁺)⌉` (a positive integer, as `K⁺ ≥ 1`). -/
noncomputable def kappa (B Y : ℝ) : ℕ :=
  ⌈6 * Real.log (300 * Kplus B Y)⌉₊

/-- `D = L·Y^κ`. -/
noncomputable def Dmod (B Y : ℝ) : ℝ :=
  (Lpool B Y : ℝ) * Y ^ kappa B Y

/-- `n' = N − 3κ` (natural-number subtraction; exact on admissible scales, see the module docstring). -/
noncomputable def nPrime (B Y : ℝ) : ℕ :=
  Npool B Y - 3 * kappa B Y

/-- `Y` is **admissible** for `B`, `τ`, `ε` (Definition 6.2), with `C₁`, `X₀` the constants of Section 2:
* (U1) `Y ≥ max(X₀, 16)`; `γλ ≥ 3`; and `2 ≤ y < √Y`;
* (U2) `N ≥ 1` and `3κ ≤ ηN`;
* (U3) `10⁴C₁√Y λ² log(3D) ≤ η²N`; and `18κ²λ ≤ Y`;
* (U4) `R₋ ≥ 2κ`; `R₊ ≤ ηn'`; `12κR₊ ≤ 0.18n'`; and `R₊² ≤ 5η²n'`;
* (U5) `log(40e²(κ+1)) + log D + (1/2) log R₊ ≤ ((3/4)R₋ − κ/2 − 1)(γλ − log 3)`;
* (U6) `n' ≥ R₊ Y^{1 − 1/B − ε/2}`; `8κ ≤ εR₋`; and `log(10D(κ+1)√R₊) ≤ (ε/8)R₋λ`. -/
def Admissible (C₁ X₀ B τ ε Y : ℝ) : Prop :=
  (max X₀ 16 ≤ Y ∧ 3 ≤ gammaB B * Real.log Y ∧ 2 ≤ smoothY B Y ∧ smoothY B Y < Real.sqrt Y) ∧
  (1 ≤ Npool B Y ∧ 3 * (kappa B Y : ℝ) ≤ etaY B Y * (Npool B Y : ℝ)) ∧
  (10 ^ 4 * C₁ * Real.sqrt Y * Real.log Y ^ 2 * Real.log (3 * Dmod B Y) ≤ etaY B Y ^ 2 * (Npool B Y : ℝ) ∧
    18 * (kappa B Y : ℝ) ^ 2 * Real.log Y ≤ Y) ∧
  (2 * (kappa B Y : ℝ) ≤ Rminus B τ Y ∧ Rplus τ Y ≤ etaY B Y * (nPrime B Y : ℝ) ∧
    12 * (kappa B Y : ℝ) * Rplus τ Y ≤ 0.18 * (nPrime B Y : ℝ) ∧
    Rplus τ Y ^ 2 ≤ 5 * etaY B Y ^ 2 * (nPrime B Y : ℝ)) ∧
  (Real.log (40 * Real.exp 2 * ((kappa B Y : ℝ) + 1)) + Real.log (Dmod B Y) + 1 / 2 * Real.log (Rplus τ Y) ≤
    (3 / 4 * Rminus B τ Y - (kappa B Y : ℝ) / 2 - 1) * (gammaB B * Real.log Y - Real.log 3)) ∧
  (Rplus τ Y * Y ^ (1 - 1 / B - ε / 2) ≤ (nPrime B Y : ℝ) ∧ 8 * (kappa B Y : ℝ) ≤ ε * Rminus B τ Y ∧
    Real.log (10 * Dmod B Y * ((kappa B Y : ℝ) + 1) * Real.sqrt (Rplus τ Y)) ≤
      ε / 8 * Rminus B τ Y * Real.log Y)

end GP2aLowerHalf
