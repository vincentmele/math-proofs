/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `CarmichaelShort`, Prove2Me definition d448085c-e996-57f1-a62d-d907ea126cf9
  https://prove2.me/api/v1/definitions/d448085c-e996-57f1-a62d-d907ea126cf9
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-22 21:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-22 21:21 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael

/-!
# Carmichael numbers in short intervals and in residue classes under GRH: definitions

Definitions for the mission on V. Mele, *Carmichael numbers in short intervals and in residue classes under GRH*
(manuscript, 2026, 23 pp.). GRH is mission 1's `ABCarmichael.GRHStatement` and a Carmichael number is the
platform's `IsCarmichael` (definition bundle `FCG_NumberTheory_Carmichael`); neither is redefined here.
-/

namespace CarmichaelShort

/-- `m₁ = smoothPart m y`: the largest divisor of `m` all of whose prime factors are at most `y`,
`∏_{p ∣ m, p ≤ y} p ^ (v_p(m))`. (`smoothPart 0 y = 1`.) -/
noncomputable def smoothPart (m : ℕ) (y : ℝ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y), p ^ m.factorization p

/-- `#{p prime : X/3 < p ≤ X, P⁺(p - 1) ≤ X^θ}`, with `P⁺(1) = 1` (for `p = 2` the condition is empty). -/
noncomputable def supplyOneCount (θ X : ℝ) : ℕ :=
  {p : ℕ | p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X ∧ ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ θ}.ncard

/-- The supply condition `S(θ)`: `supplyOneCount θ X ≥ X^{1 - o(1)}` as `X → ∞`, that is, for every `ε > 0` and all
large `X`, `supplyOneCount θ X ≥ X^{1 - ε}` (the same `∀ ε, ∀ᶠ` form as mission 1's `ABCarmichael.Supply`). -/
def SupplyOne (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in Filter.atTop, X ^ (1 - ε) ≤ (supplyOneCount θ X : ℝ)

/-- A primitive Dirichlet character of conductor at most `D`, given as a pair (modulus, character) whose modulus
is its conductor. The trivial character is the pair with modulus `1`. -/
def IsPrimCond (D : ℝ) (χ : Σ f : ℕ, DirichletCharacter ℂ f) : Prop :=
  1 ≤ χ.1 ∧ (χ.1 : ℝ) ≤ D ∧ χ.2.IsPrimitive

/-- `∑_{p ∈ P} χ(p) p^{iω}`. -/
noncomputable def cellSum (P : Finset ℕ) (χ : Σ f : ℕ, DirichletCharacter ℂ f) (ω : ℝ) : ℂ :=
  ∑ p ∈ P, χ.2 (p : ZMod χ.1) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))

/-- `𝓔_χ`: the `ω ∈ [-T, T]` for which the cell `(χ, ω)` is exceptional, `|∑_{p ∈ P} χ(p) p^{iω}| ≥ η |P|`. -/
def exceptionalSet (P : Finset ℕ) (T η : ℝ) (χ : Σ f : ℕ, DirichletCharacter ℂ f) : Set ℝ :=
  {ω | |ω| ≤ T ∧ η * (P.card : ℝ) ≤ ‖cellSum P χ ω‖}

/-- `𝓔'_χ`: `𝓔_χ` for a non-trivial `χ`; `{ω ∈ 𝓔_χ : |ω| ≥ 40}` for the trivial character (modulus `1`). -/
def exceptionalSet' (P : Finset ℕ) (T η : ℝ) (χ : Σ f : ℕ, DirichletCharacter ℂ f) : Set ℝ :=
  if χ.1 = 1 then {ω | ω ∈ exceptionalSet P T η χ ∧ 40 ≤ |ω|} else exceptionalSet P T η χ

/-- `‖t‖`, the distance from the real number `t` to the nearest integer. -/
noncomputable def distNearestInt (t : ℝ) : ℝ :=
  |t - round t|

end CarmichaelShort
