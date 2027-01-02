/-
  Stage 2b of the existence chain (1 Jan 2027), standalone statement file: imports only Mathlib.

  Source: the paper, Lemma 7.8 (label `lem:18star`, "multipliers
  with a character"): for `4 ∣ q`, a real character `χ` modulo `q`, a reduced class `α` modulo `q` and a positive integer
  `G`, (R★) holds if and only if there is a squarefree odd `P`, prime to `q`, with at least two prime factors, all `≡ 3
  (mod 4)`, none dividing `G`, with `χ(r) = 1` for every prime `r ∣ P`, such that `λ(P)/2` is odd and prime to `q` and to
  `G P`, `α⁻¹ P ≡ 1 (mod q)`, and `G P` is a square modulo `λ(P)/2`.  `carmichaelLambda` is copied verbatim from
  `PWExistStatement.lean` (stage 1); `RStarChi` generalises `RStar` of stage 1 (which is the case `χ = 1`); the rest is new.
  Nothing here is proved; the proofs are in `PWExist2b78.lean`, which repeats this file after its import lines, byte for
  byte (`check-copy-2b.sh`).
-/
import Mathlib

namespace PW

/-- Carmichael's function `λ(n)` (the paper, Notation; the body of `carLam` of paper 242): the exponent of the
group `(ℤ/nℤ)^×`. -/
noncomputable def carmichaelLambda (n : ℕ) : ℕ :=
  Monoid.exponent (ZMod n)ˣ

/-- The hypothesis (R★) of the paper, Lemma 7.8: "there are `k ≥ 2` and units `a₁, …, a_k` modulo `q` with `aᵢ ≡ 3 (mod 4)`,
`aᵢ ≢ 1` modulo every odd prime of `q`, `χ(aᵢ) = 1` and `a₁ ⋯ a_k ≡ α (mod q)`."  (`χ(a) = 1` is read for the residue class
of the integer `a` in `ZMod q`.) -/
def RStarChi (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) : Prop :=
  ∃ (k : ℕ) (u : Fin k → ℤ), 2 ≤ k ∧
    (∀ i, Int.gcd (u i) q = 1 ∧ u i ≡ 3 [ZMOD 4] ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (u i ≡ 1 [ZMOD ℓ])) ∧ χ ((u i : ℤ) : ZMod q) = 1) ∧
    ∏ i, u i ≡ α [ZMOD q]

/-- The conclusion of the paper, Lemma 7.8, for one `P`: squarefree, odd, prime to `q`, at least two prime factors, all `≡ 3 (mod 4)`,
none dividing `G`, with `χ(r) = 1` for every prime `r ∣ P`; `λ(P)/2` odd and prime to `q` and to `G P`;
`α⁻¹ P = 1` in `ZMod q`; and `G P` a square modulo `λ(P)/2`. -/
def Lemma78Concl (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) (G P : ℕ) : Prop :=
  Squarefree P ∧ Odd P ∧ Nat.Coprime P q ∧ 2 ≤ P.primeFactors.card ∧
    (∀ p ∈ P.primeFactors, p % 4 = 3 ∧ ¬ p ∣ G ∧ χ ((p : ℕ) : ZMod q) = 1) ∧
    Odd (carmichaelLambda P / 2) ∧ Nat.Coprime (carmichaelLambda P / 2) q ∧
    Nat.Coprime (carmichaelLambda P / 2) (G * P) ∧
    (α : ZMod q)⁻¹ * (P : ZMod q) = 1 ∧ IsSquare (((G * P : ℕ) : ZMod (carmichaelLambda P / 2)))

/-- The paper, Lemma 7.8 (both directions): "Let `q` be a positive integer with `4 ∣ q`, `χ` a real character modulo `q`, `α` a
reduced class modulo `q` and `G` a positive integer.  Suppose (R★).  Then there is a squarefree odd `P`, … [`Lemma78Concl`].
Conversely, the existence of such a `P` implies (R★)."  (`χ` real is `χ ^ 2 = 1`; the proof of the forward direction does
not use it.) -/
def Lemma78 : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ) (G : ℕ), 0 < q → 4 ∣ q → χ ^ 2 = 1 → Int.gcd α q = 1 → 0 < G →
    (RStarChi q χ α ↔ ∃ P : ℕ, Lemma78Concl q χ α G P)

/-! ### Controls -/

/-- The quadratic character `χ₋₄` modulo 4, as a Dirichlet character with values in `ℂ`. -/
noncomputable def chi4C : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Positive control: (R★) holds for `q = 12`, the trivial character and `α = 1` (`k = 2`, `a₁ = a₂ = 11`). -/
def Control_RStarChi_12 : Prop := RStarChi 12 1 1

/-- Must-fail control, the character matters: (R★) fails for `q = 4`, `χ = χ₋₄` and every `α`, because the units `≡ 3 (mod 4)`
have `χ₋₄ = -1`. -/
def Control_not_RStarChi_chi4 : Prop := ∀ α : ℤ, ¬ RStarChi 4 chi4C α

/-- `chi4C` is a real character (`χ ^ 2 = 1`), so the hypothesis `χ ^ 2 = 1` of `Lemma78` is satisfiable with a
non-trivial `χ`. -/
def Control_chi4_real : Prop := chi4C ^ 2 = 1 ∧ chi4C ≠ 1

end PW
