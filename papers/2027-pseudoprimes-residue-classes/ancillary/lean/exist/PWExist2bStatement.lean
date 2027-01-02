/-
  Stage 2b of the existence chain (1 Jan 2027), standalone statement file: imports only Mathlib.

  Source: the paper, Proposition 7.4 ("seeds for every
  modulus", label `prop:seedsstar`): the extension of the Proposition 4.1 of [Mel] (paper 242) from odd squarefree `m`
  to every positive integer `m`, with `e_m := gcd(m, 2)`.  `eM`, `Seeds74` and `Prop74` are copied from `PWExistStatement.lean`
  (stage 1): names and bodies verbatim, the docstring of `Prop74` updated (fidelity review, C2); `Prop74Even` is new (the part with `m` even, the content of
  stage 2b).  Nothing here is proved; the proofs are in `PWExist2bProp74.lean`, which repeats this file after its import
  lines, byte for byte (`check-copy-2b.sh`).
-/
import Mathlib

namespace PW

/-! ### Proposition 7.4 of the paper -/

/-- The paper, Proposition 7.4: `e_m := gcd(m, 2)`. -/
def eM (m : ℕ) : ℕ := Nat.gcd m 2

/-- The paper, Proposition 7.4 ("seeds for every modulus"), the set counted: the squarefree `Π ≤ x`, prime to
`2 m q₀`, with `ω(Π) ≡ 2 (mod ℓ₀)`, such that every prime `p ∣ Π` satisfies `p ≡ a₀ (mod q₀)` and
`(p - 1)/e_m ∣ m Π - 1`.  (`ω` is `Finset.card` of `primeFactors`; the quotient `(p - 1)/e_m` is taken in `ℤ`,
and is exact for odd `p`.) -/
def Seeds74 (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (x : ℝ) : Set ℕ :=
  {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m * q₀) ∧
    N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
    ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) / (eM m : ℤ) ∣ (m : ℤ) * N - 1}

/-- The paper, Proposition 7.4 for every positive `m` (as in stage 1, where it was stated and not proved): "Let `m` be a
positive integer and `e_m := gcd(m, 2)`.  Let `q₀` be a positive even integer, `a₀` an integer prime to `q₀` with
`(a₀ - 1, q₀) = 2`, and `ℓ₀` a positive integer.  For every `ε > 0` and every `x ≥ x₀(ε, m, q₀, a₀, ℓ₀)` there are more
than `x^{1/108-ε}` squarefree `Π ≤ x`, prime to `2 m q₀`, with `ω(Π) ≡ 2 (mod ℓ₀)`, such that every prime `p ∣ Π`
satisfies `p ≡ a₀ (mod q₀)` and `(p - 1)/e_m ∣ m Π - 1`." -/
def Prop74 : Prop :=
  ∀ (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ), 0 < m → 0 < q₀ → Even q₀ → Int.gcd a₀ q₀ = 1 →
    Int.gcd (a₀ - 1) q₀ = 2 → 0 < ℓ₀ →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ((Seeds74 m q₀ a₀ ℓ₀ x).ncard : ℝ)

/-- The part of `Prop74` with `m` even (so `e_m = 2`): the new content of stage 2b.  (The part with `m` odd is
`Prop74Odd` of stage 1.) -/
def Prop74Even : Prop :=
  ∀ (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ), 0 < m → Even m → 0 < q₀ → Even q₀ → Int.gcd a₀ q₀ = 1 →
    Int.gcd (a₀ - 1) q₀ = 2 → 0 < ℓ₀ →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ((Seeds74 m q₀ a₀ ℓ₀ x).ncard : ℝ)

/-! ### Controls (the definitions are not vacuous, and the even-`m` reading is the right one) -/

/-- Positive control: `N = 3` is a seed for `m = 2`, `q₀ = 2`, `a₀ = 3`, `ℓ₀ = 1`, `x = 3`
(`ω(3) = 1 ≡ 2 mod 1`, `3 ≡ 3 mod 2`, `(3 - 1)/2 = 1 ∣ 2·3 - 1`), so `Seeds74` is not empty for an even `m`. -/
def Control_seed_3 : Prop := 3 ∈ Seeds74 2 2 3 1 3

/-- Must-fail control: `N = 2` is not a seed (it is not prime to `2 m q₀`). -/
def Control_not_seed_2 : Prop := 2 ∉ Seeds74 2 2 3 1 2

/-- Must-fail control, the reason for `e_m`: for even `m` the condition `p - 1 ∣ m N - 1` of the odd case cannot hold
(`m N - 1` is odd, `p - 1` even): `3 - 1 ∤ 2·3 - 1`. -/
def Control_even_obstruction : Prop := ¬ (((3 : ℤ) - 1) ∣ (2 : ℤ) * 3 - 1)

/-- The hypotheses of `Prop74` are satisfiable with `m` even: `m = 2`, `q₀ = 2`, `a₀ = 3`, `ℓ₀ = 1`. -/
def Control_hyp_even : Prop :=
  0 < 2 ∧ Even 2 ∧ 0 < 2 ∧ Even 2 ∧ Int.gcd (3 : ℤ) 2 = 1 ∧ Int.gcd ((3 : ℤ) - 1) 2 = 2 ∧ 0 < 1

end PW
