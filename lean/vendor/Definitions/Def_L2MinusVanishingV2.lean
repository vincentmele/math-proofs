/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `L2MinusVanishingV2`, Prove2Me definition 7810952e-6ed0-535b-9345-902c3d73b306
  https://prove2.me/api/v1/definitions/7810952e-6ed0-535b-9345-902c3d73b306
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-27 02:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-27 02:44 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

/-!
# How often `L₂⁻(n)` vanishes: the notation added in version 2 of the manuscript

An extension of the definition `L2MinusVanishing` of the mission (the notation of version 1 of the
manuscript "Odd composites without quadratic Frobenius liars of Jacobi symbol −1", preprint, version of
26 December 2026), which is imported unchanged. It adds, verbatim, the notation of Sections 4–6 of version 2
of the manuscript (preprint, version of 26 December 2026, second version). No name of `L2MinusVanishing` is redefined.
-/

namespace L2MinusVanishing

/-! ## Notation of Sections 4–6 (version 2 of the manuscript) -/

/-- The primes `ℓ` with `5 ≤ ℓ ≤ y`, as a finite set (the manuscript's `[5, y]` read as a set of primes). -/
noncomputable def primesIcc5 (y : ℝ) : Finset ℕ := (Finset.Icc 5 ⌊y⌋₊).filter Nat.Prime

/-- `V_R = ∏_{ℓ ∈ R} (1 - 2 / (ℓ - 1))` for a finite set `R` of primes `ℓ ≥ 5` (`V_∅ = 1`). -/
noncomputable def VR (R : Finset ℕ) : ℝ := ∏ ℓ ∈ R, (1 - 2 / ((ℓ : ℝ) - 1))

/-- `ϱ(R) = ∏_{ℓ ∈ R} 1/ℓ · ∏_{ℓ ∈ [5, Y] \ R} (1 - 1/ℓ)`: the probability of `R` for the random subset of the primes
in `[5, Y]` that contains each `ℓ` independently with probability `1/ℓ`. -/
noncomputable def rhoR (Y : ℝ) (R : Finset ℕ) : ℝ :=
  (∏ ℓ ∈ R, (1 / (ℓ : ℝ))) * ∏ ℓ ∈ primesIcc5 Y \ R, (1 - 1 / (ℓ : ℝ))

open Classical in
/-- `S_R(t)`: the number of primes `p ≤ t` with `p ≡ 3 (mod 4)` and `ℓ ∤ p ^ 2 - 1` for every `ℓ ∈ R`. -/
noncomputable def SR (t : ℝ) (R : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ ∀ ℓ ∈ R, ¬ ℓ ∣ p ^ 2 - 1).card

/-- `⟨𝒫⟩`: the positive integers all of whose prime factors lie in `𝒫` (it contains `1`). -/
def genBy (P : Set ℕ) : Set ℕ := {m | 0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ P}

/-- `P⁺(d)`: the largest prime factor of `d`, with `P⁺(1) = 1` (and the value `1` at `d = 0`, never used). -/
def Pplus (d : ℕ) : ℕ := max 1 (d.primeFactors.sup id)

/-- `Q_w = [5, w]`: the primes `ℓ` with `5 ≤ ℓ ≤ w`. -/
noncomputable def Qw (w : ℝ) : Finset ℕ := primesIcc5 w

/-- `P_w = ∏_{ℓ ∈ Q_w} ℓ`. -/
noncomputable def Pw (w : ℝ) : ℕ := ∏ ℓ ∈ Qw w, ℓ

/-- `M = 24 P_w`. -/
noncomputable def Mw (w : ℝ) : ℕ := 24 * Pw w

/-- `q`: the least prime `q ≡ 21 (mod 40)` with `q > w` (the set is non-empty by Dirichlet's theorem, so `sInf` is its
least element). -/
noncomputable def qw (w : ℝ) : ℕ := sInf {p : ℕ | p.Prime ∧ p % 40 = 21 ∧ w < (p : ℝ)}

/-- `𝒫_w`: the primes `p ∤ M`, `p ≠ q`, with `p ≡ 1 (mod 4)` or `p ≡ ±1 (mod ℓ)` for some `ℓ ∈ Q_w`. -/
def PwSet (w : ℝ) : Set ℕ :=
  {p | p.Prime ∧ ¬ p ∣ Mw w ∧ p ≠ qw w ∧ (p % 4 = 1 ∨ ∃ ℓ ∈ Qw w, p % ℓ = 1 ∨ p % ℓ = ℓ - 1)}

/-- `𝔅_w`: the primes `p ∤ M` with `p ≡ 3 (mod 4)` and `ℓ ∤ p ^ 2 - 1` for every `ℓ ∈ Q_w`. -/
def Bw (w : ℝ) : Set ℕ := {p | p.Prime ∧ ¬ p ∣ Mw w ∧ p % 4 = 3 ∧ ∀ ℓ ∈ Qw w, ¬ ℓ ∣ p ^ 2 - 1}

/-- `c ≡ a (mod M)` for the class `a` with `a ≡ 13 (mod 24)` and `a ≡ -1 (mod ℓ)` for every `ℓ ∈ Q_w`, written through
the residues modulo `24` and modulo each `ℓ ∈ Q_w`, which determine `c` modulo `M`. -/
def InAw (w : ℝ) (c : ℕ) : Prop := c % 24 = 13 ∧ ∀ ℓ ∈ Qw w, c % ℓ = ℓ - 1

/-- `𝓛 = log log x`. -/
noncomputable def Lx (x : ℝ) : ℝ := Real.log (Real.log x)

/-- `y₁ = 𝓛 ^ 2`. -/
noncomputable def y1 (x : ℝ) : ℝ := Lx x ^ 2

/-- `t₀ = exp((log 𝓛) ^ 3)`. -/
noncomputable def t0 (x : ℝ) : ℝ := Real.exp (Real.log (Lx x) ^ 3)

/-- `T₁ = x ^ (1 / 𝓛 ^ 3)`. -/
noncomputable def T1 (x : ℝ) : ℝ := x ^ (1 / Lx x ^ 3)

/-- `R₀(n)`: the primes `ℓ ∈ [5, y₁]` that divide `n + 1`. -/
noncomputable def R0 (x : ℝ) (n : ℕ) : Finset ℕ := (primesIcc5 (y1 x)).filter fun ℓ : ℕ => ℓ ∣ n + 1

/-- `𝒮'(R)`: the primes `p` with `t₀ < p ≤ T₁`, `p ≡ 3 (mod 4)` and `ℓ ∤ p ^ 2 - 1` for every `ℓ ∈ R`. -/
def Sprime (x : ℝ) (R : Finset ℕ) : Set ℕ :=
  {p | p.Prime ∧ t0 x < p ∧ (p : ℝ) ≤ T1 x ∧ p % 4 = 3 ∧ ∀ ℓ ∈ R, ¬ ℓ ∣ p ^ 2 - 1}

end L2MinusVanishing
