/-
  Stage 2b of the existence chain (1 Jan 2027): PROOF of Proposition 7.4 of the paper for every positive `m`
  (`PW.prop74 : Prop74`), from paper 242's accepted Lean (mission `LarsenShiftedCarmichael`).

  * `m` even: `PW.Two.general` of `PWExist2bChain.lean` (copies of 242's `p246f_assemble`, `stage2`, `config`, `at_scale`,
    `count`, `general`, edited for even `m`, with the moduli of `PWExist2bModuli.lean`), at `a = b = 1`.
  * `m` odd: `PW.Odd.general` of `PWExist2bOdd.lean` (242's chain with `Squarefree m` deleted), as in stage 1.
  The statement body below (from `namespace PW`) is repeated verbatim from `PWExist2bStatement.lean`.
-/
import Mathlib
import PWExist2bChain
import PWExist2bOdd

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


namespace PW

open LarsenShiftedCarmichael

lemma eM_odd {m : ℕ} (hodd : Odd m) : eM m = 1 := by
  unfold eM
  rw [Nat.gcd_comm, Nat.gcd_rec]
  simp [Nat.odd_iff.mp hodd]

lemma eM_even {m : ℕ} (hev : Even m) : eM m = 2 := by
  unfold eM
  rw [Nat.gcd_eq_right (even_iff_two_dvd.mp hev)]

/-- Proposition 7.4 of the paper for an even `m` (stage 2b). -/
theorem prop74Even : Prop74Even := by
  intro m q₀ a₀ ℓ₀ hm hev hq₀ hq₀e ha₀ ha₀' hℓ₀ ε hε
  have hm₀z : (0 : ℤ) < m := by exact_mod_cast hm
  have hE : ¬ InE ((1 : ℤ) * (m : ℤ)) := by
    rintro ⟨s, _, hs | hs⟩
    · nlinarith [sq_nonneg s]
    · nlinarith [sq_nonneg s]
  obtain ⟨x₀, hx₀⟩ := PW.Two.general 1 1 m q₀ a₀ ℓ₀ (Or.inl rfl) odd_one hm hev rfl
    (Int.gcd_one_left _) hE hq₀ hq₀e ha₀ ha₀' hℓ₀ (fun h => absurd h (by norm_num)) ε hε
  refine ⟨x₀, fun x hx => ?_⟩
  have hset : (PW.Two.seedCountE 1 1 m q₀ a₀ ℓ₀ x) = (Seeds74 m q₀ a₀ ℓ₀ x).ncard := by
    unfold PW.Two.seedCountE Seeds74
    congr 1
    ext N
    simp [eM_even hev]
  have := hx₀ x hx
  rwa [hset] at this

/-- Proposition 7.4 of the paper for an odd `m`, squarefree or not (as in stage 1). -/
theorem prop74Odd' : ∀ (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ), 0 < m → Odd m → 0 < q₀ → Even q₀ → Int.gcd a₀ q₀ = 1 →
    Int.gcd (a₀ - 1) q₀ = 2 → 0 < ℓ₀ →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ((Seeds74 m q₀ a₀ ℓ₀ x).ncard : ℝ) := by
  intro m q₀ a₀ ℓ₀ hm hodd hq₀ hq₀e ha₀ ha₀' hℓ₀ ε hε
  have hm₀z : (0 : ℤ) < m := by exact_mod_cast hm
  have hE : ¬ InE ((1 : ℤ) * (m : ℤ)) := by
    rintro ⟨s, _, hs | hs⟩
    · nlinarith [sq_nonneg s]
    · nlinarith [sq_nonneg s]
  obtain ⟨x₀, hx₀⟩ := PW.Odd.general 1 1 m q₀ a₀ ℓ₀ (Or.inl rfl) odd_one hm hodd
    (Int.gcd_one_left _) hE hq₀ hq₀e ha₀ ha₀' hℓ₀ (fun h => absurd h (by norm_num)) ε hε
  refine ⟨x₀, fun x hx => ?_⟩
  have hset : (seedCount 1 1 m q₀ a₀ ℓ₀ x) = (Seeds74 m q₀ a₀ ℓ₀ x).ncard := by
    unfold seedCount Seeds74
    congr 1
    ext N
    simp [eM_odd hodd]
  have := hx₀ x hx
  rwa [hset] at this

/-- **Proposition 7.4 of the paper, every positive `m`.** -/
theorem prop74 : Prop74 := by
  intro m q₀ a₀ ℓ₀ hm hq₀ hq₀e ha₀ ha₀' hℓ₀ ε hε
  rcases Nat.even_or_odd m with hev | hodd
  · exact prop74Even m q₀ a₀ ℓ₀ hm hev hq₀ hq₀e ha₀ ha₀' hℓ₀ ε hε
  · exact prop74Odd' m q₀ a₀ ℓ₀ hm hodd hq₀ hq₀e ha₀ ha₀' hℓ₀ ε hε

/-! ### The controls -/

theorem control_seed_3 : Control_seed_3 := by
  unfold Control_seed_3 Seeds74 eM
  have hpf : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors Nat.prime_three
  refine ⟨Nat.prime_three.squarefree, by norm_num, by norm_num, Nat.modEq_one, ?_⟩
  intro p hp
  rw [hpf, Finset.mem_singleton] at hp
  subst hp
  refine ⟨by decide, ?_⟩
  norm_num [Nat.gcd]

theorem control_not_seed_2 : Control_not_seed_2 := by
  unfold Control_not_seed_2 Seeds74
  intro h
  have := h.2.2.1
  revert this
  decide

theorem control_even_obstruction : Control_even_obstruction := by
  unfold Control_even_obstruction
  decide

theorem control_hyp_even : Control_hyp_even := by
  unfold Control_hyp_even
  refine ⟨by norm_num, by decide, by norm_num, by decide, by decide, by decide, by norm_num⟩

end PW

#print axioms PW.prop74
#print axioms PW.prop74Even
#print axioms PW.control_seed_3
#print axioms PW.control_not_seed_2
#print axioms PW.control_even_obstruction
#print axioms PW.control_hyp_even
