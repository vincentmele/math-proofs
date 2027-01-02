import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases

/-! The statements of the Prove2Me mission: semantic controls.  Each theorem PROVES that a mutation of a mission statement (or an
instance of a bundle predicate) is FALSE: the hypothesis that the mutation drops is needed, and the predicate can fail.
Proofs of negations only; no mission statement is proved. -/

namespace P274B

open PomeranceWagstaff PomeranceWagstaffBases

lemma cp_2_2' : coprimePart 2 2 = 1 := by decide +kernel

lemma ell_2_1' : ell 2 1 = 1 := by
  unfold ell
  exact orderOf_eq_one_iff.mpr (by decide +kernel)

/-- FB1: `odd_classes_count` without the hypothesis `¬ Even (gcd r m)` is false: the class `0 mod 2` for `a = 2`
satisfies (i) and (ii), and contains no odd number at all. -/
theorem falsity_odd_without_parity :
    ¬ (∀ a r m : ℕ, 2 ≤ a → 0 < m → CondH a r m → CondG a r m →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n}.ncard : ℝ)) := by
  intro h
  have hH : CondH 2 0 2 := by
    unfold CondH
    rw [show Nat.gcd 0 2 = 2 by norm_num, cp_2_2', ell_2_1']
    norm_num
  have hG : CondG 2 0 2 := by
    unfold CondG
    rw [show Nat.gcd 0 2 = 2 by norm_num, cp_2_2']
    try norm_num
  obtain ⟨x₀, hx⟩ := h 2 0 2 le_rfl (by norm_num) hH hG (1 / 216) (by norm_num)
  have h1 := hx (max x₀ 1) (le_max_left _ _)
  have hempty : {n : ℕ | (n : ℝ) ≤ max x₀ 1 ∧ n ≡ 0 [MOD 2] ∧ Odd n ∧ IsPseudoprime 2 n} = ∅ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h2 hodd _
    have : n % 2 = 0 := h2
    rcases hodd with ⟨k, rfl⟩
    omega
  rw [hempty, Set.ncard_empty, Nat.cast_zero] at h1
  have hnn : (0 : ℝ) ≤ (max x₀ 1) ^ ((1 : ℝ) / 108 - 1 / 216) :=
    Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  exact absurd h1 (not_lt.mpr hnn)

/-- FB2: `CountForm` can be false: no base-`2` pseudoprime is `≡ 0 (mod 4)` (`4 ∣ n` and `2^n ≡ 2 (mod n)` give
`2^n ≡ 2 (mod 4)`, while `4 ∣ 2^n`), so the class `0 mod 4` has count `0`. -/
theorem falsity_countForm_2_0_4 : ¬ CountForm 2 0 4 := by
  intro h
  obtain ⟨x₀, hx⟩ := h (1 / 216) (by norm_num)
  have hx' := hx (max x₀ 1) (le_max_left _ _)
  have hempty : {n : ℕ | (n : ℝ) ≤ max x₀ 1 ∧ n ≡ 0 [MOD 4] ∧ IsPseudoprime 2 n} = ∅ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h4 hps
    obtain ⟨h1, -, hpow⟩ := hps
    have h4n : 4 ∣ n := Nat.modEq_zero_iff_dvd.mp h4
    have hmod : 2 ^ n ≡ 2 [MOD 4] := Nat.ModEq.of_dvd h4n hpow
    have hdvd : 4 ∣ 2 ^ n := by
      have : 2 ^ 2 ∣ 2 ^ n := Nat.pow_dvd_pow 2 h1
      simpa using this
    obtain ⟨c, hc⟩ := hdvd
    rw [hc] at hmod
    unfold Nat.ModEq at hmod
    omega
  rw [hempty, Set.ncard_empty, Nat.cast_zero] at hx'
  have hnn : (0 : ℝ) ≤ (max x₀ 1) ^ ((1 : ℝ) / 108 - 1 / 216) :=
    Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  exact absurd hx' (not_lt.mpr hnn)

/-- FB3: `residues_with_character` without the hypothesis `0 < q` is false: for `q = 0` (a multiple of `4a`), `a = 1`,
`α = 1`, (R1) and (R2) hold, but an admissible unit modulo `0` would be prime to `0`, hence `1`, and `1 ≢ 3 (mod 4)`. -/
theorem falsity_residues_q_zero :
    ¬ (∀ a q α : ℕ, 1 ≤ a → 4 * a ∣ q → Nat.Coprime α q → jacobiSym (a : ℤ) α = 1 →
      ((3 ∣ q → (α ≡ 1 [MOD 3] ↔ α ≡ 1 [MOD 4])) ∧
          (sqfPart a = 5 ∨ sqfPart a = 15 → (α ≡ 1 [MOD 5] ↔ α ≡ 1 [MOD 4]))) →
        ∃ u : Fin (if α ≡ 1 [MOD 4] then 2 else 3) → ℕ,
          (∀ i, IsAdmissible q (u i) ∧ jacobiSym (a : ℤ) (u i) = 1) ∧ ∏ i, u i ≡ α [MOD q]) := by
  intro h
  have hs : sqfPart 1 = 1 := by simp [sqfPart]
  obtain ⟨u, hu, -⟩ := h 1 0 1 le_rfl (dvd_zero _) (by norm_num) (jacobiSym.one_right _)
    ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  have hk : (if (1 : ℕ) ≡ 1 [MOD 4] then 2 else 3) = 2 := if_pos rfl
  obtain ⟨⟨hcop, h3, -⟩, -⟩ := hu ⟨0, by rw [hk]; norm_num⟩
  rw [Nat.coprime_zero_right] at hcop
  omega

end P274B
