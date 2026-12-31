/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246j_lastprime_minus`, Prove2Me theorem a6fbbe2b-b803-5905-ad05-20eff1f2aaf4
  https://prove2.me/theorems/a6fbbe2b-b803-5905-ad05-20eff1f2aaf4
Submission abb81cfc-857d-4dc5-a112-91d11bf83ac6 by vincentmele,
  submitted 2026-12-30 18:18 UTC, accepted 2026-12-30 18:26 UTC.
Statement by vincentmele, published 2026-12-30 18:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_lastprime_minus`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_5_split_minus

namespace SQ1Last

private lemma growth (η₀ : ℝ) (hη : 0 < η₀) (B : ℝ) :
    ∃ x₁ : ℝ, 1 < x₁ ∧ ∀ x : ℝ, x₁ ≤ x → B ≤ η₀ * x / Real.log x ^ ((3 : ℝ) / 2) := by
  set B' : ℝ := max B 1 with hB'
  have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max 2 ((8 * B' / η₀) ^ ((8 : ℝ) / 5) + 1), by
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hxbig : (8 * B' / η₀) ^ ((8 : ℝ) / 5) ≤ x := by
    have := le_trans (le_max_right _ _) hx
    linarith
  -- log x ≤ 4 x^{1/4}
  have h1 : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
    have := Real.log_le_rpow_div hxpos.le (show (0 : ℝ) < 1 / 4 by norm_num)
    have e : x ^ ((1 : ℝ) / 4) / (1 / 4) = 4 * x ^ ((1 : ℝ) / 4) := by field_simp
    linarith
  have h2 : Real.log x ^ ((3 : ℝ) / 2) ≤ 8 * x ^ ((3 : ℝ) / 8) := by
    calc Real.log x ^ ((3 : ℝ) / 2) ≤ (4 * x ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hlogpos.le h1 (by norm_num)
      _ = 4 ^ ((3 : ℝ) / 2) * (x ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = 8 * x ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_mul hxpos.le]
          have e1 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [e1]; norm_num
  have hxr : x ^ ((3 : ℝ) / 8) * x ^ ((5 : ℝ) / 8) = x := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hx58 : (8 * B' / η₀) ≤ x ^ ((5 : ℝ) / 8) := by
    have : ((8 * B' / η₀) ^ ((8 : ℝ) / 5)) ^ ((5 : ℝ) / 8) ≤ x ^ ((5 : ℝ) / 8) :=
      Real.rpow_le_rpow (by positivity) hxbig (by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (8 : ℝ) / 5 * (5 / 8) = 1 by norm_num, Real.rpow_one] at this
  have hpos38 : 0 < x ^ ((3 : ℝ) / 8) := by positivity
  have hden : 0 < Real.log x ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlogpos _
  rw [le_div_iff₀ hden]
  calc B * Real.log x ^ ((3 : ℝ) / 2) ≤ B' * (8 * x ^ ((3 : ℝ) / 8)) := by
        apply mul_le_mul (le_max_left _ _) h2 hden.le hB'pos.le
    _ = (8 * B' / η₀) * x ^ ((3 : ℝ) / 8) * η₀ := by field_simp
    _ ≤ x ^ ((5 : ℝ) / 8) * x ^ ((3 : ℝ) / 8) * η₀ := by
        apply mul_le_mul_of_nonneg_right _ hη.le
        exact mul_le_mul_of_nonneg_right hx58 hpos38.le
    _ = η₀ * x := by rw [mul_comm (x ^ ((5 : ℝ) / 8)), hxr]; ring

private theorem lastprime_minus (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) (c : ℕ) (hcW : Nat.Coprime c W) (hc4 : c % 4 = 1)
    (hcc : Nat.Coprime ((c + 1) / 2) (W / 2)) (hj : jacobiSym v ((c + 1) / 2) = 1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ c [MOD W] ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → jacobiSym v ℓ = 1 := by
  obtain ⟨η₀, x₀, hη, H⟩ := LarsenShiftedCarmichael.lemma_9_5_split_minus v hv hv1 W hW hWv
  have H' := H c hcW hc4 hcc hj
  obtain ⟨x₁, hx₁1, hx₁⟩ := growth η₀ hη ((N : ℝ) + 2)
  set x : ℝ := max x₀ x₁ with hxdef
  have hcount := H' x (le_max_left _ _)
  have hbig := hx₁ x (le_max_right _ _)
  by_contra hcon
  have hsub : {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → jacobiSym v ℓ = 1} ⊆ ((Finset.range (N + 1) : Finset ℕ) : Set ℕ) := by
    intro p hp
    simp only [Set.mem_setOf_eq] at hp
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hcon ⟨p, hp.1, by omega, hp.2.2.1, hp.2.2.2⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_range] at hle
  have : ((Set.ncard {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → jacobiSym v ℓ = 1} : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    exact_mod_cast hle
  linarith

end SQ1Last

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_lastprime_minus (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) (c : ℕ) (hcW : Nat.Coprime c W) (hc4 : c % 4 = 1)
    (hcc : Nat.Coprime ((c + 1) / 2) (W / 2)) (hj : jacobiSym v ((c + 1) / 2) = 1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ c [MOD W] ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → jacobiSym v ℓ = 1 :=
  SQ1Last.lastprime_minus v hv hv1 W hW hWv c hcW hc4 hcc hj N
