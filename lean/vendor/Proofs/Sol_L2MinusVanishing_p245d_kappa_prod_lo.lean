/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245d_kappa_prod_lo`, Prove2Me theorem 3bb77d2c-6779-531d-a154-fa63a32d41b6
  https://prove2.me/theorems/3bb77d2c-6779-531d-a154-fa63a32d41b6
Submission 7fc6c604-7d20-4082-900b-6b0aa41197dd by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:56 UTC.
Statement by vincentmele, published 2026-12-27 01:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245d_kappa_prod_lo`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245DKlo

/-- The factors of the product defining `κ₀`. -/
private noncomputable def Fk (ℓ : ℕ) : ℝ :=
  if ℓ.Prime ∧ 5 ≤ ℓ then (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 else 1

/-! ### Exact finite products -/

/-- The primes below `91`; every composite below `91 ^ 2 = 8281` has a prime factor in this list. -/
private def PL : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def Qb (n : ℕ) : Bool := PL.all (fun d => n ≤ d || n % d != 0)

private def PN (L : ℕ) : ℕ := ∏ ℓ ∈ Finset.range L, if 5 ≤ ℓ ∧ Qb ℓ = true then ℓ ^ 2 * (ℓ - 3) else 1
private def PD (L : ℕ) : ℕ := ∏ ℓ ∈ Finset.range L, if 5 ≤ ℓ ∧ Qb ℓ = true then (ℓ - 1) ^ 3 else 1

private lemma PL_ge : ∀ d ∈ PL, 2 ≤ d := by decide +kernel

private lemma PL_primes : ∀ d, d < 91 → d.Prime → d ∈ PL := by decide +kernel

private lemma Qb_iff (n : ℕ) (hn : 2 ≤ n) (hn2 : n < 8281) : Qb n = true ↔ n.Prime := by
  have hQ : Qb n = true ↔ ∀ d ∈ PL, d < n → n % d ≠ 0 := by
    simp only [Qb, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    constructor
    · intro h d hd hlt
      rcases h d hd with h | h
      · omega
      · exact h
    · intro h d hd
      by_cases h3 : n ≤ d
      · exact Or.inl h3
      · exact Or.inr (h d hd (by omega))
  rw [hQ]
  constructor
  · intro h
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hd91 : n.minFac < 91 := by nlinarith
    have hdp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hdn : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).1 hnp
    exact h _ (PL_primes _ hd91 hdp) hdn (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp d hd hlt hmod
    have h2 := PL_ge d hd
    have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod)
    omega

private lemma prodF_eq (L : ℕ) (hL : L ≤ 8281) : ∏ ℓ ∈ Finset.range L, Fk ℓ = (PN L : ℝ) / (PD L : ℝ) := by
  unfold PN PD
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro ℓ hℓ
  rw [Finset.mem_range] at hℓ
  have hiff : (ℓ.Prime ∧ 5 ≤ ℓ) ↔ (5 ≤ ℓ ∧ Qb ℓ = true) := by
    constructor
    · rintro ⟨hp, h5⟩; exact ⟨h5, (Qb_iff ℓ (by omega) (by omega)).2 hp⟩
    · rintro ⟨h5, hq⟩; exact ⟨(Qb_iff ℓ (by omega) (by omega)).1 hq, h5⟩
  unfold Fk
  by_cases h : ℓ.Prime ∧ 5 ≤ ℓ
  · rw [if_pos h, if_pos (hiff.1 h), if_pos (hiff.1 h)]
    have h5 : 5 ≤ ℓ := h.2
    push_cast [Nat.cast_sub (by omega : 3 ≤ ℓ), Nat.cast_sub (by omega : 1 ≤ ℓ)]
    ring
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h')), if_neg (fun h' => h (hiff.2 h'))]
    norm_num

private lemma PD_pos (L : ℕ) : 0 < PD L := by
  unfold PD
  apply Finset.prod_pos
  intro ℓ _
  split_ifs with h
  · exact pow_pos (by omega) 3
  · exact one_pos

set_option maxRecDepth 100000 in
private lemma num_lo : PN 8192 * 10000 > 6351 * PD 8192 := by decide +kernel

private lemma lo_prod : (6351 / 10000 : ℝ) < ∏ ℓ ∈ Finset.range 8192, Fk ℓ := by
  rw [prodF_eq 8192 (by norm_num), lt_div_iff₀ (by exact_mod_cast PD_pos 8192)]
  have h := num_lo
  generalize PN 8192 = a at h ⊢
  generalize PD 8192 = b at h ⊢
  have : (6351 : ℝ) * b < a * 10000 := by exact_mod_cast h
  linarith

end P245DKlo

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245d_kappa_prod_lo : (6351 / 10000 : ℝ) < ∏ ℓ ∈ Finset.range 8192, (if ℓ.Prime ∧ 5 ≤ ℓ then (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 else 1) :=
  P245DKlo.lo_prod
