/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.compatible_subfamily_cubic`, Prove2Me theorem 2f27a1d8-92e6-5ebd-89a5-c9e050443a87
  https://prove2.me/theorems/2f27a1d8-92e6-5ebd-89a5-c9e050443a87
Submission cc0579f9-cdf2-49dc-abb2-7840252bc665 by vincentmele,
  submitted 2026-12-24 17:11 UTC, accepted 2026-12-24 17:12 UTC.
Statement by vincentmele, published 2026-12-24 16:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:12 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_compatible_subfamily_cubic`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_p210c_main
import Theorems.Thm_HigherCarmichael_p210c_lift
import Theorems.Thm_HigherCarmichael_p210c_roots
open Real Filter
open scoped Topology

private theorem cub_to_int {ℓ k p : ℕ} (hp1 : 1 ≤ p ^ 3) (h : ℓ ^ k ∣ p ^ 3 - 1) :
    (ℓ : ℤ) ^ k ∣ (p : ℤ) ^ 3 - 1 := by
  have := Int.natCast_dvd_natCast.mpr h
  push_cast [Nat.cast_sub hp1] at this
  exact this

private theorem cub_loc (p q : ℕ) (hp : p % 12 = 11) (hq : q % 12 = 11)
    (H : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ p ^ 3 - 1 → ℓ ∣ q ^ 3 - 1 → p % ℓ = q % ℓ) :
    p ≡ q [MOD Nat.gcd (p ^ 3 - 1) (q ^ 3 - 1)] := by
  have hp1 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hq1 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro ℓ k hℓ hk
  suffices h : (ℓ : ℤ) ^ k ∣ (q : ℤ) - p by
    exact Int.natCast_dvd.mp (by exact_mod_cast h : ((ℓ ^ k : ℕ) : ℤ) ∣ (q : ℤ) - p)
  have hkp : ℓ ^ k ∣ p ^ 3 - 1 := hk.trans (Nat.gcd_dvd_left _ _)
  have hkq : ℓ ^ k ∣ q ^ 3 - 1 := hk.trans (Nat.gcd_dvd_right _ _)
  by_cases hk0 : k = 0
  · simp [hk0]
  have hℓ2 := hℓ.two_le
  by_cases h2 : ℓ = 2
  · subst h2
    have hk1 : k ≤ 1 := by
      by_contra hcon
      have h4 : 2 ^ 2 ∣ p ^ 3 - 1 := (pow_dvd_pow 2 (by omega : 2 ≤ k)).trans hkp
      have hp4 : p ^ 3 % 4 = 3 := by
        have : p % 4 = 3 := by omega
        rw [Nat.pow_mod, this]
      obtain ⟨c, hc⟩ := h4
      generalize p ^ 3 = a at *
      omega
    interval_cases k
    · omega
    · norm_num
      omega
  by_cases h3 : ℓ = 3
  · subst h3
    exfalso
    have h3d : 3 ∣ p ^ 3 - 1 := (dvd_pow_self 3 hk0).trans hkp
    have hp3 : p ^ 3 % 3 = 2 := by
      have : p % 3 = 2 := by omega
      rw [Nat.pow_mod, this]
    generalize p ^ 3 = a at *
    omega
  · have h5 : 5 ≤ ℓ := by
      by_contra hcon
      have : ℓ = 4 := by omega
      subst this
      norm_num at hℓ
    have hdp : ℓ ∣ p ^ 3 - 1 := (dvd_pow_self ℓ hk0).trans hkp
    have hdq : ℓ ∣ q ^ 3 - 1 := (dvd_pow_self ℓ hk0).trans hkq
    have hpq : p ≡ q [MOD ℓ] := H ℓ hℓ h5 hdp hdq
    exact HigherCarmichael.p210c_lift ℓ k hℓ h3 p q (Nat.modEq_iff_dvd.mp hpq)
      (cub_to_int hp1 hkp) (cub_to_int hq1 hkq)

theorem _root_.P2MRelease.sol_HigherCarmichael_compatible_subfamily_cubic (r c : ℕ) (hr : r.Prime) (hcr : c < r) (hc3 : c ^ 3 % r = 1)
    (hc1 : c ≠ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ P₀ : Finset ℕ,
      (∀ p ∈ P₀, p.Prime ∧ (p : ℝ) ≤ x ∧ p % 12 = 11 ∧ p % r = c) →
      ∃ P₁ : Finset ℕ, P₁ ⊆ P₀ ∧ x ^ (-ε) * (P₀.card : ℝ) ≤ (P₁.card : ℝ) ∧
        ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD p ^ 3 - 1] := by
  obtain ⟨X₀, hX⟩ := HigherCarmichael.p210c_main ε hε
  refine ⟨max X₀ 1, fun x hx P₀ hP₀ => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X₀ ≤ x := le_trans (le_max_left _ _) hx
  have hone : ∀ p ∈ P₀, 1 ≤ p ^ 3 := fun p hp =>
    Nat.one_le_pow _ _ (hP₀ p hp).1.pos
  have hbound : ∀ p ∈ P₀, (p ^ 3 - 1) ≠ 0 ∧ ((p ^ 3 - 1 : ℕ) : ℝ) ≤ x ^ 5 := by
    intro p hp
    obtain ⟨hpp, hpx, _, _⟩ := hP₀ p hp
    have hp2 := hpp.two_le
    refine ⟨?_, ?_⟩
    · have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
      omega
    · calc ((p ^ 3 - 1 : ℕ) : ℝ) ≤ ((p ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        _ = (p : ℝ) ^ 3 := by push_cast; ring
        _ ≤ x ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hpx 3
        _ ≤ x ^ 5 := pow_le_pow_right₀ hx1 (by norm_num)
  have hcol : ∀ ℓ : ℕ, ((P₀.filter (fun p => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ p ^ 3 - 1)).image
      (fun p => p % ℓ)).card ≤ 4 := by
    intro ℓ
    by_cases hℓ : ℓ.Prime
    · have : Fact ℓ.Prime := ⟨hℓ⟩
      apply HigherCarmichael.p210c_roots ℓ hℓ (Polynomial.X ^ 3 - 1)
      · intro h
        have := congrArg (Polynomial.eval (0 : ZMod ℓ)) h
        simp at this
      · compute_degree <;> norm_num
      · intro p hp
        obtain ⟨hpP, _, _, hdvd⟩ := Finset.mem_filter.mp hp
        have h0 : ((p ^ 3 - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        rw [Nat.cast_sub (hone p hpP)] at h0
        simpa [sub_eq_zero] using h0
    · have : P₀.filter (fun p => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ p ^ 3 - 1) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun p _ h => hℓ h.1)
      rw [this]; simp
  obtain ⟨P₁, h1, h2, g, hg⟩ := hX x hxX P₀ (fun p => p ^ 3 - 1) hbound hcol
    (fun p hp q hq H => cub_loc p q (hP₀ p hp).2.2.1 (hP₀ q hq).2.2.1 H)
  exact ⟨P₁, h1, h2, g, hg⟩
