/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.compatible_subfamily_quartic`, Prove2Me theorem f1892a65-6989-57b8-bacf-4244fc297e66
  https://prove2.me/theorems/f1892a65-6989-57b8-bacf-4244fc297e66
Submission e1920c1c-ee4e-4df0-b9d4-78642fb5080f by vincentmele,
  submitted 2026-12-24 17:12 UTC, accepted 2026-12-24 17:13 UTC.
Statement by vincentmele, published 2026-12-24 16:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_compatible_subfamily_quartic`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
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

private theorem qua_to_int {ℓ k p : ℕ} (hp1 : 1 ≤ p ^ 3) (h : ℓ ^ k ∣ (p + 1) * (p ^ 3 - 1)) :
    (ℓ : ℤ) ^ k ∣ ((p : ℤ) + 1) * ((p : ℤ) ^ 3 - 1) := by
  have := Int.natCast_dvd_natCast.mpr h
  push_cast [Nat.cast_sub hp1] at this
  exact this

private theorem qua_peel {ℓ k : ℕ} (hℓ : ℓ.Prime) (a b : ℤ) (hb : ¬ (ℓ : ℤ) ∣ b)
    (h : (ℓ : ℤ) ^ k ∣ a * b) : (ℓ : ℤ) ^ k ∣ a := by
  have hpr : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hcop : IsCoprime ((ℓ : ℤ) ^ k) b :=
    ((Irreducible.coprime_iff_not_dvd hpr.irreducible).mpr hb).pow_left
  exact hcop.dvd_of_dvd_mul_right h

private theorem qua_mod16 (p : ℕ) (hp : p % 8 = 3) : (p + 1) * (p ^ 3 - 1) % 16 = 8 := by
  have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h16 : p % 16 = 3 ∨ p % 16 = 11 := by omega
  have hc : (p % 16 = 3 ∧ p ^ 3 % 16 = 11) ∨ (p % 16 = 11 ∧ p ^ 3 % 16 = 3) := by
    rcases h16 with h | h
    · left; exact ⟨h, by rw [Nat.pow_mod, h]⟩
    · right; exact ⟨h, by rw [Nat.pow_mod, h]⟩
  rw [Nat.mul_mod]
  generalize p ^ 3 = a at *
  rcases hc with ⟨h, hc⟩ | ⟨h, hc⟩
  · have e1 : (p + 1) % 16 = 4 := by omega
    have e2 : (a - 1) % 16 = 10 := by omega
    rw [e1, e2]
  · have e1 : (p + 1) % 16 = 12 := by omega
    have e2 : (a - 1) % 16 = 2 := by omega
    rw [e1, e2]

private theorem qua_mod9 (p : ℕ) (hp : p % 9 = 2) : (p + 1) * (p ^ 3 - 1) % 9 = 3 := by
  have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hc : p ^ 3 % 9 = 8 := by rw [Nat.pow_mod, hp]
  rw [Nat.mul_mod]
  generalize p ^ 3 = a at *
  have e1 : (p + 1) % 9 = 3 := by omega
  have e2 : (a - 1) % 9 = 7 := by omega
  rw [e1, e2]

private theorem qua_loc (p q : ℕ) (hp : p % 72 = 11) (hq : q % 72 = 11)
    (H : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ (p + 1) * (p ^ 3 - 1) → ℓ ∣ (q + 1) * (q ^ 3 - 1) →
      p % ℓ = q % ℓ) :
    p ≡ q [MOD Nat.gcd ((p + 1) * (p ^ 3 - 1)) ((q + 1) * (q ^ 3 - 1))] := by
  have hp1 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hq1 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro ℓ k hℓ hk
  suffices h : (ℓ : ℤ) ^ k ∣ (q : ℤ) - p by
    exact Int.natCast_dvd.mp (by exact_mod_cast h : ((ℓ ^ k : ℕ) : ℤ) ∣ (q : ℤ) - p)
  have hkp : ℓ ^ k ∣ (p + 1) * (p ^ 3 - 1) := hk.trans (Nat.gcd_dvd_left _ _)
  have hkq : ℓ ^ k ∣ (q + 1) * (q ^ 3 - 1) := hk.trans (Nat.gcd_dvd_right _ _)
  by_cases hk0 : k = 0
  · simp [hk0]
  have hℓ2 := hℓ.two_le
  by_cases h2 : ℓ = 2
  · subst h2
    have hk3 : k ≤ 3 := by
      by_contra hcon
      have h4 : 2 ^ 4 ∣ (p + 1) * (p ^ 3 - 1) := (pow_dvd_pow 2 (by omega : 4 ≤ k)).trans hkp
      have := qua_mod16 p (by omega)
      generalize (p + 1) * (p ^ 3 - 1) = a at *
      omega
    interval_cases k
    all_goals first | omega | (norm_num; omega) | (exfalso; omega)
  by_cases h3 : ℓ = 3
  · subst h3
    have hk1 : k ≤ 1 := by
      by_contra hcon
      have h4 : 3 ^ 2 ∣ (p + 1) * (p ^ 3 - 1) := (pow_dvd_pow 3 (by omega : 2 ≤ k)).trans hkp
      have := qua_mod9 p (by omega)
      generalize (p + 1) * (p ^ 3 - 1) = a at *
      omega
    interval_cases k
    · omega
    · norm_num
      omega
  have h5 : 5 ≤ ℓ := by
    by_contra hcon
    have : ℓ = 4 := by omega
    subst this
    norm_num at hℓ
  have hdp : ℓ ∣ (p + 1) * (p ^ 3 - 1) := (dvd_pow_self ℓ hk0).trans hkp
  have hdq : ℓ ∣ (q + 1) * (q ^ 3 - 1) := (dvd_pow_self ℓ hk0).trans hkq
  have hpq : p ≡ q [MOD ℓ] := H ℓ hℓ h5 hdp hdq
  have hpq' : (ℓ : ℤ) ∣ (q : ℤ) - p := Nat.modEq_iff_dvd.mp hpq
  have hZp := qua_to_int hp1 hkp
  have hZq := qua_to_int hq1 hkq
  have hpr : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hℓ2' : ¬ (ℓ : ℤ) ∣ 2 := by
    intro h
    have : ℓ ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hdpZ : (ℓ : ℤ) ∣ ((p : ℤ) + 1) * ((p : ℤ) ^ 3 - 1) :=
    (dvd_pow_self _ hk0).trans hZp
  by_cases hA : (ℓ : ℤ) ∣ (p : ℤ) + 1
  · -- the factor p + 1 carries the prime power
    have hB : (ℓ : ℤ) ∣ (q : ℤ) + 1 := by
      have : (q : ℤ) + 1 = ((q : ℤ) - p) + ((p : ℤ) + 1) := by ring
      rw [this]; exact dvd_add hpq' hA
    have hnp : ¬ (ℓ : ℤ) ∣ (p : ℤ) ^ 3 - 1 := by
      intro h
      apply hℓ2'
      have e : (2 : ℤ) = ((p : ℤ) + 1) * ((p : ℤ) ^ 2 - p + 1) - ((p : ℤ) ^ 3 - 1) := by ring
      rw [e]; exact dvd_sub (dvd_mul_of_dvd_left hA _) h
    have hnq : ¬ (ℓ : ℤ) ∣ (q : ℤ) ^ 3 - 1 := by
      intro h
      apply hℓ2'
      have e : (2 : ℤ) = ((q : ℤ) + 1) * ((q : ℤ) ^ 2 - q + 1) - ((q : ℤ) ^ 3 - 1) := by ring
      rw [e]; exact dvd_sub (dvd_mul_of_dvd_left hB _) h
    have h1 := qua_peel hℓ _ _ hnp hZp
    have h2 := qua_peel hℓ _ _ hnq hZq
    have e : (q : ℤ) - p = ((q : ℤ) + 1) - ((p : ℤ) + 1) := by ring
    rw [e]; exact dvd_sub h2 h1
  · have hB : ¬ (ℓ : ℤ) ∣ (q : ℤ) + 1 := by
      intro h
      apply hA
      have : (p : ℤ) + 1 = ((q : ℤ) + 1) - ((q : ℤ) - p) := by ring
      rw [this]; exact dvd_sub h hpq'
    have h1 := qua_peel hℓ _ _ hA (by rwa [mul_comm] at hZp)
    have h2 := qua_peel hℓ _ _ hB (by rwa [mul_comm] at hZq)
    exact HigherCarmichael.p210c_lift ℓ k hℓ h3 p q hpq' h1 h2

theorem _root_.P2MRelease.sol_HigherCarmichael_compatible_subfamily_quartic (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ P₀ : Finset ℕ,
      (∀ p ∈ P₀, p.Prime ∧ (p : ℝ) ≤ x ∧ p % 72 = 11) →
      ∃ P₁ : Finset ℕ, P₁ ⊆ P₀ ∧ x ^ (-ε) * (P₀.card : ℝ) ≤ (P₁.card : ℝ) ∧
        ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD (p + 1) * (p ^ 3 - 1)] := by
  obtain ⟨X₀, hX⟩ := HigherCarmichael.p210c_main ε hε
  refine ⟨max X₀ 1, fun x hx P₀ hP₀ => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X₀ ≤ x := le_trans (le_max_left _ _) hx
  have hone : ∀ p ∈ P₀, 1 ≤ p ^ 3 := fun p hp =>
    Nat.one_le_pow _ _ (hP₀ p hp).1.pos
  have hbound : ∀ p ∈ P₀, (p + 1) * (p ^ 3 - 1) ≠ 0 ∧
      (((p + 1) * (p ^ 3 - 1) : ℕ) : ℝ) ≤ x ^ 5 := by
    intro p hp
    obtain ⟨hpp, hpx, _⟩ := hP₀ p hp
    have hp2 := hpp.two_le
    have h8 : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
    refine ⟨Nat.mul_ne_zero (by omega) (by omega), ?_⟩
    have hle : (p + 1) * (p ^ 3 - 1) ≤ p ^ 5 := by
      have e : p ^ 5 = p ^ 2 * p ^ 3 := by ring
      rw [e]
      apply Nat.mul_le_mul
      · nlinarith
      · exact Nat.sub_le _ _
    calc (((p + 1) * (p ^ 3 - 1) : ℕ) : ℝ) ≤ ((p ^ 5 : ℕ) : ℝ) := by exact_mod_cast hle
      _ = (p : ℝ) ^ 5 := by push_cast; ring
      _ ≤ x ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hpx 5
  have hcol : ∀ ℓ : ℕ, ((P₀.filter (fun p => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ (p + 1) * (p ^ 3 - 1))).image
      (fun p => p % ℓ)).card ≤ 4 := by
    intro ℓ
    by_cases hℓ : ℓ.Prime
    · have : Fact ℓ.Prime := ⟨hℓ⟩
      apply HigherCarmichael.p210c_roots ℓ hℓ ((Polynomial.X + 1) * (Polynomial.X ^ 3 - 1))
      · intro h
        have := congrArg (Polynomial.eval (0 : ZMod ℓ)) h
        simp at this
      · compute_degree <;> norm_num
      · intro p hp
        obtain ⟨hpP, _, _, hdvd⟩ := Finset.mem_filter.mp hp
        have h0 : (((p + 1) * (p ^ 3 - 1) : ℕ) : ZMod ℓ) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        rw [Nat.cast_mul, Nat.cast_sub (hone p hpP)] at h0
        simpa using h0
    · have : P₀.filter (fun p => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ (p + 1) * (p ^ 3 - 1)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun p _ h => hℓ h.1)
      rw [this]; simp
  obtain ⟨P₁, h1, h2, g, hg⟩ := hX x hxX P₀ (fun p => (p + 1) * (p ^ 3 - 1)) hbound hcol
    (fun p hp q hq H => qua_loc p q (hP₀ p hp).2.2 (hP₀ q hq).2.2 H)
  exact ⟨P₁, h1, h2, g, hg⟩
