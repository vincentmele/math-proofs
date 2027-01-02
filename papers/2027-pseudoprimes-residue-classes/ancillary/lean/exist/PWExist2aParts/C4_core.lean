import Mathlib
import PWExist2aStatement
import PWExistStatement
import B0
import B1
import C1
import C2
import C3

namespace PW2a

lemma eM_odd' {m : ℕ} (hodd : Odd m) : PW.eM m = 1 := by
  unfold PW.eM
  rw [Nat.gcd_comm, Nat.gcd_rec]
  simp [Nat.odd_iff.mp hodd]

/-- The core of Theorem 1.7 for the odd classes (the paper, Theorem 8.2, Steps 2 to 4), for a class `R mod M`
given through a divisor `G` of `M` and `R` (odd, with `G / G_a ∣ a`) and a representative `t`, `≡ ±1 mod 12`,
of the class `R/G mod M/G` and `(G)⁻¹ mod ℓ_a(G_a)`.  It uses Proposition 7.4 for the odd modulus `G P`
(`h74`), Lemma 7.8 with the trivial character (`h78`) and Lemma 7.7 with `a = 1` (`h94`). -/
theorem core (h74 : PW.Prop74Odd) (h78 : PW.Lemma78Trivial) (h94 : Res94)
    {a M R G t : ℕ} (ha : 2 ≤ a) (hM : 0 < M) (hG0 : 0 < G) (hGodd : Odd G) (hGM : G ∣ M) (hGR : G ∣ R)
    (ht : t ≡ R / G [MOD M / G]) (htc : Nat.Coprime t (M / G))
    (htl : G * t ≡ 1 [MOD ell a (coprimePart a G)]) (ht12 : t % 12 = 1 ∨ t % 12 = 11)
    (hcg : G / coprimePart a G ∣ a) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ Odd n ∧ IsPseudoprime a n}.ncard : ℝ) := by
  obtain ⟨P, q0, a0, ℓ0, hm0, hmodd, hq0, hq0e, hg1, hg2, hℓ0, hmain⟩ :=
    core_data h78 h94 ha hM hG0 hGodd hGM hGR ht htc htl ht12 hcg
  set m : ℕ := G * P with hm
  have hm1 : 0 < m := hm0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  set ε₀ : ℝ := min ε (1 / 216) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀le : ε₀ ≤ ε := min_le_left _ _
  have hε₀le' : ε₀ ≤ 1 / 216 := min_le_right _ _
  obtain ⟨X₁, hX₁⟩ := h74 m q0 a0 ℓ0 hm1 hmodd hq0 hq0e hg1 hg2 hℓ0 (ε₀ / 2) (by positivity)
  have hc' : 0 < (1 : ℝ) / 108 - ε₀ / 2 := by linarith
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (half_pos hε₀pos)).eventually_ge_atTop
      ((m : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2)))
  refine ⟨max (max ((m : ℝ) * X₁) X₂) 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (m : ℝ) * X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx0 : 0 < x := by linarith
  have hxX₁ : X₁ ≤ x / m := by
    rw [le_div_iff₀ hmR]; linarith
  have hS := hX₁ (x / m) hxX₁
  have hkey : x ^ ((1 : ℝ) / 108 - ε₀) * (m : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2) ≤
      x ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
    have : x ^ ((1 : ℝ) / 108 - ε₀ / 2) =
        x ^ ((1 : ℝ) / 108 - ε₀) * x ^ (ε₀ / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hX₂ x hx2) (Real.rpow_nonneg hx0.le _)
  have hpowS : x ^ ((1 : ℝ) / 108 - ε) ≤ (x / m) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
    calc x ^ ((1 : ℝ) / 108 - ε) ≤ x ^ ((1 : ℝ) / 108 - ε₀) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ x ^ ((1 : ℝ) / 108 - ε₀ / 2) / (m : ℝ) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hmR _)]; exact hkey
      _ = (x / m) ^ ((1 : ℝ) / 108 - ε₀ / 2) := by
          rw [Real.div_rpow hx0.le hmR.le]
  refine lt_of_le_of_lt hpowS (lt_of_lt_of_le hS ?_)
  set T : Set ℕ := {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ Odd n ∧ IsPseudoprime a n} with hT
  have hfin : T.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
  have := Set.ncard_le_ncard_of_injOn (fun N : ℕ => m * N) (t := T)
    (s := PW.Seeds74 m q0 a0 ℓ0 (x / m)) ?_ ?_ hfin
  · exact_mod_cast this
  · rintro N ⟨hNsq, hNx, hNc, hNω, hNp⟩
    have hNp' : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a0 [ZMOD q0] ∧ (p : ℤ) - 1 ∣ (m : ℤ) * N - 1 := by
      intro p hp
      obtain ⟨h1, h2⟩ := hNp p hp
      refine ⟨h1, ?_⟩
      rw [eM_odd' hmodd] at h2
      simpa using h2
    obtain ⟨h1, h2, h3⟩ := hmain N hNsq hNc hNω hNp'
    refine ⟨?_, h1, h2, h3⟩
    have : (m : ℝ) * N ≤ x := by
      have := (le_div_iff₀ hmR).mp hNx
      linarith
    push_cast
    exact this
  · intro N₁ _ N₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hm1 h

end PW2a
