/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246b_ab1_class`, Prove2Me theorem e20faef3-b237-5f3b-bb24-c3e3fa835871
  https://prove2.me/theorems/e20faef3-b237-5f3b-bb24-c3e3fa835871
Submission a05b25f7-fa47-44c0-9b86-80ec0f00e321 by vincentmele,
  submitted 2026-12-31 02:42 UTC, accepted 2026-12-31 02:43 UTC.
Statement by vincentmele, published 2026-12-31 02:32 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 02:43 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_class`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace P262AB1K

private lemma crt2 (a b : ℤ) (m n : ℕ) (h : a ≡ b [ZMOD (Nat.gcd m n : ℕ)]) :
    ∃ x : ℤ, x ≡ a [ZMOD m] ∧ x ≡ b [ZMOD n] := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h
  have hb := Nat.gcd_eq_gcd_ab m n
  refine ⟨a + (m : ℤ) * (Nat.gcdA m n * k), ?_, ?_⟩
  · exact Int.modEq_iff_dvd.2 ⟨-(Nat.gcdA m n * k), by ring⟩
  · exact Int.modEq_iff_dvd.2 ⟨Nat.gcdB m n * k, by linear_combination hk + k * hb⟩

private lemma modEq_lcm {a b : ℤ} {m n : ℕ} (h1 : a ≡ b [ZMOD m]) (h2 : a ≡ b [ZMOD n]) :
    a ≡ b [ZMOD (Nat.lcm m n : ℕ)] := by
  rw [Int.modEq_iff_dvd] at *
  have h1' := Int.natCast_dvd.1 h1
  have h2' := Int.natCast_dvd.1 h2
  exact Int.natCast_dvd.2 (Nat.lcm_dvd h1' h2')

private theorem gcd_lcm_distrib (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  have h1 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have h2 : Nat.gcd a c ≠ 0 := Nat.gcd_ne_zero_right hc
  have h3 : Nat.gcd b c ≠ 0 := Nat.gcd_ne_zero_right hc
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_right hc) (Nat.lcm_ne_zero h2 h3)
  intro p
  rw [Nat.factorization_gcd h1 hc, Nat.factorization_lcm ha hb, Nat.factorization_lcm h2 h3,
    Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega

private lemma mem_div12 (d : ℕ) (h : d ∣ 12) : d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases d <;> first | decide | (exfalso; omega)

/-- A congruence modulo `2`, modulo `3` (if `3 ∣ M`) and modulo `4` (if `4 ∣ M`) holds modulo every
`d ∣ 12` dividing `M`. -/
private lemma fin_d (M : ℕ) (x y : ℤ) (d : ℕ) (hd : d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) (hdM : d ∣ M)
    (h2 : 2 ∣ M → x ≡ y [ZMOD 2]) (h3 : 3 ∣ M → x ≡ y [ZMOD 3]) (h4 : 4 ∣ M → x ≡ y [ZMOD 4]) :
    x ≡ y [ZMOD d] := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have h2' : 2 ∣ d → x ≡ y [ZMOD 2] := fun h => h2 (h.trans hdM)
  have h3' : 3 ∣ d → x ≡ y [ZMOD 3] := fun h => h3 (h.trans hdM)
  have h4' : 4 ∣ d → x ≡ y [ZMOD 4] := fun h => h4 (h.trans hdM)
  unfold Int.ModEq at *
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · have a := h2' (by norm_num); push_cast; omega
  · have a := h3' (by norm_num); push_cast; omega
  · have a := h4' (by norm_num); push_cast; omega
  · have a := h2' (by norm_num); have b := h3' (by norm_num); push_cast; omega
  · have a := h3' (by norm_num); have b := h4' (by norm_num); push_cast; omega

end P262AB1K

open P262AB1K in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_class (g μ lam : ℕ) (ρ b e : ℤ) (hμ : 0 < μ) (hlam : 0 < lam) (hgl : Nat.Coprime g lam)
    (hgo : Odd g) (hbo : Odd b) (heo : Odd e) (hρ : Int.gcd ρ μ = 1)
    (hC2 : ((Nat.gcd μ lam : ℕ) : ℤ) ∣ (g : ℤ) * ρ - b)
    (hB3 : 3 ∣ μ → ρ ≡ e [ZMOD 3]) (hB4 : 4 ∣ μ → ρ ≡ e [ZMOD 4])
    (hA3 : 3 ∣ lam → (g : ℤ) * e ≡ b [ZMOD 3]) (hA4 : 4 ∣ lam → (g : ℤ) * e ≡ b [ZMOD 4]) :
    ∃ t : ℤ, t ≡ ρ [ZMOD (μ : ℤ)] ∧ t * (g : ℤ) ≡ b [ZMOD (lam : ℤ)] ∧ t ≡ e [ZMOD 12] := by
  -- an inverse of g modulo lam
  obtain ⟨u, v, huv⟩ : IsCoprime (g : ℤ) (lam : ℤ) := Nat.isCoprime_iff_coprime.2 hgl
  have hgu : (g : ℤ) * u ≡ 1 [ZMOD (lam : ℤ)] :=
    Int.modEq_iff_dvd.2 ⟨v, by linear_combination -huv⟩
  -- first congruence: modulo mu and lam
  have hd : Nat.gcd μ lam ∣ lam := Nat.gcd_dvd_right _ _
  have hdz : ((Nat.gcd μ lam : ℕ) : ℤ) ∣ (lam : ℤ) := by exact_mod_cast hd
  have hcompat : ρ ≡ b * u [ZMOD (Nat.gcd μ lam : ℕ)] := by
    have h1 : ((Nat.gcd μ lam : ℕ) : ℤ) ∣ (g : ℤ) * u - 1 :=
      hdz.trans (Int.modEq_iff_dvd.1 hgu.symm)
    have h2 : ((Nat.gcd μ lam : ℕ) : ℤ) ∣ (g : ℤ) * (b * u - ρ) := by
      have : (g : ℤ) * (b * u - ρ) = b * ((g : ℤ) * u - 1) - ((g : ℤ) * ρ - b) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) hC2
    have hcop : IsCoprime (g : ℤ) ((Nat.gcd μ lam : ℕ) : ℤ) := by
      have : Nat.Coprime g (Nat.gcd μ lam) := Nat.Coprime.coprime_dvd_right hd hgl
      exact Nat.isCoprime_iff_coprime.2 this
    exact Int.modEq_iff_dvd.2 (hcop.symm.dvd_of_dvd_mul_left h2)
  obtain ⟨t₀, ht₀1, ht₀2⟩ := crt2 ρ (b * u) μ lam hcompat
  -- second: the class of t₀ modulo lcm(mu, lam) against e modulo 12
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hl0 : lam ≠ 0 := hlam.ne'
  have hg12 : Nat.gcd (Nat.lcm μ lam) 12 = Nat.lcm (Nat.gcd μ 12) (Nat.gcd lam 12) :=
    gcd_lcm_distrib μ lam 12 hμ0 hl0 (by norm_num)
  have hd1 : t₀ ≡ e [ZMOD (Nat.gcd μ 12 : ℕ)] := by
    have hmem := mem_div12 _ (Nat.gcd_dvd_right μ 12)
    have h1 : ρ ≡ e [ZMOD (Nat.gcd μ 12 : ℕ)] := by
      refine fin_d μ ρ e _ hmem (Nat.gcd_dvd_left _ _) ?_ hB3 hB4
      intro h2
      have hρ2 : ¬ (2 : ℤ) ∣ ρ := by
        intro h2'
        have : 2 ∣ Int.gcd ρ μ := Int.dvd_gcd (by exact_mod_cast h2') (by exact_mod_cast h2)
        rw [hρ] at this; omega
      obtain ⟨j, hj⟩ := heo
      unfold Int.ModEq; omega
    exact (Int.ModEq.of_dvd (by exact_mod_cast Nat.gcd_dvd_left μ 12) ht₀1).trans h1
  have hd2 : t₀ ≡ e [ZMOD (Nat.gcd lam 12 : ℕ)] := by
    have hmem := mem_div12 _ (Nat.gcd_dvd_right lam 12)
    have h1 : (g : ℤ) * e ≡ b [ZMOD (Nat.gcd lam 12 : ℕ)] := by
      refine fin_d lam _ b _ hmem (Nat.gcd_dvd_left _ _) ?_ hA3 hA4
      intro _
      obtain ⟨j, hj⟩ := heo
      obtain ⟨k, hk⟩ := hbo
      obtain ⟨i, hi⟩ := hgo
      have : (g : ℤ) = 2 * i + 1 := by exact_mod_cast hi
      rw [this, hj, hk]
      exact Int.modEq_iff_dvd.2 ⟨k - (2 * i * j + i + j), by ring⟩
    have hgu' : (g : ℤ) * u ≡ 1 [ZMOD (Nat.gcd lam 12 : ℕ)] :=
      Int.ModEq.of_dvd (by exact_mod_cast Nat.gcd_dvd_left lam 12) hgu
    have h2 : b * u ≡ e [ZMOD (Nat.gcd lam 12 : ℕ)] := by
      have h3 : (g : ℤ) * e * u ≡ b * u [ZMOD (Nat.gcd lam 12 : ℕ)] := h1.mul_right u
      have h4 : (g : ℤ) * e * u = e * ((g : ℤ) * u) := by ring
      rw [h4] at h3
      have h5 : e * ((g : ℤ) * u) ≡ e * 1 [ZMOD (Nat.gcd lam 12 : ℕ)] := hgu'.mul_left e
      rw [mul_one] at h5
      exact h3.symm.trans h5
    exact (Int.ModEq.of_dvd (by exact_mod_cast Nat.gcd_dvd_left lam 12) ht₀2).trans h2
  have hcomp12 : t₀ ≡ e [ZMOD (Nat.gcd (Nat.lcm μ lam) 12 : ℕ)] := by
    rw [hg12]; exact modEq_lcm hd1 hd2
  obtain ⟨t, ht1, ht2⟩ := crt2 t₀ e (Nat.lcm μ lam) 12 hcomp12
  refine ⟨t, ?_, ?_, ht2⟩
  · exact (Int.ModEq.of_dvd (by exact_mod_cast Nat.dvd_lcm_left μ lam) ht1).trans ht₀1
  · have h1 : t ≡ b * u [ZMOD (lam : ℤ)] :=
      (Int.ModEq.of_dvd (by exact_mod_cast Nat.dvd_lcm_right μ lam) ht1).trans ht₀2
    calc t * (g : ℤ) ≡ b * u * (g : ℤ) [ZMOD (lam : ℤ)] := h1.mul_right _
      _ = b * ((g : ℤ) * u) := by ring
      _ ≡ b * 1 [ZMOD (lam : ℤ)] := hgu.mul_left b
      _ = b := mul_one b
