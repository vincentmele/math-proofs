/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186t_lsieve`, Prove2Me theorem 0865a066-8a0b-5d8f-894a-7b520353a361
  https://prove2.me/theorems/0865a066-8a0b-5d8f-894a-7b520353a361
Submission 1c799970-664f-468a-8b6b-175de0c2cf2d by vincentmele,
  submitted 2026-12-23 09:07 UTC, accepted 2026-12-23 09:08 UTC.
Statement by vincentmele, published 2026-12-23 09:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 09:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186t_lsieve`;
  15 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_Helfgott_large_sieve_weighted_core
import Theorems.Thm_PrimePairSieve_squarefree_primitive_fourier_energy
set_option autoImplicit false
open scoped BigOperators

namespace ABCarmichael

private lemma prod_inv_pred_eq (d : ℕ) (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) = 1 / (Nat.totient d : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have h := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  have h2 : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
    have : d * Nat.totient d = d * ∏ p ∈ d.primeFactors, (p - 1) := by rw [mul_comm]; exact h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) this
  have h3 : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    rw [h2]; push_cast
    apply Finset.prod_congr rfl
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub this]; simp
  rw [h3, one_div, ← Finset.prod_inv_distrib]
  simp [one_div]

private lemma montgomery (K : ℕ) (c : ℤ) (d : ℕ) [NeZero d] (hd : Squarefree d) (hKd : Nat.Coprime d K)
    (A : Finset ℕ)
    (hs : ∀ m ∈ A, ∀ p : ℕ, p.Prime → p ∣ d → ¬ (p : ℤ) ∣ c + K * m) :
    1 / (Nat.totient d : ℝ) * (A.card : ℝ) ^ 2 ≤
      ∑ u : (ZMod d)ˣ, ‖∑ m ∈ A, ZMod.stdAddChar (u.val * (m : ZMod d))‖ ^ 2 := by
  have hKu : IsUnit (K : ZMod d) := (ZMod.isUnit_iff_coprime K d).mpr hKd.symm
  obtain ⟨u0, hu0⟩ := hKu
  set s : ℕ := ((c : ZMod d) * ((u0⁻¹ : (ZMod d)ˣ) : ZMod d)).val with hsdef
  have hsK : (K : ZMod d) * (s : ZMod d) = (c : ZMod d) := by
    rw [hsdef, ZMod.natCast_zmod_val, ← hu0]
    calc (u0 : ZMod d) * ((c : ZMod d) * ((u0⁻¹ : (ZMod d)ˣ) : ZMod d))
        = (c : ZMod d) * ((u0 : ZMod d) * ((u0⁻¹ : (ZMod d)ˣ) : ZMod d)) := by ring
      _ = c := by rw [Units.mul_inv, mul_one]
  have hdiv : (d : ℤ) ∣ (K : ℤ) * (s : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hsK]; ring
  let A' : Finset ℕ := A.map (addRightEmbedding s)
  have hcard : A'.card = A.card := Finset.card_map _
  have hA' : ∀ n ∈ A', ∀ p ∈ d.primeFactors, ¬ p ∣ n * (n + 0) := by
    intro n hn p hp hpn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    simp only [addRightEmbedding_apply, add_zero] at hpn
    have h1 : p ∣ m + s := by
      rcases hpp.dvd_mul.mp hpn with h | h <;> exact h
    apply hs m hm p hpp hpd
    have h2 : (p : ℤ) ∣ (K : ℤ) * ((m : ℤ) + s) := Dvd.dvd.mul_left (by exact_mod_cast h1) _
    have h3 : (p : ℤ) ∣ (K : ℤ) * (s : ℤ) - c := (Int.natCast_dvd_natCast.mpr hpd).trans hdiv
    have h4 := dvd_sub h2 h3
    have : (K : ℤ) * ((m : ℤ) + s) - ((K : ℤ) * (s : ℤ) - c) = c + K * m := by ring
    rwa [this] at h4
  have h := PrimePairSieve_squarefree_primitive_fourier_energy d 0 hd (dvd_zero 2) A' hA'
  have hw : (∏ p ∈ d.primeFactors, if p ∣ 0 then 1 / ((p : ℝ) - 1) else 2 / ((p : ℝ) - 2))
      = 1 / (Nat.totient d : ℝ) := by
    rw [← prod_inv_pred_eq d hd]
    simp
  rw [hw, hcard] at h
  refine h.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro u _
  have : ∑ n ∈ A', ZMod.stdAddChar (u.val * (n : ZMod d)) =
      ZMod.stdAddChar (u.val * (s : ZMod d)) * ∑ m ∈ A, ZMod.stdAddChar (u.val * (m : ZMod d)) := by
    rw [Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp only [addRightEmbedding_apply, Nat.cast_add]
    rw [mul_add, AddChar.map_add_eq_mul, mul_comm]
  rw [this, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]


private theorem rational_circle_spacing (x y : ℚ)
    (hx : (x : ℝ) ∈ Set.Ico 0 1) (hy : (y : ℝ) ∈ Set.Ico 0 1)
    (hxy : x ≠ y) (m : ℤ) :
    1 / ((x.den : ℝ) * (y.den : ℝ)) ≤ |(x : ℝ) - (y : ℝ) + m| := by
  have hd : (x : ℝ) - (y : ℝ) + m ≠ 0 := by
    intro h
    have hlo : (-1 : ℝ) < m := by linarith [hx.1, hx.2, hy.1, hy.2]
    have hhi : (m : ℝ) < 1 := by linarith [hx.1, hx.2, hy.1, hy.2]
    have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
    have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
    have hm : m = 0 := by omega
    have he : (x : ℝ) = (y : ℝ) := by simpa [hm, sub_eq_zero] using h
    apply hxy
    exact_mod_cast he
  have hxd : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hyd : (0 : ℝ) < y.den := by exact_mod_cast y.den_pos
  let L : ℤ := x.num * y.den - y.num * x.den + m * x.den * y.den
  have he : (L : ℝ) = ((x : ℝ) - (y : ℝ) + m) * ((x.den : ℝ) * y.den) := by
    dsimp [L]
    push_cast
    rw [Rat.cast_def, Rat.cast_def]
    field_simp [ne_of_gt hxd, ne_of_gt hyd]
  have hL : L ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at he
    exact hd ((mul_eq_zero.mp he.symm).resolve_right (ne_of_gt (mul_pos hxd hyd)))
  have habs : (1 : ℤ) ≤ |L| := by
    have hp : 0 < |L| := abs_pos.mpr hL
    omega
  have habsR : (1 : ℝ) ≤ |(L : ℝ)| := by exact_mod_cast habs
  rw [he, abs_mul, abs_of_pos (mul_pos hxd hyd)] at habsR
  exact (div_le_iff₀ (mul_pos hxd hyd)).mpr habsR

private theorem rational_circle_spacing_level (x y : ℚ) (z : ℝ)
    (hx : (x : ℝ) ∈ Set.Ico 0 1) (hy : (y : ℝ) ∈ Set.Ico 0 1)
    (hxy : x ≠ y) (hyz : (y.den : ℝ) ≤ z) (m : ℤ) :
    1 / ((x.den : ℝ) * z) ≤ |(x : ℝ) - (y : ℝ) + m| := by
  have hxd : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hyd : (0 : ℝ) < y.den := by exact_mod_cast y.den_pos
  exact (one_div_le_one_div_of_le (mul_pos hxd hyd)
    (mul_le_mul_of_nonneg_left hyz hxd.le)).trans (rational_circle_spacing x y hx hy hxy m)

private abbrev ReducedUnitFrequency := Σ q : ℕ+, (ZMod (q : ℕ))ˣ

private noncomputable def unitFraction (r : ReducedUnitFrequency) : ℚ :=
  (r.2.val.val : ℚ) / (r.1 : ℕ)

private theorem unitFraction_den (r : ReducedUnitFrequency) :
    (unitFraction r).den = (r.1 : ℕ) := by
  have h := Rat.den_div_eq_of_coprime
    (a := (r.2.val.val : ℤ)) (b := ((r.1 : ℕ) : ℤ))
    (by exact_mod_cast r.1.pos)
    (by simpa only [Int.natAbs_natCast] using ZMod.val_coe_unit_coprime r.2)
  simpa only [unitFraction, Int.cast_natCast, Int.natCast_inj] using h

private theorem unitFraction_mem_Ico (r : ReducedUnitFrequency) :
    (unitFraction r : ℝ) ∈ Set.Ico 0 1 := by
  have hq : (0 : ℝ) < (r.1 : ℕ) := by exact_mod_cast r.1.pos
  have ha : (r.2.val.val : ℝ) < (r.1 : ℕ) := by exact_mod_cast r.2.val.val_lt
  simp only [unitFraction, Rat.cast_div, Rat.cast_natCast, Set.mem_Ico]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hq.le, (div_lt_one hq).mpr ha⟩

private theorem unitFraction_injective : Function.Injective unitFraction := by
  rintro ⟨q,u⟩ ⟨r,v⟩ h
  have hd := congrArg Rat.den h
  rw [unitFraction_den, unitFraction_den] at hd
  have hqr : q = r := Subtype.ext hd
  subst r
  have hq : (q : ℚ) ≠ 0 := by positivity
  change (u.val.val : ℚ)/(q : ℕ) = (v.val.val : ℚ)/(q : ℕ) at h
  have hv : (u.val.val : ℚ) = (v.val.val : ℚ) := (div_left_inj' hq).mp h
  have hn : u.val.val = v.val.val := by exact_mod_cast hv
  have hu : u = v := Units.ext (ZMod.val_injective (q : ℕ) hn)
  subst v
  rfl

private noncomputable def unitFourier (q : ℕ+) (u : (ZMod (q : ℕ))ˣ) (n : ℕ) : ℂ :=
  Complex.exp (2*(Real.pi : ℂ)*Complex.I*(n : ℂ)*(unitFraction ⟨q,u⟩ : ℂ))

private lemma stdAddChar_unitFraction (q : ℕ+) (u : (ZMod (q : ℕ))ˣ) (n : ℕ) :
    ZMod.stdAddChar (u.val*(n : ZMod (q : ℕ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((unitFraction ⟨q,u⟩ : ℚ) : ℝ) * n)) := by
  have he : u.val*(n : ZMod (q : ℕ)) = (((u.val.val*n : ℕ) : ℤ) : ZMod (q : ℕ)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [he, ZMod.stdAddChar_coe]
  simp only [unitFraction, Rat.cast_div, Rat.cast_natCast, Nat.cast_mul, Int.cast_natCast,
    Complex.ofReal_div, Complex.ofReal_natCast]
  congr 1
  push_cast
  ring

private lemma indicator_fourier (M N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc M (M + N))
    (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc M (M + N), (if n ∈ A then (1 : ℂ) else 0) * f n) = ∑ n ∈ A, f n := by
  classical
  calc
    _ = ∑ n ∈ A, (if n ∈ A then (1 : ℂ) else 0) * f n :=
      (Finset.sum_subset hA (fun n hn hnot => by simp [hnot])).symm
    _ = _ := Finset.sum_congr rfl (fun n hn => by simp [hn])

private lemma indicator_mass (M N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc M (M + N)) :
    (∑ n ∈ Finset.Ioc M (M + N), ‖if n ∈ A then (1 : ℂ) else 0‖ ^ 2) = (A.card : ℝ) := by
  classical
  calc
    _ = ∑ n ∈ A, ‖if n ∈ A then (1 : ℂ) else 0‖ ^ 2 :=
      (Finset.sum_subset hA (fun n hn hnot => by simp [hnot])).symm
    _ = ∑ _n ∈ A, (1 : ℝ) := Finset.sum_congr rfl (fun n hn => by simp [hn])
    _ = _ := by simp

private theorem sieve_main (Qs : Finset ℕ+) (z : ℝ) (hz : 0 < z) (hQ : ∀ q ∈ Qs, ((q : ℕ) : ℝ) ≤ z)
    (M N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc M (M + N)) (g : ℕ+ → ℝ)
    (hlower : ∀ q ∈ Qs, g q * (A.card : ℝ) ^ 2 ≤
      ∑ u : (ZMod (q : ℕ))ˣ, ‖∑ n ∈ A, ZMod.stdAddChar (u.val * (n : ZMod (q : ℕ)))‖ ^ 2) :
    (A.card : ℝ) ^ 2 * ∑ q ∈ Qs, g q / ((N : ℝ) + 3 / 2 * ((q : ℕ) : ℝ) * z) ≤ (A.card : ℝ) := by
  classical
  let s : Finset ReducedUnitFrequency := Qs.sigma (fun q => (Finset.univ : Finset (ZMod (q : ℕ))ˣ))
  have hqpos (q : ℕ+) : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  have hδ : ∀ r ∈ s, 0 < 1 / (((r.1 : ℕ) : ℝ) * z) := fun r _ =>
    one_div_pos.mpr (mul_pos (hqpos r.1) hz)
  have hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' →
      1 / (((r.1 : ℕ) : ℝ) * z) ≤
        |((unitFraction r : ℚ) : ℝ) - ((unitFraction r' : ℚ) : ℝ) -
          round (((unitFraction r : ℚ) : ℝ) - ((unitFraction r' : ℚ) : ℝ))| := by
    intro r hr r' hr' hne
    have hq' : ((r'.1 : ℕ) : ℝ) ≤ z := hQ r'.1 (Finset.mem_sigma.mp hr').1
    have h := rational_circle_spacing_level (unitFraction r) (unitFraction r') z
      (unitFraction_mem_Ico r) (unitFraction_mem_Ico r')
      (fun h => hne (unitFraction_injective h))
      (by rw [unitFraction_den]; exact hq') (-round (((unitFraction r : ℚ) : ℝ) - ((unitFraction r' : ℚ) : ℝ)))
    rw [unitFraction_den] at h
    simpa [sub_eq_add_neg] using h
  have hLS := Helfgott.large_sieve_weighted_core s (fun r => ((unitFraction r : ℚ) : ℝ))
    (fun r => 1 / (((r.1 : ℕ) : ℝ) * z)) hδ hsep M N (fun n => if n ∈ A then (1 : ℂ) else 0)
  simp_rw [indicator_fourier M N A hA] at hLS
  rw [indicator_mass M N A hA] at hLS
  have hw (q : ℕ+) : 0 < (N : ℝ) + 3 / 2 * ((q : ℕ) : ℝ) * z := by
    have := hqpos q
    positivity
  calc (A.card : ℝ) ^ 2 * ∑ q ∈ Qs, g q / ((N : ℝ) + 3 / 2 * ((q : ℕ) : ℝ) * z)
      = ∑ q ∈ Qs, (g q * (A.card : ℝ) ^ 2) / ((N : ℝ) + 3 / 2 * ((q : ℕ) : ℝ) * z) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
    _ ≤ ∑ q ∈ Qs, (∑ u : (ZMod (q : ℕ))ˣ,
          ‖∑ n ∈ A, ZMod.stdAddChar (u.val * (n : ZMod (q : ℕ)))‖ ^ 2) /
          ((N : ℝ) + 3 / 2 * ((q : ℕ) : ℝ) * z) :=
        Finset.sum_le_sum (fun q hq => div_le_div_of_nonneg_right (hlower q hq) (hw q).le)
    _ = ∑ r ∈ s, ((N : ℝ) + 3 / 2 * (1 / (((r.1 : ℕ) : ℝ) * z))⁻¹)⁻¹ *
          ‖∑ n ∈ A, Complex.exp (2 * Real.pi * Complex.I *
            (((unitFraction r : ℚ) : ℝ) * n))‖ ^ 2 := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro u _
        have hn : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I *
            (((unitFraction ⟨q, u⟩ : ℚ) : ℝ) * n)) =
            ZMod.stdAddChar (u.val * (n : ZMod (q : ℕ))) := fun n =>
          (stdAddChar_unitFraction q u n).symm
        simp only [hn]
        rw [one_div, inv_inv, div_eq_inv_mul]
        congr 2
        ring
    _ ≤ _ := hLS

private theorem p186t_lsieve (K : ℕ) (hK : 1 ≤ K) (c : ℤ) (Q : ℝ) (M N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Ioc M (M + N))
    (hs : ∀ m ∈ A, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Q → ¬ p ∣ K → ¬ (p : ℤ) ∣ c + K * m) :
    (A.card : ℝ) * ∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d K),
      1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q)) ≤ 1 := by
  classical
  set D := (Finset.Icc 1 ⌊Q⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d K) with hDdef
  by_cases hD : D = ∅
  · rw [hD]; simp
  obtain ⟨d0, hd0⟩ := Finset.nonempty_iff_ne_empty.mpr hD
  have hd0' := Finset.mem_filter.mp hd0
  have hQ1 : 1 ≤ ⌊Q⌋₊ := (Finset.mem_Icc.mp hd0'.1).1.trans (Finset.mem_Icc.mp hd0'.1).2
  have hQ0 : (0 : ℝ) < Q := by
    have : (1 : ℝ) ≤ Q := (Nat.one_le_floor_iff Q).mp hQ1
    linarith
  have hmem (d : ℕ) (hd : d ∈ D) : 1 ≤ d ∧ (d : ℝ) ≤ Q ∧ Squarefree d ∧ Nat.Coprime d K := by
    have h := Finset.mem_filter.mp hd
    have h1 := Finset.mem_Icc.mp h.1
    exact ⟨h1.1, (Nat.cast_le.mpr h1.2).trans (Nat.floor_le hQ0.le), h.2.1, h.2.2⟩
  let Qs : Finset ℕ+ := D.image Nat.toPNat'
  have hcoe (q : ℕ+) (hq : q ∈ Qs) : (q : ℕ) ∈ D := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    rwa [PNat.toPNat'_coe (by have := (hmem d hd).1; omega)]
  have hlower : ∀ q ∈ Qs, 1 / (Nat.totient (q : ℕ) : ℝ) * (A.card : ℝ) ^ 2 ≤
      ∑ u : (ZMod (q : ℕ))ˣ, ‖∑ n ∈ A, ZMod.stdAddChar (u.val * (n : ZMod (q : ℕ)))‖ ^ 2 := by
    intro q hq
    obtain ⟨h1, hqQ, hsq, hco⟩ := hmem _ (hcoe q hq)
    refine montgomery K c (q : ℕ) hsq hco A ?_
    intro m hm p hp hpq
    have hpK : ¬ p ∣ K := by
      intro hpK
      have := Nat.dvd_gcd hpq hpK
      rw [hco] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    refine hs m hm p hp ?_ hpK
    exact (Nat.cast_le.mpr (Nat.le_of_dvd q.pos hpq)).trans hqQ
  have hmain := sieve_main Qs Q hQ0 (fun q hq => (hmem _ (hcoe q hq)).2.1) M N A hA
    (fun q => 1 / (Nat.totient (q : ℕ) : ℝ)) hlower
  have hsum : ∑ q ∈ Qs, 1 / (Nat.totient (q : ℕ) : ℝ) / ((N : ℝ) + 3 / 2 * ((q : ℕ) : ℝ) * Q) =
      ∑ d ∈ D, 1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q)) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro d hd
      have : ((Nat.toPNat' d : ℕ+) : ℕ) = d := PNat.toPNat'_coe (by have := (hmem d hd).1; omega)
      simp only [this]
      rw [div_div]
    · intro a ha b hb hab
      have h1 := PNat.toPNat'_coe (by have := (hmem a ha).1; omega : 0 < a)
      have h2 := PNat.toPNat'_coe (by have := (hmem b hb).1; omega : 0 < b)
      rw [← h1, ← h2]
      exact congrArg _ hab
  rw [hsum] at hmain
  by_cases h0 : (A.card : ℝ) = 0
  · rw [h0]; simp
  · have hpos : 0 < (A.card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    nlinarith

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186t_lsieve (K : ℕ) (hK : 1 ≤ K) (c : ℤ) (Q : ℝ) (M N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Ioc M (M + N))
    (hs : ∀ m ∈ A, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Q → ¬ p ∣ K → ¬ (p : ℤ) ∣ c + K * m) :
    (A.card : ℝ) * ∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d K),
      1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q)) ≤ 1 :=
  ABCarmichael.p186t_lsieve K hK c Q M N A hA hs
