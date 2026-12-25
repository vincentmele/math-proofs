import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ACarmichael_supply_every_alpha
open Real Filter
open scoped Topology

namespace ABCarmichael

lemma p186_gcd (a : ℤ) (e : ℕ) (he : 1 ≤ e)
    (hrad : ∀ p ∈ e.primeFactors, (p : ℤ) ∣ a) (p : ℕ) (hp : p.Prime) (hpe : e < p) :
    Int.gcd ((1 : ℕ) * (p : ℤ) - a) e = 1 := by
  by_contra h
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd h
  have h1 : r ∣ e := hrd.trans (Nat.gcd_dvd_right _ _)
  have h2 : (r : ℤ) ∣ ((1 : ℕ) * (p : ℤ) - a) := by
    have : r ∣ (((1 : ℕ) * (p : ℤ) - a)).natAbs := hrd.trans (Nat.gcd_dvd_left _ _)
    exact Int.natCast_dvd.mpr this
  have h3 : (r : ℤ) ∣ a := hrad r (Nat.mem_primeFactors.mpr ⟨hr, h1, by omega⟩)
  have h4 : (r : ℤ) ∣ (p : ℤ) := by
    have := dvd_add h2 h3
    simpa using this
  have h5 : r ∣ p := Int.natCast_dvd_natCast.mp h4
  have h6 : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp h5
  have h7 : r ≤ e := Nat.le_of_dvd (by omega) h1
  omega

lemma p186_main (a : ℤ) (ha : a ≠ 0) (e : ℕ) (he : 1 ≤ e)
    (hrad : ∀ p ∈ e.primeFactors, (p : ℤ) ∣ a) (α : ℝ) (hα : 0 < α) : Supply 1 a e α := by
  intro ε hε
  obtain ⟨C, hC⟩ := ACarmichael.supply_every_alpha a ha α hα
  have hlo := (isLittleO_log_rpow_rpow_atTop C hε).bound (c := 1) one_pos
  filter_upwards [hC, hlo, eventually_gt_atTop (1 : ℝ), eventually_ge_atTop ((e : ℝ) ^ 2)]
    with x hx1 hx2 hx3 hx4
  have hlog : 0 < Real.log x := Real.log_pos hx3
  have hxpos : 0 < x := by linarith
  have hx2' : Real.log x ^ C ≤ x ^ ε := by
    have := hx2
    rw [norm_of_nonneg (Real.rpow_nonneg hlog.le _), norm_of_nonneg (Real.rpow_nonneg hxpos.le _),
      one_mul] at this
    exact this
  have hpow : x ^ (1 - ε) ≤ x / Real.log x ^ C := by
    rw [Real.rpow_sub hxpos, Real.rpow_one]
    exact div_le_div_of_nonneg_left hxpos.le (Real.rpow_pos_of_pos hlog C) hx2'
  have hesq : (e : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hx4
  have hset : {p : ℕ | p.Prime ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x ∧
        ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α} =
      {p : ℕ | p.Prime ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x ∧
        (∀ q ∈ (((1 : ℕ) : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α) ∧
        Int.gcd (((1 : ℕ) : ℤ) * p - a) e = 1} := by
    ext p
    simp only [Set.mem_setOf_eq, Nat.cast_one, one_mul]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      have := p186_gcd a e he hrad p h1 (by
        have : (e : ℝ) < p := lt_of_le_of_lt hesq h2
        exact_mod_cast this)
      simpa using this
    · rintro ⟨h1, h2, h3, h4, _⟩
      exact ⟨h1, h2, h3, h4⟩
  have : supplyCount 1 a e α x = {p : ℕ | p.Prime ∧ Real.sqrt x < p ∧ (p : ℝ) ≤ x ∧
        ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ α}.ncard := by
    rw [hset]; rfl
  rw [this]
  exact hpow.trans hx1

theorem p186_published_supply_main (a : ℤ) (ha : a ≠ 0) (e : ℕ) (he : 1 ≤ e)
    (hrad : ∀ p ∈ e.primeFactors, (p : ℤ) ∣ a) :
    (∀ α : ℝ, (2961 : ℝ) / 10000 ≤ α → α < 1 → Supply 1 a e α) ∧
    (0 < a → ∀ α : ℝ, lichtmanExp < α → α < 1 → Supply 1 a e α) := by
  refine ⟨fun α h1 _ => p186_main a ha e he hrad α (by linarith), fun _ α h1 _ => ?_⟩
  have : 0 < lichtmanExp := by unfold lichtmanExp; positivity
  exact p186_main a ha e he hrad α (by linarith)

end ABCarmichael

theorem solution (a : ℤ) (ha : a ≠ 0) (e : ℕ) (he : 1 ≤ e)
    (hrad : ∀ p ∈ e.primeFactors, (p : ℤ) ∣ a) :
    (∀ α : ℝ, (2961 : ℝ) / 10000 ≤ α → α < 1 → ABCarmichael.Supply 1 a e α) ∧
    (0 < a → ∀ α : ℝ, ABCarmichael.lichtmanExp < α → α < 1 → ABCarmichael.Supply 1 a e α) :=
  ABCarmichael.p186_published_supply_main a ha e he hrad
