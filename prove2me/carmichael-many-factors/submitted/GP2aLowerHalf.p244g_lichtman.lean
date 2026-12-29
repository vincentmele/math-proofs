import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_ABCarmichael_lichtman_theorem_1_1
import Theorems.Thm_GP2aLowerHalf_p244g_asym

open GP2aLowerHalf

/-- An integer `m ≤ n` all of whose prime factors are at most `z` divides `L_z^{⌊log₂ n⌋}`. -/
private lemma smooth_dvd (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (z : ℝ) (hz0 : 0 ≤ z)
    (hz : ∀ q ∈ m.primeFactors, (q : ℝ) ≤ z) : m ∣ lcmUpTo z ^ Nat.log 2 n := by
  have hL0 : lcmUpTo z ≠ 0 := Nat.lcmUpto_ne_zero _
  rw [← Nat.factorization_le_iff_dvd (by omega) (pow_ne_zero _ hL0), Finsupp.le_def]
  intro q
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hq : q ∈ m.primeFactors
  · have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqz : q ≤ ⌊z⌋₊ := Nat.le_floor (hz q hq)
    have hL : 1 ≤ (lcmUpTo z).factorization q := by
      unfold lcmUpTo
      rw [Nat.factorization_lcmUpto _ hqp]
      exact Nat.le_log_of_pow_le hqp.one_lt (by rw [pow_one]; exact hqz)
    have hv : m.factorization q ≤ Nat.log 2 n := by
      apply Nat.le_log_of_pow_le one_lt_two
      have h1 : q ^ m.factorization q ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m q)
      have h2 : 2 ^ m.factorization q ≤ q ^ m.factorization q := Nat.pow_le_pow_left hqp.two_le _
      omega
    calc m.factorization q ≤ Nat.log 2 n := hv
      _ = Nat.log 2 n * 1 := (mul_one _).symm
      _ ≤ Nat.log 2 n * (lcmUpTo z).factorization q := Nat.mul_le_mul_left _ hL
  · have : m.factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hq
    rw [this]; exact Nat.zero_le _

private lemma lichtman_lt : ABCarmichael.lichtmanExp < 3 / 10 := by
  unfold ABCarmichael.lichtmanExp
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hs : (1.6 : ℝ) < Real.sqrt (Real.exp 1) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Lichtman's theorem at `x = Y/2` as a set of controllers: at least `Y^{24/25}` primes `p ∈ (Y/2, Y]` with
`P⁺(p − 1) ≤ Y^{3/10}`, each with `p − 1 ∣ L_{Y^{3/10}}^{⌊log₂ Y⌋}`. -/
theorem solution :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧
        (p - 1) ∣ lcmUpTo (Y ^ (3 / 10 : ℝ)) ^ Nat.log 2 ⌊Y⌋₊) ∧
      Y ^ (24 / 25 : ℝ) ≤ P.card := by
  classical
  obtain ⟨C, c₀, x₀, hC, hc₀, hL⟩ := ABCarmichael.lichtman_theorem_1_1 1 one_pos (3 / 10) lichtman_lt
  obtain ⟨-, asym2, -⟩ := p244g_asym
  have hC0 : 0 < C := by linarith
  have hc₀' : c₀ ≠ 0 := hc₀.ne'
  have hK0 : 0 < 2 / c₀ := div_pos two_pos hc₀
  obtain ⟨T, hT1, hT⟩ := asym2 ((2 / c₀) ^ (1 / C)) (1 / (25 * C)) (div_pos one_pos (by linarith))
  refine ⟨max (max (2 * x₀) T) 4, fun Y hY => ?_⟩
  obtain ⟨⟨hYx, hYT⟩, hY4⟩ := by simpa only [max_le_iff] using hY
  have hY0 : 0 < Y := by linarith
  set P : Finset ℕ := (Finset.Iic ⌊Y⌋₊).filter fun p : ℕ => p.Prime ∧ Y / 2 < p ∧ (p : ℝ) ≤ Y ∧
    ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ (Y / 2) ^ (3 / 10 : ℝ) with hP
  refine ⟨P, fun p hp => ?_, ?_⟩
  · simp only [hP, Finset.mem_filter] at hp
    obtain ⟨hpY, hpp, hp2, hpY', hpq⟩ := hp
    have hsq : Real.sqrt Y ≤ Y / 2 := by
      calc Real.sqrt Y ≤ Real.sqrt ((Y / 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Y / 2 := Real.sqrt_sq (by linarith)
    refine ⟨hpp, lt_of_le_of_lt hsq hp2, hpY', ?_⟩
    have hp1 : 1 ≤ p - 1 := by have := hpp.two_le; omega
    have hpn : p - 1 ≤ ⌊Y⌋₊ := le_trans (Nat.sub_le p 1) (Finset.mem_Iic.1 hpY)
    refine smooth_dvd (p - 1) ⌊Y⌋₊ hp1 hpn _ (Real.rpow_nonneg hY0.le _) fun q hq => ?_
    exact le_trans (hpq q hq) (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
  · -- Lichtman's set is contained in `P`
    have hx := hL (Y / 2) (by linarith)
    have hsub : {p : ℕ | p.Prime ∧ Y / 2 < p ∧ (p : ℝ) ≤ 2 * (Y / 2) ∧
        ∀ q ∈ ((p : ℤ) - 1).natAbs.primeFactors, (q : ℝ) ≤ (Y / 2) ^ (3 / 10 : ℝ)} ⊆ (↑P : Set ℕ) := by
      intro p hp
      obtain ⟨hpp, hp2, hpY, hpq⟩ := hp
      have hpY' : (p : ℝ) ≤ Y := by linarith
      have hnat : ((p : ℤ) - 1).natAbs = p - 1 := by
        have := Int.natAbs_natCast_sub_natCast_of_ge (show 1 ≤ p from hpp.one_lt.le)
        rwa [Nat.cast_one] at this
      rw [hnat] at hpq
      simp only [Finset.mem_coe, hP, Finset.mem_filter, Finset.mem_Iic]
      exact ⟨Nat.le_floor hpY', hpp, hp2, hpY', hpq⟩
    have hcard := Set.ncard_le_ncard hsub P.finite_toSet
    rw [Set.ncard_coe_finset] at hcard
    have hcard' : c₀ * (Y / 2) / Real.log (Y / 2) ^ C ≤ P.card := le_trans hx (by exact_mod_cast hcard)
    -- `c₀ (Y/2)/(log (Y/2))^C ≥ Y^{24/25}`
    have hl2 : 0 < Real.log (Y / 2) := Real.log_pos (by linarith)
    have hlY : Real.log (Y / 2) ≤ Real.log Y := Real.log_le_log (by linarith) (by linarith)
    have hlYC : Real.log (Y / 2) ^ C ≤ Real.log Y ^ C := Real.rpow_le_rpow hl2.le hlY hC0.le
    have hlY0 : 0 ≤ Real.log Y := le_trans hl2.le hlY
    have hTY := hT Y hYT
    have hK : (2 / c₀) * Real.log Y ^ C ≤ Y ^ (1 / 25 : ℝ) := by
      have hKC : 0 ≤ (2 / c₀) ^ (1 / C) := Real.rpow_nonneg hK0.le _
      have h1 := Real.rpow_le_rpow (mul_nonneg hKC hlY0) hTY hC0.le
      rw [Real.mul_rpow hKC hlY0, ← Real.rpow_mul hK0.le, ← Real.rpow_mul hY0.le,
        one_div_mul_cancel hC0.ne', Real.rpow_one] at h1
      have e : 1 / (25 * C) * C = 1 / 25 := by field_simp
      rwa [e] at h1
    have hpos : 0 < Real.log (Y / 2) ^ C := Real.rpow_pos_of_pos hl2 C
    have hY125 : 0 < Y ^ (1 / 25 : ℝ) := Real.rpow_pos_of_pos hY0 _
    have hsplit : Y ^ (24 / 25 : ℝ) * Y ^ (1 / 25 : ℝ) = Y := by
      rw [← Real.rpow_add hY0]; norm_num
    have hmain : Y ^ (24 / 25 : ℝ) ≤ c₀ * (Y / 2) / Real.log (Y / 2) ^ C := by
      rw [le_div_iff₀ hpos]
      have h1 : Y ^ (24 / 25 : ℝ) * Real.log (Y / 2) ^ C ≤ Y ^ (24 / 25 : ℝ) * Real.log Y ^ C :=
        mul_le_mul_of_nonneg_left hlYC (Real.rpow_nonneg hY0.le _)
      have h2 : Y ^ (24 / 25 : ℝ) * ((2 / c₀) * Real.log Y ^ C) ≤ Y ^ (24 / 25 : ℝ) * Y ^ (1 / 25 : ℝ) :=
        mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hY0.le _)
      rw [hsplit] at h2
      have hcc : c₀ / 2 * (2 / c₀) = 1 := by field_simp
      have h3 : Y ^ (24 / 25 : ℝ) * Real.log Y ^ C = c₀ / 2 * (Y ^ (24 / 25 : ℝ) * ((2 / c₀) * Real.log Y ^ C)) := by
        linear_combination (-(Y ^ (24 / 25 : ℝ) * Real.log Y ^ C)) * hcc
      have h4 : c₀ / 2 * (Y ^ (24 / 25 : ℝ) * ((2 / c₀) * Real.log Y ^ C)) ≤ c₀ / 2 * Y :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      linarith
    linarith
