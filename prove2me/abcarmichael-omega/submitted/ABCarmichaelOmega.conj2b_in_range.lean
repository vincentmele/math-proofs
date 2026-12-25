import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichael_published_supply
import Theorems.Thm_ABCarmichaelOmega_whole_range_count
import Theorems.Thm_ABCarmichaelOmega_p217c_upper_exponent
open ABCarmichael

lemma p217c_log_le_two_sqrt (L : ℝ) (hL : 1 ≤ L) : Real.log L ≤ 2 * Real.sqrt L := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith) : 0 < Real.sqrt L)
  rw [Real.log_sqrt (by linarith)] at h
  linarith

lemma p217c_lichtman_lt_half : lichtmanExp < 1 / 2 := by
  unfold lichtmanExp
  have h1 : 1 ≤ Real.sqrt (Real.exp 1) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (Real.one_le_exp (by norm_num))
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

lemma p217c_lichtman_pos : 0 < lichtmanExp := by
  unfold lichtmanExp; positivity

/-- A squarefree integer with `k ≥ 2` prime factors whose prime factors `p` satisfy `p - 1 ∣ n - 1`
is a Carmichael number. -/
lemma p217c_korselt (n k : ℕ) (hk : 2 ≤ k) (hsq : Squarefree n) (hcard : n.primeFactors.card = k)
    (hp : ∀ p ∈ n.primeFactors, Int.gcd (((1 : ℕ) : ℤ) * p - 1) ((1 : ℤ) * 1) = 1 ∧
      ((Nat.lcm 1 (((1 : ℕ) : ℤ) * p - 1).natAbs : ℕ) : ℤ) ∣ (1 : ℤ) * n - 1) :
    IsABCarmichael 1 1 n := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hn1 : 1 < n := by
    rcases Nat.lt_or_ge 1 n with h | h
    · exact h
    · have : n = 1 := by omega
      subst this
      simp at hcard; omega
  refine ⟨hn1, ?_, hsq, ?_, ?_⟩
  · intro hpr
    rw [hpr.primeFactors] at hcard
    simp at hcard; omega
  · intro h
    have : (n : ℤ) = 1 := h
    omega
  · intro p hpm
    have h := (hp p hpm).2
    rw [Nat.lcm_one_left] at h
    have h2 := Int.natAbs_dvd.1 h
    simpa using h2

theorem solution (hGRH : GRHStatement) (I : Set ℝ) (hI : IsCompact I)
    (hIsub : I ⊆ Set.Ioo lichtmanExp 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ,
      (k : ℝ) * Real.log (Real.log X) / Real.log X ∈ I →
        X ^ (1 - (k : ℝ) * Real.log (Real.log X) / Real.log X - ε) ≤
          ({n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ X}.ncard : ℝ) ∧
        ({n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ X}.ncard : ℝ) ≤
          X ^ (1 - (k : ℝ) * Real.log (Real.log X) / Real.log X + ε) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun X _ k hk => absurd hk (Set.notMem_empty _)⟩
  set m := sInf I with hmdef
  set M := sSup I with hMdef
  have hmI : m ∈ I := hI.sInf_mem hne
  have hMI : M ∈ I := hI.sSup_mem hne
  have hmle : ∀ t ∈ I, m ≤ t := fun t ht => csInf_le hI.bddBelow ht
  have hleM : ∀ t ∈ I, t ≤ M := fun t ht => le_csSup hI.bddAbove ht
  have hα0m : lichtmanExp < m := (hIsub hmI).1
  have hM1 : M < 1 := (hIsub hMI).2
  have hmM : m ≤ M := hmle M hMI
  have hlp := p217c_lichtman_pos
  have hlh := p217c_lichtman_lt_half
  have hm0 : 0 < m := lt_trans hlp hα0m
  -- the exponent α of the supply
  set α : ℝ := (lichtmanExp + min m (1 / 2)) / 2 with hαdef
  have hmin : lichtmanExp < min m (1 / 2) := lt_min hα0m hlh
  have hαlo : lichtmanExp < α := by rw [hαdef]; linarith
  have hαm : α < m := by
    have := min_le_left m (1 / 2 : ℝ); rw [hαdef]; linarith
  have hαh : α < 1 / 2 := by
    have := min_le_right m (1 / 2 : ℝ); rw [hαdef]; linarith
  have hα0 : 0 < α := lt_trans hlp hαlo
  have hS0 := (ABCarmichael.published_supply 1 one_ne_zero 1 le_rfl (by simp)).2 one_pos α hαlo
    (by linarith)
  have hS : Supply 1 1 ((1 : ℤ) * 1).natAbs α := by simpa using hS0
  set η : ℝ := 1 - M with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  set ε' : ℝ := min ε (m - α) with hε'def
  have hε' : 0 < ε' := lt_min hε (by linarith)
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hαεη : α + ε' ≤ 1 - η := by
    have := min_le_right ε (m - α)
    rw [hηdef]; linarith
  obtain ⟨X₁, hX₁⟩ := ABCarmichaelOmega.whole_range_count hGRH 1 le_rfl 1 1 1 one_ne_zero one_ne_zero
    one_ne_zero 1 le_rfl (by simp) α hα0 hαh hS ε' hε' η hη hαεη
  obtain ⟨X₂, hX₂⟩ := ABCarmichaelOmega.p217c_upper_exponent m hm0 ε hε
  refine ⟨max (max X₁ X₂) (Real.exp (max (16 / m ^ 2) 2)), fun X hX k hk => ?_⟩
  have hXa : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXb : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXc : Real.exp (max (16 / m ^ 2) 2) ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXc
  set L := Real.log X with hLdef
  set Λ := Real.log L with hΛdef
  have hLM : max (16 / m ^ 2) 2 ≤ L := (Real.le_log_iff_exp_le hX0).2 hXc
  have hL16 : 16 / m ^ 2 ≤ L := le_trans (le_max_left _ _) hLM
  have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hLM
  have hLpos : 0 < L := by linarith
  have hΛpos : 0 < Λ := Real.log_pos (by linarith)
  have hX1 : 1 ≤ X := by
    have : L ≤ X := Real.log_le_self hX0.le
    linarith
  have hδm := hmle _ hk
  have hδM := hleM _ hk
  -- k ≥ 2
  have hkreal : m * L / Λ ≤ k := by
    rw [div_le_iff₀ hΛpos]
    have := hδm
    rw [le_div_iff₀ hLpos] at this
    exact this
  have hk2 : 2 ≤ k := by
    have h1 : (4 : ℝ) / m ≤ Real.sqrt L := by
      calc (4 : ℝ) / m = Real.sqrt ((4 / m) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt (by
            have : (4 / m) ^ 2 = 16 / m ^ 2 := by field_simp; norm_num
            rw [this]; exact hL16)
    have h2 := p217c_log_le_two_sqrt L (by linarith)
    have h3 : 2 * Λ ≤ m * L := by
      have h4 : 4 ≤ m * Real.sqrt L := by
        rw [div_le_iff₀ hm0] at h1; linarith
      have h5 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg L]
    have h6 : (2 : ℝ) ≤ m * L / Λ := by rw [le_div_iff₀ hΛpos]; linarith
    have h7 : (2 : ℝ) ≤ k := h6.trans hkreal
    exact_mod_cast h7
  constructor
  · -- the lower bound
    have hpos : 0 < L / Λ := by positivity
    have hR1 : (α + ε') * (L / Λ) ≤ k := by
      have h1 : α + ε' ≤ (k : ℝ) * Λ / L := le_trans (by
        have := min_le_right ε (m - α); linarith) hδm
      calc (α + ε') * (L / Λ) ≤ ((k : ℝ) * Λ / L) * (L / Λ) := mul_le_mul_of_nonneg_right h1 hpos.le
        _ = k := by field_simp
    have hR2 : (k : ℝ) ≤ (1 - η) * (L / Λ) := by
      have h1 : (k : ℝ) * Λ / L ≤ 1 - η := by rw [hηdef]; linarith
      calc (k : ℝ) = ((k : ℝ) * Λ / L) * (L / Λ) := by field_simp
        _ ≤ (1 - η) * (L / Λ) := mul_le_mul_of_nonneg_right h1 hpos.le
    have h := hX₁ X hXa k hR1 hR2
    have hsub : {n : ℕ | Squarefree n ∧ (n : ℝ) ≤ X ∧ n.primeFactors.card = k ∧
          ∀ p ∈ n.primeFactors, Int.gcd (((1 : ℕ) : ℤ) * p - 1) ((1 : ℤ) * 1) = 1 ∧
            ((Nat.lcm 1 (((1 : ℕ) : ℤ) * p - 1).natAbs : ℕ) : ℤ) ∣ (1 : ℤ) * n - 1} ⊆
        {n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ X} := by
      intro n hn
      obtain ⟨hsq, hnX, hcard, hp⟩ := hn
      exact ⟨p217c_korselt n k hk2 hsq hcard hp, hcard, hnX⟩
    have hfin : {n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ X}.Finite := by
      apply Set.Finite.subset (Finset.range (⌊X⌋₊ + 1)).finite_toSet
      intro n hn
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le ((Nat.le_floor_iff hX0.le).2 hn.2.2)
    have hncard := Set.ncard_le_ncard hsub hfin
    have hncardR : (({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ X ∧ n.primeFactors.card = k ∧
          ∀ p ∈ n.primeFactors, Int.gcd (((1 : ℕ) : ℤ) * p - 1) ((1 : ℤ) * 1) = 1 ∧
            ((Nat.lcm 1 (((1 : ℕ) : ℤ) * p - 1).natAbs : ℕ) : ℤ) ∣ (1 : ℤ) * n - 1}.ncard : ℕ) : ℝ) ≤
        ({n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ X}.ncard : ℝ) := by
      exact_mod_cast hncard
    refine le_trans ?_ (le_trans h hncardR)
    apply Real.rpow_le_rpow_of_exponent_le hX1
    linarith
  · -- the upper bound
    have h := hX₂ X hXb k hδm (by linarith)
    have hsub : {n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ X} ⊆
        {n : ℕ | (n : ℝ) ≤ X ∧ k ≤ n.primeFactors.card} := by
      intro n hn
      exact ⟨hn.2.2, hn.2.1.ge⟩
    have hfin : {n : ℕ | (n : ℝ) ≤ X ∧ k ≤ n.primeFactors.card}.Finite := by
      apply Set.Finite.subset (Finset.range (⌊X⌋₊ + 1)).finite_toSet
      intro n hn
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le ((Nat.le_floor_iff hX0.le).2 hn.1)
    have hncard := Set.ncard_le_ncard hsub hfin
    have hncardR : ({n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ X}.ncard : ℝ) ≤
        ({n : ℕ | (n : ℝ) ≤ X ∧ k ≤ n.primeFactors.card}.ncard : ℝ) := by exact_mod_cast hncard
    exact hncardR.trans h
