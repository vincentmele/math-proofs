import Mathlib

theorem solution (Y B ε : ℝ) (hY : 1 < Y) (hB : 2 < B) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (κ R m n' : ℕ) (D φ : ℝ) (hφ : 0 < φ) (hφD : φ ≤ D) (hκR : κ ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hn : Y ^ (1 - 1 / B - ε / 2) * R ≤ n') (h2 : 8 * (κ : ℝ) ≤ ε * R)
    (h3 : Real.log (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) ≤ ε / 8 * R * Real.log Y) :
    Y ^ ((1 - 1 / B - ε) * (R : ℝ)) ≤
      1 / (10 * φ * ((κ : ℝ) + 1) * Real.sqrt m) * 2 ^ κ * (((m : ℝ) / n')⁻¹) ^ (R - κ) := by
  have hY0 : 0 < Y := by linarith
  have hlam : 0 < Real.log Y := Real.log_pos hY
  set t : ℝ := 1 - 1 / B - ε / 2 with ht
  have hB1 : 1 / B < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hB2 : 0 < 1 / B := by positivity
  have ht0 : 0 < t := by rw [ht]; linarith
  have ht1 : t ≤ 1 := by rw [ht]; linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmR' : (m : ℝ) ≤ R := by exact_mod_cast hmR
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le hm0 hmR'
  have hYt1 : 1 ≤ Y ^ t := Real.one_le_rpow hY.le ht0.le
  have hn0 : (0 : ℝ) < n' := lt_of_lt_of_le (by positivity) hn
  have h1 : Y ^ t ≤ n' / R := by rw [le_div_iff₀ hR0]; exact hn
  have h1' : (n' : ℝ) / R ≤ n' / m :=
    div_le_div_of_nonneg_left hn0.le hm0 hmR'
  have hinv : ((m : ℝ) / n')⁻¹ = n' / m := inv_div _ _
  have hpow : (Y ^ t) ^ (R - κ) ≤ (((m : ℝ) / n')⁻¹) ^ (R - κ) := by
    rw [hinv]
    exact pow_le_pow_left₀ (by linarith) (h1.trans h1') _
  have h2k : (1 : ℝ) ≤ 2 ^ κ := one_le_pow₀ (by norm_num)
  set A : ℝ := 10 * D * ((κ : ℝ) + 1) * Real.sqrt R with hA
  have hD0 : 0 < D := lt_of_lt_of_le hφ hφD
  have hA0 : 0 < A := by positivity
  have hsR : Real.sqrt m ≤ Real.sqrt R := Real.sqrt_le_sqrt hmR'
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hp : 1 / A ≤ 1 / (10 * φ * ((κ : ℝ) + 1) * Real.sqrt m) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [hA]
    gcongr
  -- the key inequality
  have hAexp : A ≤ Real.exp (ε / 8 * R * Real.log Y) := by
    calc A = Real.exp (Real.log A) := (Real.exp_log hA0).symm
      _ ≤ _ := Real.exp_le_exp.2 h3
  have hRκ : ((R - κ : ℕ) : ℝ) = (R : ℝ) - κ := by rw [Nat.cast_sub hκR]
  have hYpow : (Y ^ t) ^ (R - κ) = Real.exp (Real.log Y * (t * (R - κ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, Real.rpow_def_of_pos hY0, hRκ]
  have hexpo : Real.log Y * ((1 - 1 / B - ε) * (R : ℝ)) + ε / 8 * R * Real.log Y ≤
      Real.log Y * (t * ((R : ℝ) - κ)) := by
    have hk8 : (κ : ℝ) ≤ ε * R / 8 := by linarith
    have hc : (t * ((R : ℝ) - κ)) ≥ (t - ε / 8) * R := by
      have : t * κ ≤ ε * R / 8 := by
        calc t * κ ≤ 1 * κ := by gcongr
          _ ≤ ε * R / 8 := by linarith
      linarith
    have hc2 : (1 - 1 / B - ε) * (R : ℝ) + ε / 8 * R ≤ t * ((R : ℝ) - κ) := by
      have : (1 - 1 / B - ε) * (R : ℝ) + ε / 8 * R = (t - 3 * ε / 8) * R := by rw [ht]; ring
      rw [this]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left hc2 hlam.le
    linarith
  have key : A * Y ^ ((1 - 1 / B - ε) * (R : ℝ)) ≤ (Y ^ t) ^ (R - κ) := by
    rw [hYpow, Real.rpow_def_of_pos hY0]
    calc A * Real.exp (Real.log Y * ((1 - 1 / B - ε) * (R : ℝ)))
        ≤ Real.exp (ε / 8 * R * Real.log Y) * Real.exp (Real.log Y * ((1 - 1 / B - ε) * (R : ℝ))) := by
          gcongr
      _ = Real.exp (Real.log Y * ((1 - 1 / B - ε) * (R : ℝ)) + ε / 8 * R * Real.log Y) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hexpo
  have hY1 : Y ^ ((1 - 1 / B - ε) * (R : ℝ)) ≤ 1 / A * (Y ^ t) ^ (R - κ) := by
    have e : 1 / A * (Y ^ t) ^ (R - κ) = (Y ^ t) ^ (R - κ) / A := by ring
    rw [e, le_div_iff₀ hA0]
    linarith [key]
  calc Y ^ ((1 - 1 / B - ε) * (R : ℝ)) ≤ 1 / A * (Y ^ t) ^ (R - κ) := hY1
    _ ≤ 1 / (10 * φ * ((κ : ℝ) + 1) * Real.sqrt m) * 1 * (((m : ℝ) / n')⁻¹) ^ (R - κ) := by
        rw [mul_one]; gcongr
    _ ≤ 1 / (10 * φ * ((κ : ℝ) + 1) * Real.sqrt m) * 2 ^ κ * (((m : ℝ) / n')⁻¹) ^ (R - κ) := by
        gcongr
