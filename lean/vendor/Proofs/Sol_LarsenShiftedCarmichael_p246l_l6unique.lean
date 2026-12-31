/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246l_l6unique`, Prove2Me theorem 2c0235df-cf74-5b4a-83f6-dfce256bda04
  https://prove2.me/theorems/2c0235df-cf74-5b4a-83f6-dfce256bda04
Submission d02b0a87-6430-4e40-9bce-8655392fbffb by vincentmele,
  submitted 2026-12-29 16:50 UTC, accepted 2026-12-29 16:51 UTC.
Statement by vincentmele, published 2026-12-29 16:48 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 16:51 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246l_l6unique`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_Namespaces2
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_Page
import Definitions.Def_HughesCSP_LeanLabBV_PNTPort_DirichletZF_ZeroFreeReal
import Theorems.Thm_HughesCSP_LeanLabBV_PNTPort_DirichletZF_one_exceptional

open HughesCSP HughesCSP.LeanLabBV.PNTPort.DirichletZF

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246l_l6unique :
    ∃ c₅ K : ℝ, 0 < c₅ ∧ 0 ≤ K ∧
      ∀ (q q' : ℕ) [NeZero q] [NeZero q'] (χ : DirichletCharacter ℂ q)
        (χ' : DirichletCharacter ℂ q'), χ.IsPrimitive → χ'.IsPrimitive → χ ≠ 1 → χ' ≠ 1 →
        ∀ β β' : ℝ, DirichletCharacter.LFunction χ (β : ℂ) = 0 →
          DirichletCharacter.LFunction χ' (β' : ℂ) = 0 →
          1 - c₅ / (Real.log ((q : ℝ) * q') + K) ≤ β →
          1 - c₅ / (Real.log ((q : ℝ) * q') + K) ≤ β' → q = q' := by
  obtain ⟨c5, hc5, -, H⟩ := HughesCSP.LeanLabBV.PNTPort.DirichletZF.one_exceptional
  have hZ := HughesCSP.LeanLabBV.PNTPort.DirichletZF.one_le_Z
  have hZ' : (0 : ℝ) < Z := by linarith
  refine ⟨c5, Real.log (6 * Z), hc5, Real.log_nonneg (by linarith), ?_⟩
  intro q q' _ _ χ χ' hp hp' h1 h1' β β' hL hL' hb hb'
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq' : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hd1 : q ∣ q * q' := dvd_mul_right q q'
  have hd2 : q' ∣ q * q' := dvd_mul_left q' q
  set M := DirichletCharacter.changeLevel hd1 χ with hM
  set M' := DirichletCharacter.changeLevel hd2 χ' with hM'
  have hM1 : M ≠ 1 := fun h => h1 ((DirichletCharacter.changeLevel_eq_one_iff hd1).mp h)
  have hM1' : M' ≠ 1 := fun h => h1' ((DirichletCharacter.changeLevel_eq_one_iff hd2).mp h)
  have hLM : DirichletCharacter.LFunction M (β : ℂ) = 0 := by
    rw [hM, DirichletCharacter.LFunction_changeLevel hd1 χ (Or.inl h1), hL, zero_mul]
  have hLM' : DirichletCharacter.LFunction M' (β' : ℂ) = 0 := by
    rw [hM', DirichletCharacter.LFunction_changeLevel hd2 χ' (Or.inl h1'), hL', zero_mul]
  have hBt : Real.log (Bt (q * q') 0) = Real.log ((q : ℝ) * q') + Real.log (6 * Z) := by
    unfold Bt
    have : (2 * ((q * q' : ℕ) : ℝ) * (|(0 : ℝ)| + 3) * Z) = ((q : ℝ) * q') * (6 * Z) := by
      push_cast; simp; ring
    rw [this, Real.log_mul (by positivity) (by positivity)]
  have hnn : 0 ≤ c5 / (Real.log ((q : ℝ) * q') + Real.log (6 * Z)) := by
    apply div_nonneg hc5.le
    have : 0 ≤ Real.log ((q : ℝ) * q') :=
      Real.log_nonneg (by
        have : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        have : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
        nlinarith)
    have : 0 ≤ Real.log (6 * Z) := Real.log_nonneg (by linarith)
    linarith
  have hEq : M = M' := by
    apply H (q * q') M M' hM1 hM1' (β : ℂ) (β' : ℂ) hLM hLM'
    · rw [hBt]; simpa using hb
    · rw [hBt]; simpa using hnn
    · rw [hBt]; simpa using hb'
    · rw [hBt]; simpa using hnn
  have hc : M.conductor = M'.conductor := by rw [hEq]
  rw [hM, hM', DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
    (DirichletCharacter.isPrimitive_def χ).mp hp, (DirichletCharacter.isPrimitive_def χ').mp hp'] at hc
  exact hc
