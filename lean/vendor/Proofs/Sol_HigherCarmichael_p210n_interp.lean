/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210n_interp`, Prove2Me theorem f42ae864-9c9d-53c1-a889-a2d977941bbe
  https://prove2.me/theorems/f42ae864-9c9d-53c1-a889-a2d977941bbe
Submission 56475bd7-8380-4dfb-a868-f6348c6e7ce5 by vincentmele,
  submitted 2026-12-24 17:26 UTC, accepted 2026-12-24 17:27 UTC.
Statement by vincentmele, published 2026-12-24 17:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210n_interp`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology

namespace HigherCarmichael

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_p210n_interp (Q : ℕ → Prop) (a κ e : ℝ) (ha : 0 < a) (hκ : 0 < κ) (he : 0 < e)
    (h : ∀ᶠ x : ℝ in atTop, ∃ m : ℕ, x ^ a ≤ (m : ℝ) ∧ (m : ℝ) ≤ x ^ a + 1 ∧
      ∃ F : Finset ℕ, (∀ n ∈ F, Q n ∧ (n : ℝ) ≤ x ^ (e * m)) ∧ x ^ (κ * m) ≤ (F.card : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (κ / e - ε) ≤ ({n : ℕ | Q n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by
  have hθ : ∀ᶠ x : ℝ in atTop, κ / (e * ε) ≤ x ^ a :=
    (tendsto_rpow_atTop ha).eventually_ge_atTop _
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 (h.and (hθ.and ((eventually_ge_atTop (3 : ℝ)).and
    (Real.tendsto_log_atTop.eventually_ge_atTop 1))))
  set f : ℝ → ℝ := fun x => e * (x ^ a + 1) * Real.log x with hf
  have hftend : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop ha).const_mul_atTop he)
    filter_upwards [eventually_ge_atTop x₁] with x hx
    obtain ⟨_, _, h3, hl⟩ := hx₁ x hx
    have h2 : 0 < x ^ a := Real.rpow_pos_of_pos (by linarith) _
    simp only [hf]
    have : x ^ a ≤ (x ^ a + 1) * Real.log x := by nlinarith
    nlinarith
  have hfpos : 0 < f x₁ := by
    obtain ⟨_, _, h3, hl⟩ := hx₁ x₁ le_rfl
    have h2 : 0 < x₁ ^ a := Real.rpow_pos_of_pos (by linarith) _
    simp only [hf]
    positivity
  filter_upwards [eventually_ge_atTop (Real.exp (f x₁))] with T hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlogT : f x₁ ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).2 hT
  obtain ⟨X₂, hX₂1, hX₂2⟩ := ((hftend.eventually_ge_atTop (Real.log T)).and
    (eventually_ge_atTop x₁)).exists
  have hcont : ContinuousOn f (Set.Icc x₁ X₂) := by
    have hlog : ContinuousOn Real.log (Set.Icc x₁ X₂) :=
      Real.continuousOn_log.mono (fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have := (hx₁ x hx.1).2.2.1; intro h0; linarith)
    have h2 : ContinuousOn (fun x : ℝ => x ^ a) (Set.Icc x₁ X₂) :=
      continuousOn_id.rpow_const (fun x _ => Or.inr ha.le)
    exact (continuousOn_const.mul (h2.add continuousOn_const)).mul hlog
  obtain ⟨x, ⟨hxa, hxb⟩, hxf⟩ := intermediate_value_Icc hX₂2 hcont ⟨hlogT, hX₂1⟩
  obtain ⟨⟨m, hm1, hm2, F, hF, hFc⟩, hθx, h3x, hlx⟩ := hx₁ x hxa
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hy : 0 < x ^ a := Real.rpow_pos_of_pos hx0 _
  have hlogT' : Real.log T = e * (x ^ a + 1) * Real.log x := hxf.symm
  have hL0 : 0 < Real.log x := by linarith
  -- elements are at most T
  have hTe : x ^ (e * (x ^ a + 1)) = T := by
    rw [Real.rpow_def_of_pos hx0]
    have : Real.log x * (e * (x ^ a + 1)) = Real.log T := by rw [hlogT']; ring
    rw [this, Real.exp_log hTpos]
  have hfin : {n : ℕ | Q n ∧ (n : ℝ) ≤ T}.Finite :=
    (Set.finite_Iic ⌊T⌋₊).subset (fun n hn => Nat.le_floor hn.2)
  have hsub : (F : Set ℕ) ⊆ {n : ℕ | Q n ∧ (n : ℝ) ≤ T} := by
    intro n hn
    obtain ⟨hq, hle⟩ := hF n hn
    refine ⟨hq, hle.trans ?_⟩
    rw [← hTe]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
  have hcard : (F.card : ℝ) ≤ ({n : ℕ | Q n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  refine le_trans ?_ hcard
  refine le_trans ?_ hFc
  -- T^(κ/e - ε) ≤ x^(κ m)
  rw [Real.rpow_def_of_pos hTpos, Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.2
  have hk : κ ≤ e * ε * x ^ a := by
    have := (div_le_iff₀ (mul_pos he hε)).1 hθx
    linarith
  have hmy : x ^ a ≤ (m : ℝ) := hm1
  have h5 : Real.log x * (κ * x ^ a) ≤ Real.log x * (κ * m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmy hκ.le) hL0.le
  have h6 : Real.log T * (κ / e - ε) ≤ Real.log x * (κ * x ^ a) := by
    rw [hlogT']
    have e1 : e * (x ^ a + 1) * Real.log x * (κ / e - ε) =
        Real.log x * ((κ - e * ε) * (x ^ a + 1)) := by
      field_simp
    rw [e1]
    have : (κ - e * ε) * (x ^ a + 1) ≤ κ * x ^ a := by nlinarith
    exact mul_le_mul_of_nonneg_left this hL0.le
  linarith
