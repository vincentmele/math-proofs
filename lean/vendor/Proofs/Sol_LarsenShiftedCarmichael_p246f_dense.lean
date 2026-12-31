/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_dense`, Prove2Me theorem f7e753a7-6fc8-5cd1-bd9f-3aed4d044b1d
  https://prove2.me/theorems/f7e753a7-6fc8-5cd1-bd9f-3aed4d044b1d
Submission c30b7546-4365-445e-9216-f4295bd833de by vincentmele,
  submitted 2026-12-30 04:50 UTC, accepted 2026-12-30 04:53 UTC.
Statement by vincentmele, published 2026-12-30 04:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:53 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_dense`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

/-!
**The scales are dense on a logarithmic scale** (`p246f_dense`), for the PROPOSED CORRECTED statement:
the hypothesis `ι ≤ 1` of the stub is replaced by `ι ≤ 1/1000`. As stubbed (with `ι ≤ 1`) the statement is false:
`Real.log` is `log |·|`, so `Nf y` may be negative, and at `ι = 1` the power `Nf y ^ ι = Nf y` is then negative
and no natural `J'` has `J' ≤ Nf y ^ ι` (instance `θ = 1/4`, `θ' = 1/2`, `ι = 1`, `H = 1`, `y₁ = 2`,
`Jf y = ⌈y⌉₊`, `Pf y = 2`, `Nf y = −exp y`). For `ι ≤ 1/1000` the power is `≥ exp(ι log |Nf y|)/2` in every case
(`cos(ιπ) ≥ 1/2`), and that is all the proof uses (`P246fDense.core` takes it, with any constant `κ ∈ (0, 1]` in
place of `1/2`, as a hypothesis).

Proof. Write `f(y, j) = (2HJ(y) + (1 + 2ι)j) log P(y)` (the log of the scale `s(y, j)`), `A(y) = J(y)²` and
`B(y) = ⌊N(y)^ι⌋₊`. With `g = 3200 y^θ log y` and `G = ι y^{θ'} log y / 100`, the elementary domination
`log C₁ − log κ + 2 log y + g ≤ G` (`C₁ = 56(2H + 3) + 1`) holds for `y ≥ y₀`, explicit (`dom`: it reduces to
`y^{θ'−θ} ≥ 100(3202 + 2C)/ι`). It gives `C₁ y² e^g ≤ κ e^G`, hence for `y ≥ y₀` (`step`):
(R) `J(y)² ≤ e^g ≤ κ e^G ≤ N(y)^ι`, so `A(y) ≤ B(y)`; and
(O) `f(2y, A(2y)) ≤ (2H + 3) e^g · 28y² ≤ (κ e^G − 1) log 2 ≤ f(y, B(y))`: the bottom of the scale `2y` lies
below the top of the scale `y`.
For `log X ≥ f(y₀, A(y₀))` an induction along `y_k = 2^k y₀` finds a scale `y` with
`f(y, A(y)) ≤ log X ≤ f(y, B(y))` (the tops `f(y_k, B(y_k)) ≥ y_k/2` are unbounded); the largest `J' ≤ B(y)` with
`f(y, J') ≤ log X` (`Nat.findGreatest`) has `J' ≥ A(y) ≥ y ≥ 1/η`, and either `J' = B(y)` or
`log X < f(y, J' + 1) ≤ (1 + 1/J') f(y, J') ≤ (1 + η) f(y, J')`.
-/

namespace P246fDense

/-- Elementary domination: `C + 2 log y + 3200 y^θ log y ≤ ι y^{θ'} log y / 100` for all large `y`. -/
private lemma dom (θ θ' ι C : ℝ) (hθ : 0 < θ) (hθθ' : θ < θ') (hι : 0 < ι) (hC : 0 ≤ C) (y₁ : ℝ) :
    ∃ y₀ : ℝ, y₁ ≤ y₀ ∧ 2 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      C + 2 * Real.log y + 3200 * y ^ θ * Real.log y ≤ ι * (y ^ θ' * Real.log y / 100) := by
  have hTpos : 0 < 100 * (3202 + 2 * C) / ι := div_pos (by linarith) hι
  have hδ : 0 < θ' - θ := by linarith
  refine ⟨max y₁ (max 2 ((100 * (3202 + 2 * C) / ι) ^ (θ' - θ)⁻¹)), le_max_left _ _,
    le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro y hy
  have hy2 : 2 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hyT : (100 * (3202 + 2 * C) / ι) ^ (θ' - θ)⁻¹ ≤ y :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hy0 : 0 < y := by linarith
  have hq : 100 * (3202 + 2 * C) / ι ≤ y ^ (θ' - θ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hTpos.le _) hyT hδ.le
    rwa [Real.rpow_inv_rpow hTpos.le hδ.ne'] at h
  have hsplit : y ^ θ' = y ^ θ * y ^ (θ' - θ) := by
    rw [← Real.rpow_add hy0]
    congr 1
    ring
  have hp : 1 ≤ y ^ θ := Real.one_le_rpow (by linarith) hθ.le
  have hl : 1 / 2 ≤ Real.log y := by
    have h2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy2
    have := Real.log_two_gt_d9
    linarith
  have hl0 : 0 ≤ Real.log y := by linarith
  have hpl0 : Real.log y ≤ y ^ θ * Real.log y := by
    have := mul_le_mul_of_nonneg_right hp hl0
    linarith
  have hpl : 1 / 2 ≤ y ^ θ * Real.log y := by linarith
  have hcoef : 3202 + 2 * C ≤ ι * y ^ (θ' - θ) / 100 := by
    have h := mul_le_mul_of_nonneg_right hq hι.le
    have e : 100 * (3202 + 2 * C) / ι * ι = 100 * (3202 + 2 * C) := by field_simp
    linarith
  have h1 : C ≤ 2 * C * (y ^ θ * Real.log y) := by
    have := mul_le_mul_of_nonneg_left hpl hC
    linarith
  have h3 : (3202 + 2 * C) * (y ^ θ * Real.log y) ≤
      ι * y ^ (θ' - θ) / 100 * (y ^ θ * Real.log y) :=
    mul_le_mul_of_nonneg_right hcoef (by linarith)
  rw [hsplit]
  linarith

/-- The two facts at one scale `y ≥ y₀`: (R) `J(y)² ≤ N(y)^ι` and (O) the bottom of the scale `2y` is at most the top
of the scale `y`. -/
private lemma step (θ θ' ι κ : ℝ) (hθ'1 : θ' ≤ 1) (hθ1 : θ ≤ 1) (hι : 0 < ι) (hι1 : ι ≤ 1)
    (hκ : 0 < κ) (H : ℕ) (Jf Pf : ℝ → ℕ) (Nf : ℝ → ℝ) (y : ℝ) (hy2 : 2 ≤ y)
    (hJy : y ≤ (Jf y : ℝ)) (hPy : 2 ≤ Pf y) (hlJy : Real.log (Jf y) ≤ 400 * y ^ θ * Real.log y)
    (hMy : κ * Real.exp (ι * (y ^ θ' * Real.log y / 100)) ≤ Nf y ^ ι)
    (hJ2 : 2 * y ≤ (Jf (2 * y) : ℝ)) (hP2 : 2 ≤ Pf (2 * y))
    (hlP2 : Real.log (Pf (2 * y)) ≤ 7 * (2 * y) ^ θ' * Real.log (2 * y))
    (hlJ2 : Real.log (Jf (2 * y)) ≤ 400 * (2 * y) ^ θ * Real.log (2 * y))
    (hdom : Real.log (56 * (2 * (H : ℝ) + 3) + 1) - Real.log κ + 2 * Real.log y +
      3200 * y ^ θ * Real.log y ≤ ι * (y ^ θ' * Real.log y / 100)) :
    (((Jf y ^ 2 : ℕ) : ℝ) ≤ Nf y ^ ι) ∧
    (2 * H * Jf (2 * y) + (1 + 2 * ι) * ((Jf (2 * y) ^ 2 : ℕ) : ℝ)) * Real.log (Pf (2 * y)) ≤
      (2 * H * Jf y + (1 + 2 * ι) * (⌊Nf y ^ ι⌋₊ : ℝ)) * Real.log (Pf y) := by
  have hy0 : 0 < y := by linarith
  have hl0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hpθ : 0 ≤ y ^ θ := Real.rpow_nonneg hy0.le _
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hg0 : 0 ≤ 3200 * y ^ θ * Real.log y := mul_nonneg (mul_nonneg (by norm_num) hpθ) hl0
  have hC₁pos : (0 : ℝ) < 56 * (2 * (H : ℝ) + 3) + 1 := by positivity
  -- the key inequality `C₁ y² e^g ≤ κ e^G`
  have hkey : (56 * (2 * (H : ℝ) + 3) + 1) * y ^ 2 * Real.exp (3200 * y ^ θ * Real.log y) ≤
      κ * Real.exp (ι * (y ^ θ' * Real.log y / 100)) := by
    have h := Real.exp_le_exp.mpr hdom
    have e2 : Real.exp (2 * Real.log y) = y ^ 2 := by
      rw [show (2 : ℝ) * Real.log y = Real.log y + Real.log y by ring, Real.exp_add, Real.exp_log hy0]
      ring
    rw [Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_log hC₁pos, Real.exp_log hκ, e2] at h
    have h' := mul_le_mul_of_nonneg_left h hκ.le
    have e3 : κ * ((56 * (2 * (H : ℝ) + 3) + 1) / κ * y ^ 2 * Real.exp (3200 * y ^ θ * Real.log y)) =
        (56 * (2 * (H : ℝ) + 3) + 1) * y ^ 2 * Real.exp (3200 * y ^ θ * Real.log y) := by
      field_simp
    linarith
  have heg1 : 1 ≤ Real.exp (3200 * y ^ θ * Real.log y) := Real.one_le_exp hg0
  have hy2sq : 4 ≤ y ^ 2 := by
    have := mul_le_mul hy2 hy2 (by norm_num) (by linarith)
    rw [sq]
    linarith
  have hQ : 1 ≤ y ^ 2 * Real.exp (3200 * y ^ θ * Real.log y) :=
    one_le_mul_of_one_le_of_one_le (by linarith) heg1
  -- (R)
  have hJpos : (0 : ℝ) < Jf y := by linarith
  have hJexp : (Jf y : ℝ) ≤ Real.exp (400 * y ^ θ * Real.log y) := by
    calc (Jf y : ℝ) = Real.exp (Real.log (Jf y)) := (Real.exp_log hJpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlJy
  have hJsq : (Jf y : ℝ) ^ 2 ≤ Real.exp (3200 * y ^ θ * Real.log y) := by
    calc (Jf y : ℝ) ^ 2 ≤ (Real.exp (400 * y ^ θ * Real.log y)) ^ 2 := pow_le_pow_left₀ hJpos.le hJexp 2
      _ = Real.exp (400 * y ^ θ * Real.log y + 400 * y ^ θ * Real.log y) := by rw [sq, ← Real.exp_add]
      _ ≤ Real.exp (3200 * y ^ θ * Real.log y) := Real.exp_le_exp.mpr (by linarith [mul_nonneg hpθ hl0])
  have hR : (Jf y : ℝ) ^ 2 ≤ Nf y ^ ι := by
    have hC₁y : 1 ≤ (56 * (2 * (H : ℝ) + 3) + 1) * y ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    calc (Jf y : ℝ) ^ 2 ≤ Real.exp (3200 * y ^ θ * Real.log y) := hJsq
      _ ≤ (56 * (2 * (H : ℝ) + 3) + 1) * y ^ 2 * Real.exp (3200 * y ^ θ * Real.log y) :=
          le_mul_of_one_le_left (Real.exp_pos _).le hC₁y
      _ ≤ κ * Real.exp (ι * (y ^ θ' * Real.log y / 100)) := hkey
      _ ≤ Nf y ^ ι := hMy
  refine ⟨by push_cast; exact hR, ?_⟩
  -- (O): the bottom of the scale `2y`
  have hJ2pos : (0 : ℝ) < Jf (2 * y) := by linarith
  have hlog2y : Real.log (2 * y) ≤ 2 * Real.log y := by
    rw [Real.log_mul (by norm_num) hy0.ne']
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy2
    linarith
  have hlog2y0 : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
  have h2θ : (2 * y) ^ θ ≤ 2 * y ^ θ := by
    rw [Real.mul_rpow (by norm_num) hy0.le]
    have : (2 : ℝ) ^ θ ≤ 2 := by
      calc (2 : ℝ) ^ θ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this hpθ
  have h2θ0 : 0 ≤ (2 * y) ^ θ := Real.rpow_nonneg (by linarith) _
  have hJ2exp : (Jf (2 * y) : ℝ) ≤ Real.exp (400 * (2 * y) ^ θ * Real.log (2 * y)) := by
    calc (Jf (2 * y) : ℝ) = Real.exp (Real.log (Jf (2 * y))) := (Real.exp_log hJ2pos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlJ2
  have hexp2 : 400 * (2 * y) ^ θ * Real.log (2 * y) + 400 * (2 * y) ^ θ * Real.log (2 * y) ≤
      3200 * y ^ θ * Real.log y := by
    have := mul_le_mul h2θ hlog2y hlog2y0 (mul_nonneg (by norm_num) hpθ)
    linarith
  have hJ2sq : (Jf (2 * y) : ℝ) ^ 2 ≤ Real.exp (3200 * y ^ θ * Real.log y) := by
    calc (Jf (2 * y) : ℝ) ^ 2 ≤ (Real.exp (400 * (2 * y) ^ θ * Real.log (2 * y))) ^ 2 :=
          pow_le_pow_left₀ hJ2pos.le hJ2exp 2
      _ = Real.exp (400 * (2 * y) ^ θ * Real.log (2 * y) + 400 * (2 * y) ^ θ * Real.log (2 * y)) := by
          rw [sq, ← Real.exp_add]
      _ ≤ Real.exp (3200 * y ^ θ * Real.log y) := Real.exp_le_exp.mpr hexp2
  have hP2r : (2 : ℝ) ≤ Pf (2 * y) := by exact_mod_cast hP2
  have hlP20 : 0 ≤ Real.log (Pf (2 * y)) := Real.log_nonneg (by linarith)
  have hP2le : Real.log (Pf (2 * y)) ≤ 28 * y ^ 2 := by
    have h1 : (2 * y) ^ θ' ≤ 2 * y := by
      calc (2 * y) ^ θ' ≤ (2 * y) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ'1
        _ = 2 * y := Real.rpow_one _
    have h2 : Real.log (2 * y) ≤ 2 * y := Real.log_le_self (by linarith)
    calc Real.log (Pf (2 * y)) ≤ 7 * (2 * y) ^ θ' * Real.log (2 * y) := hlP2
      _ ≤ 7 * (2 * y) * (2 * y) := mul_le_mul (by linarith) h2 hlog2y0 (by linarith)
      _ = 28 * y ^ 2 := by ring
  have hLHS : (2 * H * Jf (2 * y) + (1 + 2 * ι) * ((Jf (2 * y) ^ 2 : ℕ) : ℝ)) * Real.log (Pf (2 * y)) ≤
      (2 * H + 3) * Real.exp (3200 * y ^ θ * Real.log y) * (28 * y ^ 2) := by
    push_cast
    have hJJ : (Jf (2 * y) : ℝ) ≤ (Jf (2 * y) : ℝ) ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_right hJ2pos.le (by linarith)
    have hcoef : 2 * (H : ℝ) * Jf (2 * y) + (1 + 2 * ι) * (Jf (2 * y) : ℝ) ^ 2 ≤
        (2 * H + 3) * Real.exp (3200 * y ^ θ * Real.log y) := by
      have a1 : 2 * (H : ℝ) * Jf (2 * y) ≤ 2 * H * Real.exp (3200 * y ^ θ * Real.log y) :=
        mul_le_mul_of_nonneg_left (hJJ.trans hJ2sq) (by positivity)
      have a2 : (1 + 2 * ι) * (Jf (2 * y) : ℝ) ^ 2 ≤ 3 * Real.exp (3200 * y ^ θ * Real.log y) :=
        mul_le_mul (by linarith) hJ2sq (by positivity) (by norm_num)
      linarith
    calc (2 * (H : ℝ) * Jf (2 * y) + (1 + 2 * ι) * (Jf (2 * y) : ℝ) ^ 2) * Real.log (Pf (2 * y))
        ≤ (2 * H + 3) * Real.exp (3200 * y ^ θ * Real.log y) * Real.log (Pf (2 * y)) :=
          mul_le_mul_of_nonneg_right hcoef hlP20
      _ ≤ (2 * H + 3) * Real.exp (3200 * y ^ θ * Real.log y) * (28 * y ^ 2) :=
          mul_le_mul_of_nonneg_left hP2le (by positivity)
  -- the top of the scale `y`
  have hlP : Real.log 2 ≤ Real.log (Pf y) := Real.log_le_log (by norm_num) (by exact_mod_cast hPy)
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hB : Nf y ^ ι - 1 ≤ (⌊Nf y ^ ι⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
  have hB0 : (0 : ℝ) ≤ ⌊Nf y ^ ι⌋₊ := Nat.cast_nonneg _
  have hRHS : (κ * Real.exp (ι * (y ^ θ' * Real.log y / 100)) - 1) * Real.log 2 ≤
      (2 * H * Jf y + (1 + 2 * ι) * (⌊Nf y ^ ι⌋₊ : ℝ)) * Real.log (Pf y) := by
    have hHJ : 0 ≤ 2 * (H : ℝ) * Jf y := by positivity
    have b1 : (⌊Nf y ^ ι⌋₊ : ℝ) ≤ 2 * H * Jf y + (1 + 2 * ι) * (⌊Nf y ^ ι⌋₊ : ℝ) := by
      linarith [mul_nonneg hι.le hB0]
    have b2 : κ * Real.exp (ι * (y ^ θ' * Real.log y / 100)) - 1 ≤ (⌊Nf y ^ ι⌋₊ : ℝ) := by linarith
    calc (κ * Real.exp (ι * (y ^ θ' * Real.log y / 100)) - 1) * Real.log 2
        ≤ (⌊Nf y ^ ι⌋₊ : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right b2 (by linarith)
      _ ≤ (2 * H * Jf y + (1 + 2 * ι) * (⌊Nf y ^ ι⌋₊ : ℝ)) * Real.log (Pf y) :=
          mul_le_mul b1 hlP (by linarith) (by linarith)
  have hfin : (2 * H + 3) * Real.exp (3200 * y ^ θ * Real.log y) * (28 * y ^ 2) ≤
      (κ * Real.exp (ι * (y ^ θ' * Real.log y / 100)) - 1) * Real.log 2 := by
    have c1 : 56 * (2 * (H : ℝ) + 3) * (y ^ 2 * Real.exp (3200 * y ^ θ * Real.log y)) ≤
        κ * Real.exp (ι * (y ^ θ' * Real.log y / 100)) - 1 := by
      linarith
    have c2 : 0 ≤ 56 * (2 * (H : ℝ) + 3) * (y ^ 2 * Real.exp (3200 * y ^ θ * Real.log y)) := by
      positivity
    have c3 := mul_le_mul_of_nonneg_left hlog2 (le_trans c2 c1)
    linarith
  linarith

/-- The density statement, with the lower bound `κ e^{ι y^{θ'} log y / 100} ≤ N(y)^ι` as a hypothesis. -/
private theorem core (θ θ' ι : ℝ) (hθ : 0 < θ) (hθθ' : θ < θ') (hθ'1 : θ' ≤ 1) (hι : 0 < ι) (hι1 : ι ≤ 1)
    (H : ℕ) (hH : 1 ≤ H) (y₁ : ℝ) (hy₁ : 2 ≤ y₁) (Jf Pf : ℝ → ℕ) (Nf : ℝ → ℝ)
    (hb : ∀ y, y₁ ≤ y → y ≤ (Jf y : ℝ) ∧ 2 ≤ Pf y ∧ Real.log (Pf y) ≤ 7 * y ^ θ' * Real.log y ∧
      Real.log (Jf y) ≤ 400 * y ^ θ * Real.log y ∧ y ^ θ' * Real.log y / 100 ≤ Real.log (Nf y) ∧
      Real.log (Nf y) ≤ y)
    (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hM : ∀ y, y₁ ≤ y → κ * Real.exp (ι * (y ^ θ' * Real.log y / 100)) ≤ Nf y ^ ι) :
    ∀ η : ℝ, 0 < η → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∃ y : ℝ, y₁ ≤ y ∧ ∃ J' : ℕ, Jf y ^ 2 ≤ J' ∧
      (J' : ℝ) ≤ Nf y ^ ι ∧ 1 < (Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ)) ∧
      (Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ)) ≤ X ∧
      Real.log X ≤ (1 + η) * Real.log ((Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ))) := by
  intro η hη
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hC : 0 ≤ Real.log (56 * (2 * (H : ℝ) + 3) + 1) - Real.log κ := by
    have h1 : 0 ≤ Real.log (56 * (2 * (H : ℝ) + 3) + 1) := Real.log_nonneg (by linarith)
    have h2 : Real.log κ ≤ 0 := Real.log_nonpos hκ.le hκ1
    linarith
  obtain ⟨y₀, hy₀1, hy₀2, hdom⟩ := dom θ θ' ι _ hθ hθθ' hι hC (max y₁ (1 / η + 1))
  have hy₀y₁ : y₁ ≤ y₀ := le_trans (le_max_left _ _) hy₀1
  have hy₀η : 1 / η + 1 ≤ y₀ := le_trans (le_max_right _ _) hy₀1
  -- the facts (R) and (O) at every `y ≥ y₀`
  have hfacts : ∀ y, y₀ ≤ y → (((Jf y ^ 2 : ℕ) : ℝ) ≤ Nf y ^ ι) ∧
      (2 * H * Jf (2 * y) + (1 + 2 * ι) * ((Jf (2 * y) ^ 2 : ℕ) : ℝ)) * Real.log (Pf (2 * y)) ≤
        (2 * H * Jf y + (1 + 2 * ι) * (⌊Nf y ^ ι⌋₊ : ℝ)) * Real.log (Pf y) := by
    intro y hy
    have hyy₁ : y₁ ≤ y := le_trans hy₀y₁ hy
    have h2yy₁ : y₁ ≤ 2 * y := by linarith
    obtain ⟨hJy, hPy, _, hlJy, _, _⟩ := hb y hyy₁
    obtain ⟨hJ2, hP2, hlP2, hlJ2, _, _⟩ := hb (2 * y) h2yy₁
    exact step θ θ' ι κ hθ'1 (by linarith) hι hι1 hκ H Jf Pf Nf y (by linarith) hJy hPy hlJy
      (hM y hyy₁) hJ2 hP2 hlP2 hlJ2 (hdom y hy)
  -- the top of the scale `y` is at least `y/2`
  have htop : ∀ y, y₀ ≤ y →
      y / 2 ≤ (2 * H * Jf y + (1 + 2 * ι) * (⌊Nf y ^ ι⌋₊ : ℝ)) * Real.log (Pf y) := by
    intro y hy
    have hyy₁ : y₁ ≤ y := le_trans hy₀y₁ hy
    obtain ⟨hJy, hPy, _, _, _, _⟩ := hb y hyy₁
    have hAB : Jf y ^ 2 ≤ ⌊Nf y ^ ι⌋₊ := Nat.le_floor (hfacts y hy).1
    have hAB' : ((Jf y ^ 2 : ℕ) : ℝ) ≤ (⌊Nf y ^ ι⌋₊ : ℝ) := by exact_mod_cast hAB
    push_cast at hAB'
    have hy2 : 2 ≤ y := by linarith
    have hJ2 : y ≤ (Jf y : ℝ) ^ 2 := by
      have h1 := mul_le_mul hJy hJy (by linarith) (by linarith)
      have h2 := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ y) (by linarith : (1 : ℝ) ≤ y)
      rw [sq]
      linarith
    have hlP : 1 / 2 ≤ Real.log (Pf y) := by
      have h1 : Real.log 2 ≤ Real.log (Pf y) := Real.log_le_log (by norm_num) (by exact_mod_cast hPy)
      have := Real.log_two_gt_d9
      linarith
    have hB0 : (0 : ℝ) ≤ ⌊Nf y ^ ι⌋₊ := Nat.cast_nonneg _
    have hHJ : 0 ≤ 2 * (H : ℝ) * Jf y := by positivity
    have b1 : (⌊Nf y ^ ι⌋₊ : ℝ) ≤ 2 * H * Jf y + (1 + 2 * ι) * (⌊Nf y ^ ι⌋₊ : ℝ) := by
      linarith [mul_nonneg hι.le hB0]
    calc y / 2 ≤ (⌊Nf y ^ ι⌋₊ : ℝ) * (1 / 2) := by linarith
      _ ≤ (2 * H * Jf y + (1 + 2 * ι) * (⌊Nf y ^ ι⌋₊ : ℝ)) * Real.log (Pf y) :=
          mul_le_mul b1 hlP (by norm_num) (by linarith)
  refine ⟨Real.exp ((2 * H * Jf y₀ + (1 + 2 * ι) * ((Jf y₀ ^ 2 : ℕ) : ℝ)) * Real.log (Pf y₀)), ?_⟩
  intro X hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hL0 : (2 * H * Jf y₀ + (1 + 2 * ι) * ((Jf y₀ ^ 2 : ℕ) : ℝ)) * Real.log (Pf y₀) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX
    rwa [Real.log_exp] at this
  -- covering: some scale `y ≥ y₀` has `log X` between its bottom and its top
  have hcover : ∀ k : ℕ, Real.log X ≤ (2 * H * Jf (2 ^ k * y₀) +
      (1 + 2 * ι) * (⌊Nf (2 ^ k * y₀) ^ ι⌋₊ : ℝ)) * Real.log (Pf (2 ^ k * y₀)) →
      ∃ y, y₀ ≤ y ∧ (2 * H * Jf y + (1 + 2 * ι) * ((Jf y ^ 2 : ℕ) : ℝ)) * Real.log (Pf y) ≤ Real.log X ∧
        Real.log X ≤ (2 * H * Jf y + (1 + 2 * ι) * (⌊Nf y ^ ι⌋₊ : ℝ)) * Real.log (Pf y) := by
    intro k
    induction k with
    | zero =>
      intro h
      rw [pow_zero, one_mul] at h
      exact ⟨y₀, le_rfl, hL0, h⟩
    | succ k ih =>
      intro h
      by_cases hk : Real.log X ≤ (2 * H * Jf (2 ^ k * y₀) +
          (1 + 2 * ι) * (⌊Nf (2 ^ k * y₀) ^ ι⌋₊ : ℝ)) * Real.log (Pf (2 ^ k * y₀))
      · exact ih hk
      · have hk2 := not_le.mp hk
        have hyk : y₀ ≤ 2 ^ k * y₀ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
        have hO := (hfacts (2 ^ k * y₀) hyk).2
        have e2 : 2 * (2 ^ k * y₀) = 2 ^ (k + 1) * y₀ := by ring
        rw [e2] at hO
        exact ⟨2 ^ (k + 1) * y₀, le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)),
          by linarith, h⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * Real.log X) (by norm_num : (1 : ℝ) < 2)
  have hyk : y₀ ≤ 2 ^ k * y₀ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have htk := htop (2 ^ k * y₀) hyk
  have hk' : Real.log X ≤ (2 * H * Jf (2 ^ k * y₀) +
      (1 + 2 * ι) * (⌊Nf (2 ^ k * y₀) ^ ι⌋₊ : ℝ)) * Real.log (Pf (2 ^ k * y₀)) := by
    have : (2 : ℝ) ^ k ≤ 2 ^ k * y₀ := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  obtain ⟨y, hy, hA, hB⟩ := hcover k hk'
  -- inside the scale `y`: the largest admissible `J'`
  have hyy₁ : y₁ ≤ y := le_trans hy₀y₁ hy
  obtain ⟨hJy, hPy, _, _, _, _⟩ := hb y hyy₁
  have hR := (hfacts y hy).1
  have hAB : Jf y ^ 2 ≤ ⌊Nf y ^ ι⌋₊ := Nat.le_floor hR
  have hM0 : 0 ≤ Nf y ^ ι := le_trans (Nat.cast_nonneg _) hR
  classical
  obtain ⟨J', hAJ', hJ'B, hPJ', hmax⟩ : ∃ J' : ℕ, Jf y ^ 2 ≤ J' ∧ J' ≤ ⌊Nf y ^ ι⌋₊ ∧
      (2 * H * Jf y + (1 + 2 * ι) * (J' : ℝ)) * Real.log (Pf y) ≤ Real.log X ∧
      (J' < ⌊Nf y ^ ι⌋₊ →
        Real.log X < (2 * H * Jf y + (1 + 2 * ι) * ((J' + 1 : ℕ) : ℝ)) * Real.log (Pf y)) := by
    refine ⟨Nat.findGreatest (fun j : ℕ => (2 * H * Jf y + (1 + 2 * ι) * (j : ℝ)) * Real.log (Pf y) ≤
      Real.log X) ⌊Nf y ^ ι⌋₊,
      Nat.le_findGreatest (P := fun j : ℕ => (2 * H * Jf y + (1 + 2 * ι) * (j : ℝ)) * Real.log (Pf y) ≤
        Real.log X) hAB hA, Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := fun j : ℕ => (2 * H * Jf y + (1 + 2 * ι) * (j : ℝ)) * Real.log (Pf y) ≤
        Real.log X) hAB hA, ?_⟩
    intro hlt
    have := Nat.findGreatest_is_greatest
      (P := fun j : ℕ => (2 * H * Jf y + (1 + 2 * ι) * (j : ℝ)) * Real.log (Pf y) ≤ Real.log X)
      (Nat.lt_succ_self _) (Nat.succ_le_of_lt hlt)
    exact not_le.mp this
  have hPr : (2 : ℝ) ≤ Pf y := by exact_mod_cast hPy
  have hPpos : (0 : ℝ) < Pf y := by linarith
  have hP1 : (1 : ℝ) < Pf y := by linarith
  have hlP : 0 < Real.log (Pf y) := Real.log_pos hP1
  have hJpos : (0 : ℝ) < Jf y := by linarith
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  have he : 0 < (2 * H * Jf y + (1 + 2 * ι) * J' : ℝ) :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos two_pos hHpos) hJpos)
      (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have hlogs : Real.log ((Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ))) =
      (2 * H * Jf y + (1 + 2 * ι) * J' : ℝ) * Real.log (Pf y) := Real.log_rpow hPpos _
  refine ⟨y, hyy₁, J', hAJ', ?_, Real.one_lt_rpow hP1 he, ?_, ?_⟩
  · calc (J' : ℝ) ≤ (⌊Nf y ^ ι⌋₊ : ℝ) := by exact_mod_cast hJ'B
      _ ≤ Nf y ^ ι := Nat.floor_le hM0
  · rw [Real.rpow_def_of_pos hPpos]
    calc Real.exp (Real.log (Pf y) * (2 * H * Jf y + (1 + 2 * ι) * J' : ℝ)) ≤ Real.exp (Real.log X) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = X := Real.exp_log hXpos
  · rw [hlogs]
    have hF := mul_pos he hlP
    rcases lt_or_eq_of_le hJ'B with hlt | heq
    · have h1 := hmax hlt
      push_cast at h1
      have hJ'η : 1 ≤ (J' : ℝ) * η := by
        have hAJ'r : ((Jf y ^ 2 : ℕ) : ℝ) ≤ J' := by exact_mod_cast hAJ'
        push_cast at hAJ'r
        have hJ2 : y ≤ (Jf y : ℝ) ^ 2 := by
          have h1 := mul_le_mul hJy hJy (by linarith) (by linarith)
          have h2 := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ y) (by linarith : (1 : ℝ) ≤ y)
          rw [sq]
          linarith
        have h3 : 1 / η + 1 ≤ (J' : ℝ) := by linarith
        have h := mul_le_mul_of_nonneg_right h3 hη.le
        have e : 1 / η * η = 1 := by field_simp
        linarith
      have hc0 : 0 ≤ (1 + 2 * ι) * Real.log (Pf y) := mul_nonneg (by linarith) hlP.le
      have k1 : (1 + 2 * ι) * Real.log (Pf y) ≤ (1 + 2 * ι) * Real.log (Pf y) * ((J' : ℝ) * η) :=
        le_mul_of_one_le_right hc0 hJ'η
      have k2 : 0 ≤ 2 * (H : ℝ) * Jf y * Real.log (Pf y) * η :=
        mul_nonneg (mul_nonneg (by positivity) hlP.le) hη.le
      linarith
    · have hB' : Real.log X ≤ (2 * H * Jf y + (1 + 2 * ι) * (J' : ℝ)) * Real.log (Pf y) := by
        rw [heq]
        exact hB
      linarith [mul_nonneg hη.le hF.le]

end P246fDense

/-- `p246f_dense` with `ι ≤ 1/1000` (PROPOSED CORRECTED STATEMENT; the stub has `ι ≤ 1`, for which it is false). -/
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_dense (θ θ' ι : ℝ) (hθ : 0 < θ) (hθθ' : θ < θ') (hθ'1 : θ' ≤ 1) (hι : 0 < ι) (hι1 : ι ≤ 1 / 1000)
    (H : ℕ) (hH : 1 ≤ H) (y₁ : ℝ) (hy₁ : 2 ≤ y₁) (Jf Pf : ℝ → ℕ) (Nf : ℝ → ℝ)
    (hb : ∀ y, y₁ ≤ y → y ≤ (Jf y : ℝ) ∧ 2 ≤ Pf y ∧ Real.log (Pf y) ≤ 7 * y ^ θ' * Real.log y ∧
      Real.log (Jf y) ≤ 400 * y ^ θ * Real.log y ∧ y ^ θ' * Real.log y / 100 ≤ Real.log (Nf y) ∧
      Real.log (Nf y) ≤ y) :
    ∀ η : ℝ, 0 < η → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∃ y : ℝ, y₁ ≤ y ∧ ∃ J' : ℕ, Jf y ^ 2 ≤ J' ∧
      (J' : ℝ) ≤ Nf y ^ ι ∧ 1 < (Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ)) ∧ (Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ)) ≤ X ∧
      Real.log X ≤ (1 + η) * Real.log ((Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ))) := by
  refine P246fDense.core θ θ' ι hθ hθθ' hθ'1 hι (by linarith) H hH y₁ hy₁ Jf Pf Nf hb (1 / 2) (by norm_num)
    (by norm_num) ?_
  intro y hy
  obtain ⟨_, _, _, _, hN, _⟩ := hb y hy
  have hy0 : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hG : 0 < y ^ θ' * Real.log y / 100 :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hy0 θ') hlogy) (by norm_num)
  have hlogN : 0 < Real.log (Nf y) := lt_of_lt_of_le hG hN
  have hexp : Real.exp (ι * (y ^ θ' * Real.log y / 100)) ≤ Real.exp (Real.log (Nf y) * ι) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hN hι.le
    linarith
  have hE0 := Real.exp_pos (Real.log (Nf y) * ι)
  have hE1 := Real.exp_pos (ι * (y ^ θ' * Real.log y / 100))
  rcases lt_trichotomy (Nf y) 0 with hneg | hzero | hpos
  · rw [Real.rpow_def_of_neg hneg]
    have hcos : 1 / 2 ≤ Real.cos (ι * Real.pi) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := ι * Real.pi)
      have hpi := Real.pi_le_four
      have hpi0 := Real.pi_pos
      have h3 : 0 ≤ ι * Real.pi := mul_nonneg hι.le hpi0.le
      have h2 : ι * Real.pi ≤ 4 / 1000 := by
        have := mul_le_mul_of_nonneg_left hpi hι.le
        linarith
      have h4 := mul_le_mul h2 h2 h3 (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_left hcos hE0.le
    linarith
  · rw [hzero, Real.log_zero] at hlogN
    exact absurd hlogN (lt_irrefl 0)
  · rw [Real.rpow_def_of_pos hpos]
    linarith
