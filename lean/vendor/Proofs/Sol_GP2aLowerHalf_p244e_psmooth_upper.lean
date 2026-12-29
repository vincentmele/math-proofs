/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244e_psmooth_upper`, Prove2Me theorem 26a56f4b-204e-51f0-8605-18a351a3ab11
  https://prove2.me/theorems/26a56f4b-204e-51f0-8605-18a351a3ab11
Submission 93654bad-33f8-445c-b71b-4f484996d87d by vincentmele,
  submitted 2026-12-27 13:09 UTC, accepted 2026-12-27 13:14 UTC.
Statement by vincentmele, published 2026-12-27 12:58 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:14 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244e_psmooth_upper`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244d_cheb

namespace GP2aLowerHalf

/-- Rankin's inequality for the number of `y`-smooth integers up to `x` -/
private theorem p244e_rankin (x y σ : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hσ : 0 < σ) :
    (PsiSmooth x y : ℝ) ≤ x ^ σ * ∏ p ∈ (⌊y⌋₊ + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have hx0 : 0 < x := by linarith
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ (-σ)
      map_one' := by simp
      map_mul' := fun m n => by
        simp only [Nat.cast_mul]
        exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n) }
  have hf : ∀ n : ℕ, f n = (n : ℝ) ^ (-σ) := fun n => rfl
  have hfp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    rw [hf, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  obtain ⟨_, hHas⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hfp (⌊y⌋₊ + 1)
  set S := (Finset.Icc 1 ⌊x⌋₊).filter fun n => ∀ p : ℕ, p ∈ n.primeFactors → (p : ℝ) ≤ y with hS
  have hSmem : ∀ n ∈ S, n ∈ (⌊y⌋₊ + 1).smoothNumbers := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, _⟩, hn2⟩ := hn
    rw [Nat.mem_smoothNumbers]
    refine ⟨by omega, fun p hp => ?_⟩
    have hp' : p ∈ n.primeFactors := Nat.mem_primeFactors.2
      ⟨Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, by omega⟩
    have h3 : p ≤ ⌊y⌋₊ := Nat.le_floor (hn2 p hp')
    omega
  have h1 : (S.card : ℝ) ≤ ∑ n ∈ S, x ^ σ * f n := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hn2⟩, _⟩ := hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff' (by omega)).1 hn2
    rw [hf, Nat.cast_one, Real.rpow_neg hn0.le, ← div_eq_mul_inv, ← Real.div_rpow hx0.le hn0.le]
    exact Real.one_le_rpow ((one_le_div hn0).2 hnx) hσ.le
  have h2 : ∑ n ∈ S, f n ≤ ∏ p ∈ (⌊y⌋₊ + 1).primesBelow, (1 - f p)⁻¹ := by
    classical
    have := sum_le_hasSum (S.subtype (· ∈ (⌊y⌋₊ + 1).smoothNumbers))
      (fun i _ => by rw [hf]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _) hHas
    rwa [Finset.sum_subtype_of_mem (fun n => f n) hSmem] at this
  rw [← Finset.mul_sum] at h1
  have h3 : (PsiSmooth x y : ℝ) = S.card := rfl
  rw [h3]
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx0.le _)
  simpa [hf] using h2

private theorem p244e_prod_le (σ : ℝ) (hσ : 0 < σ) (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp (1 / (1 - (2 : ℝ) ^ (-σ)) * ∑ p ∈ P, (p : ℝ) ^ (-σ)) := by
  have hρ : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hρ0 : 0 < (2 : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < 1 - (2 : ℝ) ^ (-σ) := by linarith
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have : (p : ℝ) ^ (-σ) < 1 := by linarith
    have : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith
    positivity
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have ha0 : 0 < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by linarith) _
    have ha : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    set a := (p : ℝ) ^ (-σ) with hadef
    have h1a : 0 < 1 - a := by linarith
    have h1 : (1 - a)⁻¹ = 1 + a / (1 - a) := by field_simp; ring
    have h2 : a / (1 - a) ≤ 1 / (1 - (2 : ℝ) ^ (-σ)) * a := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ h1a hc]
      nlinarith
    calc (1 - a)⁻¹ = 1 + a / (1 - a) := h1
      _ ≤ 1 + 1 / (1 - (2 : ℝ) ^ (-σ)) * a := by linarith
      _ ≤ Real.exp (1 / (1 - (2 : ℝ) ^ (-σ)) * a) := by
        have := Real.add_one_le_exp (1 / (1 - (2 : ℝ) ^ (-σ)) * a); linarith

private theorem p244e_harm (J : ℕ) : ∑ j ∈ Finset.Icc 1 J, (1 / ((j : ℝ) + 1)) ≤ Real.log ((J : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : Real.log (((n : ℝ) + 1) / (((n : ℝ) + 1) + 1)) ≤ ((n : ℝ) + 1) / (((n : ℝ) + 1) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hn.ne' (by positivity)] at h1
    have h2 : ((n : ℝ) + 1) / (((n : ℝ) + 1) + 1) - 1 = -(1 / (((n : ℝ) + 1) + 1)) := by
      field_simp; ring
    push_cast
    rw [h2] at h1
    linarith

/-- the sum of `p^{-σ}` over the primes `p ≤ y`, by dyadic blocks and Chebyshev's bound -/
private theorem p244e_prime_sum (Cπ : ℝ) (hC : 1 ≤ Cπ)
    (hπ : ∀ t : ℝ, 2 ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Cπ * t / Real.log t)
    (y σ : ℝ) (hy : 2 ≤ y) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    ∑ p ∈ (⌊y⌋₊ + 1).primesBelow, (p : ℝ) ^ (-σ) ≤
      (2 * Cπ / Real.log 2) * y ^ (1 - σ) * Real.log ((Nat.log 2 ⌊y⌋₊ : ℝ) + 1) := by
  have hy0 : 0 < y := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set J := Nat.log 2 ⌊y⌋₊ with hJ
  have hfl2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have hJ1 : 1 ≤ J := by
    rw [hJ]; exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hfl2)
  have hmaps : ∀ p ∈ (⌊y⌋₊ + 1).primesBelow, Nat.log 2 p ∈ Finset.Icc 1 J := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    have hp2 := hp.2.two_le
    rw [Finset.mem_Icc]
    refine ⟨Nat.le_log_of_pow_le (by norm_num) (by simpa using hp2), ?_⟩
    exact Nat.log_mono_right (by have := hp.1; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- each block
  have hblock : ∀ j ∈ Finset.Icc 1 J,
      ∑ p ∈ ((⌊y⌋₊ + 1).primesBelow).filter (fun p => Nat.log 2 p = j), (p : ℝ) ^ (-σ) ≤
        (2 * Cπ / Real.log 2) * y ^ (1 - σ) * (1 / ((j : ℝ) + 1)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    set F := ((⌊y⌋₊ + 1).primesBelow).filter (fun p => Nat.log 2 p = j) with hF
    have hterm : ∀ p ∈ F, (p : ℝ) ^ (-σ) ≤ ((2 : ℝ) ^ j) ^ (-σ) := by
      intro p hp
      rw [hF, Finset.mem_filter, Nat.mem_primesBelow] at hp
      have h2j : 2 ^ j ≤ p := by
        rw [← hp.2]; exact Nat.pow_log_le_self 2 (by have := hp.1.2.two_le; omega)
      have : ((2 : ℝ) ^ j) ≤ p := by exact_mod_cast h2j
      exact Real.rpow_le_rpow_of_nonpos (by positivity) this (by linarith)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    -- card F ≤ π(2^(j+1))
    have hFsub : F ⊆ (2 ^ (j + 1)).primesBelow := by
      intro p hp
      rw [hF, Finset.mem_filter, Nat.mem_primesBelow] at hp
      rw [Nat.mem_primesBelow]
      refine ⟨?_, hp.1.2⟩
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
      rw [hp.2] at this
      exact this
    have hcard : (F.card : ℝ) ≤ Cπ * 2 ^ (j + 1) / Real.log (2 ^ (j + 1)) := by
      have h1 : F.card ≤ Nat.primeCounting (2 ^ (j + 1)) := by
        calc F.card ≤ ((2 ^ (j + 1)).primesBelow).card := Finset.card_le_card hFsub
          _ = Nat.primeCounting' (2 ^ (j + 1)) := Nat.primesBelow_card_eq_primeCounting' _
          _ ≤ Nat.primeCounting (2 ^ (j + 1)) := Nat.monotone_primeCounting' (Nat.le_succ _)
      have h2 := hπ ((2 : ℝ) ^ (j + 1)) (by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega))
      have e : ⌊((2 : ℝ) ^ (j + 1))⌋₊ = 2 ^ (j + 1) := by
        have : ((2 : ℝ) ^ (j + 1)) = ((2 ^ (j + 1) : ℕ) : ℝ) := by push_cast; rfl
        rw [this, Nat.floor_natCast]
      rw [e] at h2
      have h3 : (F.card : ℝ) ≤ (Nat.primeCounting (2 ^ (j + 1)) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    have hlog : Real.log ((2 : ℝ) ^ (j + 1)) = ((j : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_pow]; push_cast; ring
    rw [hlog] at hcard
    -- 2^{jτ} ≤ y^τ with τ = 1 - σ
    have h2j : (2 : ℝ) ^ j ≤ y := by
      have : 2 ^ j ≤ ⌊y⌋₊ := by
        rw [← hJ] at *
        exact (Nat.pow_le_pow_right (by norm_num) hj.2).trans (Nat.pow_log_le_self 2 (by omega))
      have h' : ((2 ^ j : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast this
      push_cast at h'
      exact h'.trans (Nat.floor_le hy0.le)
    have hτ : (2 : ℝ) ^ ((j : ℝ) * (1 - σ)) ≤ y ^ (1 - σ) := by
      have h := Real.rpow_le_rpow (by positivity) h2j (show 0 ≤ 1 - σ by linarith)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    have e2 : ((2 : ℝ) ^ j) ^ (-σ) = (2 : ℝ) ^ ((j : ℝ) * (-σ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hjj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    calc _ ≤ (F.card : ℝ) * ((2 : ℝ) ^ j) ^ (-σ) := hsum
      _ ≤ (Cπ * 2 ^ (j + 1) / (((j : ℝ) + 1) * Real.log 2)) * ((2 : ℝ) ^ j) ^ (-σ) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * Cπ / Real.log 2) * (1 / ((j : ℝ) + 1)) * (2 : ℝ) ^ ((j : ℝ) * (1 - σ)) := by
          rw [e2]
          have e3 : (2 : ℝ) ^ ((j : ℝ) * (1 - σ)) = (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (-σ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          rw [e3, Real.rpow_natCast, pow_succ]
          field_simp
      _ ≤ (2 * Cπ / Real.log 2) * (1 / ((j : ℝ) + 1)) * y ^ (1 - σ) :=
          mul_le_mul_of_nonneg_left hτ (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ j ∈ Finset.Icc 1 J, (2 * Cπ / Real.log 2) * y ^ (1 - σ) * (1 / ((j : ℝ) + 1)) :=
        Finset.sum_le_sum hblock
    _ = (2 * Cπ / Real.log 2) * y ^ (1 - σ) * ∑ j ∈ Finset.Icc 1 J, (1 / ((j : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * Cπ / Real.log 2) * y ^ (1 - σ) * Real.log ((J : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact p244e_harm J

private theorem p244e_L_bounds (lam b₁ b₂ y : ℝ) (hlam : Real.exp 1 ≤ lam) (hb₁ : 1 < b₁) (hb₂ : b₁ ≤ b₂)
    (hy1 : lam ^ b₁ ≤ y) (hy2 : y ≤ lam ^ b₂) :
    2 ≤ y ∧ b₁ * Real.log lam ≤ Real.log y ∧ Real.log y ≤ b₂ * Real.log lam ∧ 1 ≤ Real.log y := by
  have hlam0 : 0 < lam := lt_of_lt_of_le (Real.exp_pos _) hlam
  have hlam1 : 1 ≤ lam := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hll : 1 ≤ Real.log lam := by
    rw [Real.le_log_iff_exp_le hlam0]; exact hlam
  have hy2' : lam ≤ y := by
    calc lam = lam ^ (1 : ℝ) := (Real.rpow_one lam).symm
      _ ≤ lam ^ b₁ := Real.rpow_le_rpow_of_exponent_le hlam1 hb₁.le
      _ ≤ y := hy1
  have hy0 : 0 < y := by linarith
  have hL1 : b₁ * Real.log lam ≤ Real.log y := by
    rw [← Real.log_rpow hlam0]; exact Real.log_le_log (by positivity) hy1
  refine ⟨by linarith [Real.exp_one_gt_d9], hL1, ?_, ?_⟩
  · rw [← Real.log_rpow hlam0]; exact Real.log_le_log hy0 hy2
  · nlinarith

private theorem p244e_xi_bounds (lam L u b₁ : ℝ) (hlam : 1 ≤ lam) (hll : 1 ≤ Real.log lam) (hb₁ : 1 < b₁)
    (hL1 : b₁ * Real.log lam ≤ L) (hLge : 1 ≤ L) (hudef : u = lam / L) (hu1 : 1 < u) :
    0 < Real.log u ∧ Real.log u ≤ L / b₁ := by
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have hlam0 : 0 < lam := by linarith
  have hule : u ≤ lam := by rw [hudef]; exact div_le_self hlam0.le hLge
  have hb₁0 : 0 < b₁ := by linarith
  refine ⟨Real.log_pos hu1, ?_⟩
  have h1 : Real.log u ≤ Real.log lam := Real.log_le_log hu0 hule
  rw [le_div_iff₀ hb₁0]
  nlinarith

private theorem p244e_J_bound (y L b₂ ll : ℝ) (hy : 2 ≤ y) (hL : L = Real.log y) (hL2 : L ≤ b₂ * ll)
    (hll : 1 ≤ ll) (hb₂ : 1 < b₂) :
    ((Nat.log 2 ⌊y⌋₊ : ℕ) : ℝ) + 1 ≤ 3 * b₂ * ll := by
  have hy0 : 0 < y := by linarith
  have hl2' : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hfl : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using (by linarith : (1 : ℝ) ≤ y))
  have h2J : (2 : ℝ) ^ (Nat.log 2 ⌊y⌋₊) ≤ y := by
    have : 2 ^ Nat.log 2 ⌊y⌋₊ ≤ ⌊y⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h' : ((2 ^ Nat.log 2 ⌊y⌋₊ : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'.trans (Nat.floor_le hy0.le)
  have h3 : ((Nat.log 2 ⌊y⌋₊ : ℕ) : ℝ) * Real.log 2 ≤ L := by
    rw [hL, ← Real.log_pow]; exact Real.log_le_log (by positivity) h2J
  have hJ0 : (0 : ℝ) ≤ ((Nat.log 2 ⌊y⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 : ((Nat.log 2 ⌊y⌋₊ : ℕ) : ℝ) ≤ 2 * L := by nlinarith
  nlinarith

private theorem p244e_exp_final (lam x u ξ δ : ℝ) (hx0 : 0 < x) (hxe : x = Real.exp lam) :
    Real.exp (lam - u * ξ) * Real.exp (δ * ξ * u) ≤ x * Real.exp (-((1 - δ) * u * ξ)) := by
  rw [← Real.exp_add, hxe, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith

private theorem p244e_upper_core (Cπ b₁ b₂ δ : ℝ) (hC : 1 ≤ Cπ)
    (hπ : ∀ t : ℝ, 2 ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Cπ * t / Real.log t)
    (hb₁ : 1 < b₁) (hb₂ : b₁ ≤ b₂) (x y : ℝ) (hx : 1 ≤ x) (hlam : Real.exp 1 ≤ Real.log x)
    (hy1 : Real.log x ^ b₁ ≤ y) (hy2 : y ≤ Real.log x ^ b₂)
    (hu1 : 1 < Real.log x / Real.log y)
    (hK : (1 / (1 - (2 : ℝ) ^ (-(1 - 1 / b₁)))) * (2 * Cπ / Real.log 2) *
        (Real.log (3 * b₂) + Real.log (Real.log (Real.log x))) ≤
        δ * Real.log (Real.log x / Real.log y)) :
    (PsiSmooth x y : ℝ) ≤ x * Real.exp (-((1 - δ) * (Real.log x / Real.log y) *
      Real.log (Real.log x / Real.log y))) := by
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = Real.log x := ⟨_, rfl⟩
  rw [← hlamdef] at hlam hy1 hy2 hu1 hK ⊢
  have hx0 : 0 < x := by linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le (Real.exp_pos _) hlam
  have hlam1 : 1 ≤ lam := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hll : 1 ≤ Real.log lam := by
    rw [Real.le_log_iff_exp_le hlam0]; exact hlam
  have hb₁0 : 0 < b₁ := by linarith
  have hb₂0 : 1 < b₂ := by linarith
  obtain ⟨hy2e, hL1, hL2, hLge⟩ := p244e_L_bounds lam b₁ b₂ y hlam hb₁ hb₂ hy1 hy2
  have hy0 : 0 < y := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log y := ⟨_, rfl⟩
  rw [← hLdef] at hu1 hK hL1 hL2 hLge ⊢
  have hL0 : 0 < L := by linarith
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = lam / L := ⟨_, rfl⟩
  rw [← hudef] at hu1 hK ⊢
  have hu0 : 0 < u := by linarith
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℝ, ξ = Real.log u := ⟨_, rfl⟩
  rw [← hξdef] at hK ⊢
  obtain ⟨hξ0, hξL⟩ := p244e_xi_bounds lam L u b₁ hlam1 hll hb₁ hL1 hLge hudef hu1
  rw [← hξdef] at hξ0 hξL
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = ξ / L := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτdef]; positivity
  have hτ1 : τ ≤ 1 / b₁ := by
    rw [hτdef, div_le_iff₀ hL0]
    calc ξ ≤ L / b₁ := hξL
      _ = 1 / b₁ * L := by ring
  have hb₁inv : 1 / b₁ < 1 := (div_lt_one hb₁0).2 hb₁
  have hσ0 : 0 < 1 - τ := by linarith
  have hσ1 : 1 - τ ≤ 1 := by linarith
  have hσ₀ : 1 - 1 / b₁ ≤ 1 - τ := by linarith
  have hR0 : 1 ≤ y := by linarith
  have hR := p244e_rankin x y (1 - τ) hx hR0 hσ0
  have hprod := p244e_prod_le (1 - τ) hσ0 ((⌊y⌋₊ + 1).primesBelow)
    (fun p hp => (Nat.prime_of_mem_primesBelow hp).two_le)
  have hsum := p244e_prime_sum Cπ hC hπ y (1 - τ) hy2e hσ0 hσ1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hyτ : y ^ (1 - (1 - τ)) = u := by
    have hLτ : L * τ = ξ := by rw [hτdef]; field_simp
    rw [show 1 - (1 - τ) = τ by ring, Real.rpow_def_of_pos hy0, ← hLdef, hLτ, hξdef,
      Real.exp_log hu0]
  have hxσ : x ^ (1 - τ) = Real.exp (lam - u * ξ) := by
    have hlτ : lam * τ = u * ξ := by rw [hτdef, hudef]; field_simp
    rw [Real.rpow_def_of_pos hx0, ← hlamdef]; congr 1; linarith
  have hJ := p244e_J_bound y L b₂ (Real.log lam) hy2e hLdef hL2 hll hb₂0
  have hlogJ : Real.log (((Nat.log 2 ⌊y⌋₊ : ℕ) : ℝ) + 1) ≤
      Real.log (3 * b₂) + Real.log (Real.log lam) := by
    rw [← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log (by positivity) hJ
  have hlt : (2 : ℝ) ^ (-(1 - 1 / b₁)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc : 1 / (1 - (2 : ℝ) ^ (-(1 - τ))) ≤ 1 / (1 - (2 : ℝ) ^ (-(1 - 1 / b₁))) := by
    apply one_div_le_one_div_of_le (by linarith)
    have : (2 : ℝ) ^ (-(1 - τ)) ≤ (2 : ℝ) ^ (-(1 - 1 / b₁)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hS0 : 0 ≤ ∑ p ∈ (⌊y⌋₊ + 1).primesBelow, (p : ℝ) ^ (-(1 - τ)) :=
    Finset.sum_nonneg (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hc0 : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-(1 - τ))) := by
    have hlt' : (2 : ℝ) ^ (-(1 - τ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have : 0 < 1 - (2 : ℝ) ^ (-(1 - τ)) := by linarith
    positivity
  rw [hyτ] at hsum
  have hsum2 : (1 / (1 - (2 : ℝ) ^ (-(1 - τ)))) * ∑ p ∈ (⌊y⌋₊ + 1).primesBelow, (p : ℝ) ^ (-(1 - τ)) ≤
      (1 / (1 - (2 : ℝ) ^ (-(1 - 1 / b₁)))) * (2 * Cπ / Real.log 2) * u *
        (Real.log (3 * b₂) + Real.log (Real.log lam)) := by
    have h1 : ∑ p ∈ (⌊y⌋₊ + 1).primesBelow, (p : ℝ) ^ (-(1 - τ)) ≤
        (2 * Cπ / Real.log 2) * u * (Real.log (3 * b₂) + Real.log (Real.log lam)) :=
      hsum.trans (mul_le_mul_of_nonneg_left hlogJ (by positivity))
    have hcc : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-(1 - 1 / b₁))) := hc0.trans hc
    calc (1 / (1 - (2 : ℝ) ^ (-(1 - τ)))) * ∑ p ∈ (⌊y⌋₊ + 1).primesBelow, (p : ℝ) ^ (-(1 - τ))
        ≤ (1 / (1 - (2 : ℝ) ^ (-(1 - 1 / b₁)))) * ((2 * Cπ / Real.log 2) * u *
          (Real.log (3 * b₂) + Real.log (Real.log lam))) :=
          mul_le_mul hc h1 hS0 hcc
      _ = _ := by ring
  have hK' : (1 / (1 - (2 : ℝ) ^ (-(1 - 1 / b₁)))) * (2 * Cπ / Real.log 2) * u *
      (Real.log (3 * b₂) + Real.log (Real.log lam)) ≤ δ * ξ * u := by
    have := mul_le_mul_of_nonneg_right hK hu0.le
    calc _ = ((1 / (1 - (2 : ℝ) ^ (-(1 - 1 / b₁)))) * (2 * Cπ / Real.log 2) *
          (Real.log (3 * b₂) + Real.log (Real.log lam))) * u := by ring
      _ ≤ (δ * ξ) * u := this
  have hfinal := hR.trans (mul_le_mul_of_nonneg_left
    (hprod.trans (Real.exp_le_exp.2 (hsum2.trans hK'))) (Real.rpow_nonneg hx0.le _))
  rw [hxσ] at hfinal
  refine hfinal.trans (p244e_exp_final lam x u ξ δ hx0 ?_)
  rw [hlamdef, Real.exp_log hx0]

private theorem p244e_log_small (c δ : ℝ) (hδ : 0 < δ) : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ t → Real.log t + c ≤ δ * t := by
  have h := (Real.isLittleO_log_id_atTop).def (show 0 < δ / 2 by positivity)
  obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.1 h
  refine ⟨max (max T1 1) (2 * |c| / δ + 1), by positivity, ?_⟩
  intro t ht
  have h1 : T1 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have h2 : 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have h3 : 2 * |c| / δ + 1 ≤ t := (le_max_right _ _).trans ht
  have h4 := hT1 t h1
  simp only [id, Real.norm_eq_abs] at h4
  have h5 : Real.log t ≤ δ / 2 * t := by
    have h6 := le_abs_self (Real.log t)
    have h7 : |t| = t := abs_of_nonneg (by linarith)
    rw [h7] at h4
    linarith
  have h6 : c ≤ δ / 2 * t := by
    have h7 : 2 * |c| / δ ≤ t := by linarith
    rw [div_le_iff₀ hδ] at h7
    have := le_abs_self c
    nlinarith
  linarith

/-- the asymptotics for the hypothesis `hK` -/
private theorem p244e_asymp (b₂ K δ : ℝ) (hb₂ : 1 < b₂) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      Real.log (b₂ * t) ≤ t / 2 ∧ K * (Real.log (3 * b₂) + Real.log t) ≤ δ * (t - Real.log (b₂ * t)) := by
  obtain ⟨T1, hT1, hT1'⟩ := p244e_log_small (Real.log b₂) (1 / 2) (by norm_num)
  obtain ⟨T2, hT2, hT2'⟩ := p244e_log_small ((K * Real.log (3 * b₂) + δ * Real.log b₂) / (K + δ))
    (δ / (K + δ)) (by positivity)
  refine ⟨max (max T1 T2) 1, le_max_right _ _, ?_⟩
  intro t ht
  have h1 : T1 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have h2 : T2 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  have hlog : Real.log (b₂ * t) = Real.log b₂ + Real.log t := Real.log_mul (by linarith) ht0.ne'
  have h3 := hT1' t h1
  have h4 := hT2' t h2
  have hKδ : 0 < K + δ := by positivity
  refine ⟨?_, ?_⟩
  · rw [hlog]; linarith
  · rw [hlog]
    have h5 : (K + δ) * (Real.log t + (K * Real.log (3 * b₂) + δ * Real.log b₂) / (K + δ)) ≤
        (K + δ) * (δ / (K + δ) * t) := mul_le_mul_of_nonneg_left h4 hKδ.le
    have e1 : (K + δ) * (Real.log t + (K * Real.log (3 * b₂) + δ * Real.log b₂) / (K + δ)) =
        (K + δ) * Real.log t + (K * Real.log (3 * b₂) + δ * Real.log b₂) := by
      field_simp
    have e2 : (K + δ) * (δ / (K + δ) * t) = δ * t := by field_simp
    rw [e1, e2] at h5
    nlinarith

private theorem p244e_psmooth_upper_aux (b₁ b₂ δ : ℝ) (hb₁ : 1 < b₁) (hb₂ : b₁ ≤ b₂) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x y : ℝ, M ≤ x → Real.log x ^ b₁ ≤ y → y ≤ Real.log x ^ b₂ →
      (PsiSmooth x y : ℝ) ≤ x * Real.exp (-((1 - δ) * (Real.log x / Real.log y) *
        Real.log (Real.log x / Real.log y))) := by
  obtain ⟨Cπ, hC, hπ⟩ := p244d_cheb
  have hb₂1 : 1 < b₂ := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hρ : (2 : ℝ) ^ (-(1 - 1 / b₁)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
      have : 1 / b₁ < 1 := (div_lt_one (by linarith)).2 hb₁
      linarith)
  have hρ0 : 0 < 1 - (2 : ℝ) ^ (-(1 - 1 / b₁)) := by linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (1 / (1 - (2 : ℝ) ^ (-(1 - 1 / b₁)))) * (2 * Cπ / Real.log 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  obtain ⟨T₀, hT₀1, hT₀⟩ := p244e_asymp b₂ K δ hb₂1 hK0 hδ
  refine ⟨Real.exp (Real.exp T₀), ?_⟩
  intro x y hx hy1 hy2
  have hlam : Real.exp T₀ ≤ Real.log x := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)).2 hx
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (Real.exp T₀)
    have := Real.exp_pos T₀
    linarith
  have hx0 : 0 < x := by linarith
  have hlamE : Real.exp 1 ≤ Real.log x := (Real.exp_le_exp.2 hT₀1).trans hlam
  have hlam0 : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlam
  have ht : T₀ ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hlam0).2 hlam
  obtain ⟨h1, h2⟩ := hT₀ (Real.log (Real.log x)) ht
  obtain ⟨hy2e, hL1, hL2, hLge⟩ := p244e_L_bounds (Real.log x) b₁ b₂ y hlamE hb₁ hb₂ hy1 hy2
  have hL0 : 0 < Real.log y := by linarith
  have hy0 : 0 < y := by linarith
  -- u ≥ λ / (b₂ log λ)
  have hll0 : 0 < Real.log (Real.log x) := by linarith
  have hu_lb : Real.log x / (b₂ * Real.log (Real.log x)) ≤ Real.log x / Real.log y :=
    div_le_div_of_nonneg_left hlam0.le hL0 hL2
  have hlogu : Real.log (Real.log x) - Real.log (b₂ * Real.log (Real.log x)) ≤
      Real.log (Real.log x / Real.log y) := by
    have h3 : Real.log (Real.log x / (b₂ * Real.log (Real.log x))) ≤ Real.log (Real.log x / Real.log y) :=
      Real.log_le_log (by positivity) hu_lb
    rwa [Real.log_div hlam0.ne' (by positivity)] at h3
  have hu1 : 1 < Real.log x / Real.log y := by
    have h3 : (1 : ℝ) < Real.log x / (b₂ * Real.log (Real.log x)) := by
      rw [lt_div_iff₀ (by positivity), one_mul]
      have hb2t : b₂ * Real.log (Real.log x) ≤ Real.exp (Real.log (Real.log x) / 2) := by
        rw [← Real.exp_log (show 0 < b₂ * Real.log (Real.log x) by positivity)]
        exact Real.exp_le_exp.2 h1
      have h4 : Real.exp (Real.log (Real.log x) / 2) < Real.exp (Real.log (Real.log x)) :=
        Real.exp_lt_exp.2 (by linarith)
      rw [Real.exp_log hlam0] at h4
      linarith
    exact h3.trans_le hu_lb
  have hK : (1 / (1 - (2 : ℝ) ^ (-(1 - 1 / b₁)))) * (2 * Cπ / Real.log 2) *
      (Real.log (3 * b₂) + Real.log (Real.log (Real.log x))) ≤
      δ * Real.log (Real.log x / Real.log y) := by
    rw [← hKdef]
    have h5 : δ * (Real.log (Real.log x) - Real.log (b₂ * Real.log (Real.log x))) ≤
        δ * Real.log (Real.log x / Real.log y) := mul_le_mul_of_nonneg_left hlogu hδ.le
    linarith
  exact p244e_upper_core Cπ b₁ b₂ δ hC hπ hb₁ hb₂ x y hx1 hlamE hy1 hy2 hu1 hK

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244e_psmooth_upper (b₁ b₂ δ : ℝ) (hb₁ : 1 < b₁) (hb₂ : b₁ ≤ b₂) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x y : ℝ, M ≤ x → Real.log x ^ b₁ ≤ y → y ≤ Real.log x ^ b₂ →
      (PsiSmooth x y : ℝ) ≤ x * Real.exp (-((1 - δ) * (Real.log x / Real.log y) *
        Real.log (Real.log x / Real.log y))) :=
  p244e_psmooth_upper_aux b₁ b₂ δ hb₁ hb₂ hδ
