/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.howe_construction_grh`, Prove2Me theorem 3e28fe2e-e71c-594a-b0dd-ad66d899a94e
  https://prove2.me/theorems/3e28fe2e-e71c-594a-b0dd-ad66d899a94e
Submission b48542d9-9bc5-4a1a-83dc-e2be46102472 by vincentmele,
  submitted 2026-12-24 16:56 UTC, accepted 2026-12-24 17:13 UTC.
Statement by vincentmele, published 2026-12-24 16:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_howe_construction_grh`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_ACarmichael_fourier_subset_count
import Theorems.Thm_HigherCarmichael_character_gap
open Real Filter
open scoped Topology

namespace HigherCarmichael

private lemma one_sub_cos_ge' (t : ℝ) (ht : |t| ≤ Real.pi) : 2 / Real.pi ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by
  have hpi := Real.pi_pos
  have hs : 2 / Real.pi * (|t| / 2) ≤ Real.sin (|t| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have hc : Real.cos t = 1 - 2 * Real.sin (|t| / 2) ^ 2 := by
    rw [← Real.cos_abs t]
    have h2 : |t| = 2 * (|t| / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul, Real.cos_sq']
    ring
  have h0 : 0 ≤ 2 / Real.pi * (|t| / 2) := by positivity
  have h1 : (2 / Real.pi * (|t| / 2)) ^ 2 ≤ Real.sin (|t| / 2) ^ 2 := pow_le_pow_left₀ h0 hs 2
  have h3 : (2 / Real.pi * (|t| / 2)) ^ 2 = t ^ 2 / Real.pi ^ 2 := by
    rw [← sq_abs t]; field_simp
  rw [hc]
  have : 2 / Real.pi ^ 2 * t ^ 2 = 2 * (t ^ 2 / Real.pi ^ 2) := by ring
  rw [this]; linarith

private lemma core_subset {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (S : Finset ℕ) (g : ℕ → G)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ ^ 2 ≤ 1 / 48) (k : ℕ) (hk2 : 2 * k ≤ S.card)
    (hkb : Real.log (8 * Fintype.card G) / (4 * γ ^ 2) ≤ k)
    (hgap : ∀ ψ : G →* ℂˣ, ψ ≠ 1 → (S.card : ℝ) * γ ≤
      ∑ i ∈ S, |Complex.arg ((ψ (g i) : ℂˣ) : ℂ)| / (2 * Real.pi)) :
    ∃ B ⊆ S, 2 ≤ B.card ∧ ∏ i ∈ B, g i = 1 := by
  have hpi := Real.pi_pos
  have hn : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hlog1 : 1 ≤ Real.log (8 * Fintype.card G) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith
  have hγ4 : 0 < 4 * γ ^ 2 := by positivity
  have hk' : Real.log (8 * Fintype.card G) ≤ 4 * γ ^ 2 * k := by
    rw [div_le_iff₀ hγ4] at hkb; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk12 : (12 : ℝ) ≤ k := by nlinarith
  have hk12' : 12 * Real.log (8 * Fintype.card G) ≤ k := by nlinarith
  have hkpos : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hSpos : 0 < S.card := by omega
  have hSr : (0 : ℝ) < S.card := by exact_mod_cast hSpos
  have key := ACarmichael.fourier_subset_count (G := G) (ι := ℕ) (κ := Unit) S (∅ : Finset Unit) g
    (fun _ => 1) k (8 * γ ^ 2) (1 / 2) hkpos hk2 (by positivity) (by norm_num) (by norm_num)
    (by
      rw [← Real.log_le_iff_le_exp (by positivity)]; nlinarith)
    (by
      have : 8 * (Fintype.card G : ℝ) ≤ Real.exp ((1 / 2) ^ 2 * k / 3) := by
        rw [← Real.log_le_iff_le_exp (by positivity)]; nlinarith
      have h2 : Real.exp (-((1 / 2 : ℝ) ^ 2 * k / 3)) = (Real.exp ((1 / 2) ^ 2 * k / 3))⁻¹ :=
        Real.exp_neg _
      rw [h2, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact this)
    ∅ (by simp)
    (by
      intro χ hχ
      right
      set ψ : G →* ℂˣ := χ.toHomUnits with hψdef
      have hψ : ψ ≠ 1 := by
        intro h
        apply hχ
        ext x
        have := congrArg (fun f : G →* ℂˣ => ((f x : ℂˣ) : ℂ)) h
        simpa [hψdef] using this
      have hg := hgap ψ hψ
      have hnorm : ∀ x : G, ‖χ x‖ = 1 := by
        intro x
        apply Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card G)
        · rw [← map_pow, pow_card_eq_one, map_one]
        · exact Fintype.card_ne_zero
      have hre : ∀ x : G, (χ x).re = Real.cos (Complex.arg (χ x)) := by
        intro x
        have hne : χ x ≠ 0 := by
          intro h; have := hnorm x; rw [h] at this; simp at this
        rw [Complex.cos_arg hne, hnorm x, div_one]
      set θ : ℕ → ℝ := fun i => Complex.arg (χ (g i)) with hθ
      have hψθ : ∀ i, Complex.arg ((ψ (g i) : ℂˣ) : ℂ) = θ i := fun i => rfl
      have hsum1 : (S.card : ℝ) * γ ≤ (∑ i ∈ S, |θ i|) / (2 * Real.pi) := by
        rw [← Finset.sum_div] at hg
        exact hg
      have hsum2 : 2 * Real.pi * ((S.card : ℝ) * γ) ≤ ∑ i ∈ S, |θ i| := by
        rw [le_div_iff₀ (by positivity)] at hsum1; linarith
      have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => |θ i|)
      have hpos0 : 0 ≤ 2 * Real.pi * ((S.card : ℝ) * γ) := by positivity
      have hsq : (2 * Real.pi * ((S.card : ℝ) * γ)) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, θ i ^ 2 := by
        calc (2 * Real.pi * ((S.card : ℝ) * γ)) ^ 2 ≤ (∑ i ∈ S, |θ i|) ^ 2 :=
              pow_le_pow_left₀ hpos0 hsum2 2
          _ ≤ _ := by simpa [sq_abs] using hcs
      have hθ2 : 4 * Real.pi ^ 2 * (S.card : ℝ) * γ ^ 2 ≤ ∑ i ∈ S, θ i ^ 2 := by
        have : (S.card : ℝ) * (4 * Real.pi ^ 2 * (S.card : ℝ) * γ ^ 2) ≤ (S.card : ℝ) * ∑ i ∈ S, θ i ^ 2 := by
          nlinarith
        exact le_of_mul_le_mul_left this hSr
      have hterm : ∀ i ∈ S, 2 / Real.pi ^ 2 * θ i ^ 2 ≤ 1 - (χ (g i)).re := by
        intro i _
        rw [hre]
        exact one_sub_cos_ge' _ (Complex.abs_arg_le_pi _)
      calc 8 * γ ^ 2 * (S.card : ℝ) = 2 / Real.pi ^ 2 * (4 * Real.pi ^ 2 * (S.card : ℝ) * γ ^ 2) := by
            field_simp; ring
        _ ≤ 2 / Real.pi ^ 2 * ∑ i ∈ S, θ i ^ 2 := by gcongr
        _ = ∑ i ∈ S, 2 / Real.pi ^ 2 * θ i ^ 2 := by rw [Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum hterm)
  have hpos : (0 : ℝ) < 2 ^ (∅ : Finset Unit).card * ((S.card : ℝ) / k) ^ ((1 - (1 / 2 : ℝ)) * k) /
      (2 * (Fintype.card G : ℝ)) := by
    apply div_pos
    · apply mul_pos (by positivity)
      apply Real.rpow_pos_of_pos
      positivity
    · positivity
  have hcard := lt_of_lt_of_le hpos key
  have hne : (((S.powerset ×ˢ (∅ : Finset Unit).powerset).filter (fun BK : Finset ℕ × Finset Unit =>
        (∏ i ∈ BK.1, g i) * (∏ j ∈ BK.2, (fun _ : Unit => (1 : G)) j) = 1 ∧
        (1 - (1 / 2 : ℝ)) * k ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + 1 / 2) * k))).Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hcard
  obtain ⟨⟨B, K⟩, hBK⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hBK
  obtain ⟨⟨hB, hK⟩, hprod, hlo, _⟩ := hBK
  refine ⟨B, hB, ?_, ?_⟩
  · have : (2 : ℝ) ≤ B.card := by nlinarith
    exact_mod_cast this
  · simpa using hprod

private lemma big_eventually (K η : ℝ) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → K * (Real.log x) ^ 2 ≤ x ^ η := by
  set A : ℝ := K * 16 / η ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max 1 (A ^ (2 / η)), le_max_left _ _, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hl : Real.log x ≤ x ^ (η / 4) / (η / 4) := Real.log_le_rpow_div hxpos.le (by positivity)
  have hl2 : (Real.log x) ^ 2 ≤ (x ^ (η / 4) / (η / 4)) ^ 2 := pow_le_pow_left₀ hlog0 hl 2
  have hxe : (x ^ (η / 4)) ^ 2 = x ^ (η / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
  have hAx : A ≤ x ^ (η / 2) := by
    have h1 : A ^ (2 / η) ≤ x := le_trans (le_max_right _ _) hx
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) h1 (by positivity : (0:ℝ) ≤ η / 2)
    rwa [← Real.rpow_mul hA0, show 2 / η * (η / 2) = 1 by field_simp, Real.rpow_one] at h2
  have hxe2 : x ^ η = x ^ (η / 2) * x ^ (η / 2) := by
    rw [← Real.rpow_add hxpos]; congr 1; ring
  have hxp : 0 ≤ x ^ (η / 2) := Real.rpow_nonneg hxpos.le _
  calc K * (Real.log x) ^ 2 ≤ K * (x ^ (η / 2) * 16 / η ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hK
        calc (Real.log x) ^ 2 ≤ (x ^ (η / 4) / (η / 4)) ^ 2 := hl2
          _ = x ^ (η / 2) * 16 / η ^ 2 := by rw [div_pow, hxe]; field_simp; ring
    _ = A * x ^ (η / 2) := by rw [hA]; ring
    _ ≤ x ^ (η / 2) * x ^ (η / 2) := by nlinarith
    _ = x ^ η := hxe2.symm

private lemma prelim_bounds (η x : ℝ) (hη : 0 < η) (L : ℕ) (hL : 2 ≤ L) (P : Finset ℕ) (hx64 : 64 ≤ x)
    (hP : ∀ p ∈ P, x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x)
    (hG1 : x ^ (1 / 2 + η) * Real.log (L * x) ≤ (P.card : ℝ)) :
    1 ≤ Real.log x ∧ 8 ≤ (P.card : ℝ) ∧ (P.card : ℝ) ≤ x := by
  have hxpos : 0 < x := by linarith
  have hx1' : 1 ≤ x := by linarith
  have hlogx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    have := Real.exp_one_lt_d9
    linarith
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogLx : Real.log x ≤ Real.log (L * x) :=
    Real.log_le_log hxpos (by nlinarith)
  have hxh : (8 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc (8 : ℝ) = Real.sqrt 64 := by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx64
  have hxe : x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 + η) :=
    Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  refine ⟨hlogx, by nlinarith, ?_⟩
  have hsub : P ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro p hp
    obtain ⟨h1, h2⟩ := hP p hp
    have hp0 : 0 < p := by
      have : (0 : ℝ) < p := by linarith
      exact_mod_cast this
    rw [Finset.mem_Icc]
    exact ⟨hp0, Nat.le_floor h2⟩
  have := Finset.card_le_card hsub
  simp only [Nat.card_Icc] at this
  calc (P.card : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast this
    _ ≤ x := Nat.floor_le hxpos.le

private lemma hE_bound (C₁ x η N : ℝ) (L : ℕ) (hC₁ : 1 ≤ C₁) (hx64 : 64 ≤ x) (hlogx : 1 ≤ Real.log x)
    (hL : 2 ≤ L) (hC1x : C₁ * (Real.log x) ^ 2 ≤ x ^ η)
    (hG1 : x ^ (1 / 2 + η) * Real.log (L * x) ≤ N) :
    Real.sqrt x * (Real.log x) ^ 2 * Real.log (L * x) ≤ N / C₁ := by
  have hxpos : 0 < x := by linarith
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogLx : Real.log x ≤ Real.log (L * x) :=
    Real.log_le_log hxpos (by nlinarith)
  rw [le_div_iff₀ (by linarith)]
  have h1 : x ^ (1 / 2 + η) = Real.sqrt x * x ^ η := by
    rw [Real.rpow_add hxpos, Real.sqrt_eq_rpow]
  have hLx0 : 0 ≤ Real.log (L * x) := by linarith
  calc Real.sqrt x * (Real.log x) ^ 2 * Real.log (L * x) * C₁
      = Real.sqrt x * (C₁ * (Real.log x) ^ 2) * Real.log (L * x) := by ring
    _ ≤ Real.sqrt x * x ^ η * Real.log (L * x) := by
        gcongr
    _ = x ^ (1 / 2 + η) * Real.log (L * x) := by rw [h1]
    _ ≤ N := hG1

private lemma arith_core (C₁ x η N Lr d : ℝ) (hC₁ : 1 ≤ C₁) (hx64 : 64 ≤ x) (hlogx : 1 ≤ Real.log x)
    (hL' : 2 ≤ Lr) (hN8 : 8 ≤ N) (hNx : N ≤ x) (hd : 1 ≤ d) (hdL : d ≤ Lr)
    (hK : 80000 * C₁ ^ 2 * (Real.log x) ^ 2 ≤ x ^ η) (hG2 : x ^ (2 + η) * Real.log Lr ≤ N ^ 3) :
    0 < N / (100 * C₁ * x * Real.log x) ∧ (N / (100 * C₁ * x * Real.log x)) ^ 2 ≤ 1 / 48 ∧
      ((⌈Real.log (8 * d) / (4 * (N / (100 * C₁ * x * Real.log x)) ^ 2)⌉₊ : ℕ) : ℝ) ≤ N / 4 := by
  have hxpos : 0 < x := by linarith
  have hlogL : 0 < Real.log Lr := Real.log_pos (by linarith)
  have hQ : 0 < 100 * C₁ * x * Real.log x := by positivity
  set γ : ℝ := N / (100 * C₁ * x * Real.log x) with hγ
  have hγpos : 0 < γ := by positivity
  have hγ100 : γ ≤ 1 / 100 := by
    rw [hγ, div_le_iff₀ hQ]
    nlinarith [mul_le_mul_of_nonneg_left hlogx (by positivity : 0 ≤ C₁ * x)]
  have hγ2 : γ ^ 2 ≤ 1 / 48 := by nlinarith
  refine ⟨hγpos, hγ2, ?_⟩
  have hk_lt : ((⌈Real.log (8 * d) / (4 * γ ^ 2)⌉₊ : ℕ) : ℝ) < Real.log (8 * d) / (4 * γ ^ 2) + 1 :=
    Nat.ceil_lt_add_one (by
      apply div_nonneg
      · apply Real.log_nonneg; nlinarith
      · positivity)
  have hlog8 : Real.log (8 * d) ≤ 4 * Real.log Lr := by
    have h0 : Real.log (8 * d) ≤ Real.log (8 * Lr) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h8 : Real.log (8 * Lr) = Real.log 8 + Real.log Lr :=
      Real.log_mul (by norm_num) (by positivity)
    have h8' : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have : Real.log 2 ≤ Real.log Lr := Real.log_le_log (by norm_num) hL'
    linarith
  have hlogLγ : Real.log Lr ≤ γ ^ 2 * N / 8 := by
    have hγeq : γ ^ 2 * N / 8 = N ^ 3 / (8 * (100 * C₁ * x * Real.log x) ^ 2) := by
      rw [hγ]; field_simp
    rw [hγeq, le_div_iff₀ (by positivity)]
    have hxη : x ^ (2 + η) = x ^ 2 * x ^ η := by
      rw [Real.rpow_add hxpos]; norm_cast
    calc Real.log Lr * (8 * (100 * C₁ * x * Real.log x) ^ 2)
        = (80000 * C₁ ^ 2 * (Real.log x) ^ 2) * (x ^ 2 * Real.log Lr) := by ring
      _ ≤ x ^ η * (x ^ 2 * Real.log Lr) := by gcongr
      _ = x ^ (2 + η) * Real.log Lr := by rw [hxη]; ring
      _ ≤ N ^ 3 := hG2
  have h1 : Real.log (8 * d) / (4 * γ ^ 2) ≤ (4 * Real.log Lr) / (4 * γ ^ 2) :=
    div_le_div_of_nonneg_right hlog8 (by positivity)
  have h2 : (4 * Real.log Lr) / (4 * γ ^ 2) = Real.log Lr / γ ^ 2 := by
    field_simp
  have h3 : Real.log Lr / γ ^ 2 ≤ N / 8 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

private lemma finish_construction (m L : ℕ) (hL : 2 ≤ L) (P S B : Finset ℕ)
    (hP : ∀ p ∈ P, InHoweP m L p) (hSP : S ⊆ P) (hBS : B ⊆ S) (hB2 : 2 ≤ B.card)
    (D : Subgroup (ZMod L)ˣ) (g : ℕ → D)
    (hg : ∀ i ∈ S, ((g i : D) : (ZMod L)ˣ) =
      if h : Nat.Coprime i L then ZMod.unitOfCoprime i h else 1)
    (hBprod : ∏ i ∈ B, g i = 1) :
    ∃ n : ℕ, InHoweC m L n ∧ 2 ≤ n.primeFactors.card ∧ ∀ p ∈ n.primeFactors, p ∈ P := by
  have hBP : ∀ p ∈ B, p ∈ P := fun p hp => hSP (hBS hp)
  have hBprime : ∀ p ∈ B, p.Prime := fun p hp => (hP p (hBP p hp)).1
  have hcop : ∀ p ∈ B, Nat.Coprime p L := fun p hp =>
    (Nat.Prime.coprime_iff_not_dvd (hBprime p hp)).2 (hP p (hBP p hp)).2.1
  set n : ℕ := ∏ p ∈ B, p with hn
  have hpf : n.primeFactors = B := Nat.primeFactors_prod hBprime
  have hn0 : n ≠ 0 := by
    rw [hn, Finset.prod_ne_zero_iff]
    intro p hp; exact (hBprime p hp).ne_zero
  have hn1 : n ≠ 1 := by
    intro h
    rw [h, Nat.primeFactors_one] at hpf
    rw [← hpf] at hB2; simp at hB2
  refine ⟨n, ⟨?_, ?_, ?_, ?_⟩, by rw [hpf]; exact hB2, by rw [hpf]; exact hBP⟩
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      have hpp := hBprime p hp
      show IsRelPrime p q
      rw [Irreducible.isRelPrime_iff_not_dvd hpp]
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hpp (hBprime q hq)).1 hd)
    · intro p hp; exact (hBprime p hp).prime.squarefree
  · omega
  · have hprodU : ∏ i ∈ B, (if h : Nat.Coprime i L then ZMod.unitOfCoprime i h else 1) = 1 := by
      have := congrArg D.subtype hBprod
      rw [map_prod, map_one] at this
      refine Eq.trans (Finset.prod_congr rfl (fun i hi => ?_)) this
      exact (hg i (hBS hi)).symm
    have hcast : ((n : ℕ) : ZMod L) = 1 := by
      have h1 : ((n : ℕ) : ZMod L) = ∏ i ∈ B, ((i : ℕ) : ZMod L) := by rw [hn]; push_cast; rfl
      have h2 : ∏ i ∈ B, ((i : ℕ) : ZMod L) = ((∏ i ∈ B, (if h : Nat.Coprime i L
          then ZMod.unitOfCoprime i h else 1) : (ZMod L)ˣ) : ZMod L) := by
        rw [Units.coe_prod]
        apply Finset.prod_congr rfl
        intro i hi
        simp only [dif_pos (hcop i hi), ZMod.coe_unitOfCoprime]
      rw [h1, h2, hprodU]; simp
    exact (ZMod.natCast_eq_natCast_iff n 1 L).1 (by simpa using hcast)
  · intro p hp
    rw [hpf] at hp
    exact hP p (hBP p hp)

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_howe_construction_grh (hGRH : ABCarmichael.GRHStatement) (η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, X₀ ≤ x → ∀ L : ℕ, 2 ≤ L → ∀ P : Finset ℕ,
      (∀ p ∈ P, InHoweP m L p ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x) →
      x ^ (1 / 2 + η) * Real.log (L * x) ≤ (P.card : ℝ) →
      x ^ (2 + η) * Real.log L ≤ (P.card : ℝ) ^ 3 →
      ∃ n : ℕ, InHoweC m L n ∧ 2 ≤ n.primeFactors.card ∧ ∀ p ∈ n.primeFactors, p ∈ P := by
  obtain ⟨C₁, X₁, hC₁, hgap⟩ := character_gap hGRH
  obtain ⟨X₂, hX₂1, hX₂⟩ := big_eventually (80000 * C₁ ^ 2) η (by positivity) hη
  refine ⟨max (max X₁ X₂) 64, ?_⟩
  intro m hm x hx L hL P hP hG1 hG2
  have hx1 : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx64 : (64 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hlogx, hN8, hNx⟩ := prelim_bounds η x hη L hL P hx64
    (fun p hp => (hP p hp).2) hG1
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hC1x : C₁ * (Real.log x) ^ 2 ≤ x ^ η := by
    have h1 := hX₂ x hx2
    have h2 : C₁ ≤ 80000 * C₁ ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.log x))
    exact le_trans h3 h1
  have hE := hE_bound C₁ x η (P.card : ℝ) L hC₁ hx64 hlogx hL hC1x hG1
  have hcop : ∀ p ∈ P, Nat.Coprime p L := by
    intro p hp
    obtain ⟨⟨hpp, hpL, _⟩, _, _⟩ := hP p hp
    exact (Nat.Prime.coprime_iff_not_dvd hpp).2 hpL
  obtain ⟨S, hSP, hS2, hψ⟩ := hgap x hx1 L hL P
    (fun p hp => ⟨(hP p hp).1.1, (hP p hp).2.1, (hP p hp).2.2, hcop p hp⟩)
    (by have h : (1 : ℝ) ≤ (P.card : ℝ) := by linarith
        exact_mod_cast h) hE
  have : NeZero L := ⟨by omega⟩
  set toUnit : ℕ → (ZMod L)ˣ := fun p => if h : Nat.Coprime p L then ZMod.unitOfCoprime p h else 1
    with htU
  set D : Subgroup (ZMod L)ˣ := Subgroup.closure (toUnit '' (S : Set ℕ)) with hD
  have hψ' : ∀ ψ : D →* ℂˣ, ψ ≠ 1 →
      (S.card : ℝ) * ((P.card : ℝ) / (100 * C₁ * x * Real.log x)) ≤
        ∑ p : S, |Complex.arg (((ψ (⟨toUnit p.1,
          Subgroup.subset_closure ⟨p.1, p.2, rfl⟩⟩ : D)) : ℂˣ) : ℂ)| / (2 * Real.pi) := hψ
  classical
  have : Fintype D := Fintype.ofFinite D
  have hDcard : (Fintype.card D : ℝ) ≤ L := by
    have h1 : Fintype.card D ≤ Fintype.card (ZMod L)ˣ := Fintype.card_le_of_injective _
      (Subtype.val_injective)
    have h2 : Fintype.card (ZMod L)ˣ ≤ Fintype.card (ZMod L) :=
      Fintype.card_le_of_injective _ Units.val_injective
    rw [ZMod.card] at h2
    exact_mod_cast le_trans h1 h2
  have hDpos : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  obtain ⟨hγpos, hγ2, hkN⟩ := arith_core C₁ x η (P.card : ℝ) L (Fintype.card D) hC₁ hx64 hlogx
    hL' hN8 hNx hDpos hDcard (hX₂ x hx2) hG2
  set γ : ℝ := (P.card : ℝ) / (100 * C₁ * x * Real.log x) with hγ
  set k : ℕ := ⌈Real.log (8 * Fintype.card D) / (4 * γ ^ 2)⌉₊ with hk
  have hkb : Real.log (8 * Fintype.card D) / (4 * γ ^ 2) ≤ k := Nat.le_ceil _
  have hk2 : 2 * k ≤ S.card := by
    have : (2 * k : ℝ) ≤ S.card := by linarith
    exact_mod_cast this
  let g : ℕ → D := fun i => if h : i ∈ S then
    (⟨toUnit i, Subgroup.subset_closure ⟨i, h, rfl⟩⟩ : D) else 1
  have hgapD : ∀ ψ : D →* ℂˣ, ψ ≠ 1 → (S.card : ℝ) * γ ≤
      ∑ i ∈ S, |Complex.arg ((ψ (g i) : ℂˣ) : ℂ)| / (2 * Real.pi) := by
    intro ψ hψ1
    have h := hψ' ψ hψ1
    have e : ∑ p : S, |Complex.arg (((ψ (⟨toUnit p.1,
          Subgroup.subset_closure ⟨p.1, p.2, rfl⟩⟩ : D)) : ℂˣ) : ℂ)| / (2 * Real.pi) =
        ∑ i ∈ S, |Complex.arg ((ψ (g i) : ℂˣ) : ℂ)| / (2 * Real.pi) := by
      rw [← Finset.sum_coe_sort S (fun i => |Complex.arg ((ψ (g i) : ℂˣ) : ℂ)| / (2 * Real.pi))]
      apply Finset.sum_congr rfl
      intro p _
      simp only [g, dif_pos p.2]
    rw [← e]; exact h
  obtain ⟨B, hBS, hB2, hBprod⟩ := core_subset (G := D) S g γ hγpos hγ2 k hk2 hkb hgapD
  refine finish_construction m L hL P S B (fun p hp => (hP p hp).1) hSP hBS hB2 D g ?_ hBprod
  intro i hi
  simp only [g, dif_pos hi]
  rfl
