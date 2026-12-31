/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_upper`, Prove2Me theorem 9dd5e9c5-9ce9-50e2-b319-7d6af2f7a68d
  https://prove2.me/theorems/9dd5e9c5-9ce9-50e2-b319-7d6af2f7a68d
Submission 1a3d3805-c61c-4d64-9644-9f74dab3789e by vincentmele,
  submitted 2026-12-30 06:34 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 06:10 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_upper`;
  11 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246i_kernel
import Theorems.Thm_LarsenShiftedCarmichael_p246i_abel
import Theorems.Thm_KStar_IdealCounting_card_ideals_le_tuples
import Theorems.Thm_KStar_IdealCounting_card_tuples_le

/-!
# The residue and the ideal count are `O_n((log|Δ|)^{n-1})` times linear

Write `P(k) = ∑_{m ≤ k} τ_m`, `Ω(y) = (1/n!) ∑_{m ≤ y} τ_m (y-m)^n`, `D = |Δ|`, `L = log D`. From `p246i_kernel`,
`Ω(y) = κ y^{n+1}/(n+1)! + Z₀ y^n/n! + E(y)` with `|Z₀| ≤ √D κ` and `|E(y)| ≤ A D^{1+1/2n} y^{n-1/2-1/2n} S`,
`S = ∑_m τ_m m^{-3/2-1/2n}`; `S ≤ 26 c₀` by `p246i_abel` and the crude bound `P(k) ≤ k (1 + log k)^{n-1} ≤ c₀ k^{5/4}`
(`KStar.IdealCounting`), `c₀ = (4(n-1))^{n-1}`.
* Residue: `Ω(y) ≤ y^n P(y)/n!` at `y = D Y`, `Y = 2(n+1) + (n+1)! A S`.
* Linear bound: `Ω(2k) ≥ k^n P(k)/n!`; for `k ≥ D Y₂`, `Y₂ = (n! A S 2^n)^2`, this gives `P(k) ≤ (2^{n+1} κ + 1) k`;
  for smaller `k` the crude bound.
-/

open NumberField nonZeroDivisors

namespace P246iUpper

variable (K : Type) [Field K] [NumberField K]

private lemma card_le_eq_sum (M : ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ M} =
      ∑ m ∈ Finset.Icc 1 M, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} := by
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 M = Finset.Ioc 0 M from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (M.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

private lemma card_ne_bot (M : ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ M} =
      Nat.card {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ Ideal.absNorm I ≤ M} :=
  Nat.card_congr
    { toFun := fun I => ⟨(I.1 : Ideal (𝓞 K)),
        fun h => Ideal.absNorm_ne_zero_of_nonZeroDivisors I.1 (by rw [h, Ideal.absNorm_bot]), I.2⟩
      invFun := fun J => ⟨⟨J.1, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
          (fun h => J.2.1 (Ideal.absNorm_eq_zero_iff.mp h))⟩, J.2.2⟩
      left_inv := fun I => rfl
      right_inv := fun J => rfl }

/-- `P(k) ≤ k (1 + log k)^{n-1}`. -/
private lemma P_le (j : ℕ) (hj : Module.finrank ℚ K = j + 1) (k : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 k, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) ≤
      (k : ℝ) * (1 + Real.log k) ^ j := by
  have h1 := KStar.IdealCounting.card_ideals_le_tuples K k
  rw [hj] at h1
  have h2 := KStar.IdealCounting.card_tuples_le j k hk
  rw [← card_ne_bot, card_le_eq_sum] at h1
  have : ((∑ m ∈ Finset.Icc 1 k, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℕ) : ℝ) ≤
      (((Fintype.piFinset fun _ : Fin (j + 1) => Finset.Icc 1 k).filter (fun a => ∏ i, a i ≤ k)).card : ℝ) := by
    exact_mod_cast h1
  push_cast at this
  exact this.trans h2

/-- `(1 + log k)^j ≤ (4j)^j k^{1/4}` for `j ≥ 1`, `k ≥ 1`. -/
private lemma log_pow_le (j : ℕ) (hj : 1 ≤ j) (k : ℝ) (hk : 1 ≤ k) :
    (1 + Real.log k) ^ j ≤ (4 * (j : ℝ)) ^ j * k ^ (1 / 4 : ℝ) := by
  have hk0 : 0 < k := by linarith
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set u : ℝ := k ^ (1 / (4 * (j : ℝ))) with hudef
  have hu0 : 0 < u := Real.rpow_pos_of_pos hk0 _
  have hlog : Real.log k = 4 * (j : ℝ) * Real.log u := by
    rw [hudef, Real.log_rpow hk0]; field_simp
  have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have hu1 : 1 ≤ u := Real.one_le_rpow hk (by positivity)
  have h1 : 1 + Real.log k ≤ 4 * (j : ℝ) * u := by
    rw [hlog]; nlinarith
  have h0 : 0 ≤ 1 + Real.log k := by linarith [Real.log_nonneg hk]
  calc (1 + Real.log k) ^ j ≤ (4 * (j : ℝ) * u) ^ j := pow_le_pow_left₀ h0 h1 j
    _ = (4 * (j : ℝ)) ^ j * u ^ j := mul_pow _ _ _
    _ = (4 * (j : ℝ)) ^ j * k ^ (1 / 4 : ℝ) := by
        congr 1
        rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
        congr 1; field_simp

/-- `n!·m^{-n-1}·(m y)^e = …`: the rpow algebra of the remainder. -/
private lemma rem_alg (t q A E y e : ℝ) (n : ℕ) (hq : 0 < q) (hy : 0 ≤ y) :
    t / q ^ (n + 1) * (A * E * (q * y) ^ e) = A * E * y ^ e * (t * q ^ (e - ((n + 1 : ℕ) : ℝ))) := by
  rw [Real.mul_rpow hq.le hy, Real.rpow_sub hq e ((n + 1 : ℕ) : ℝ), Real.rpow_natCast]
  have : 0 < q ^ (n + 1) := by positivity
  field_simp


/-- `S = ∑ τ_m m^{-θ}` is at most `(n+1)^{2n+3}`, and the remainder is at most `A E y^e S`. -/
private lemma S_rem (n : ℕ) (hn2 : 2 ≤ n) (j : ℕ) (hnj : n = j + 1) (τ : ℕ → ℝ) (hτ0 : ∀ m, 0 ≤ τ m)
    (hP : ∀ k : ℕ, 1 ≤ k → ∑ m ∈ Finset.Icc 1 k, τ m ≤ (k : ℝ) * (1 + Real.log k) ^ j)
    (F : ℝ → ℝ) (A E e θ : ℝ) (heθ' : e - ((n + 1 : ℕ) : ℝ) = -θ)
    (h3 : ∀ w : ℝ, 0 < w → |F w| ≤ A * E * w ^ e) (hθ : θ = 3 / 2 + 1 / (2 * (n : ℝ))) :
    ∃ S : ℝ, 0 ≤ S ∧ S ≤ ((n : ℝ) + 1) ^ (2 * n + 3) ∧
      ∀ y : ℝ, 0 < y → |∑' m : ℕ, τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y)| ≤
        A * E * y ^ e * S := by
  have hj1 : 1 ≤ j := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hinv : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hinv4 : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set c₀ : ℝ := (4 * (j : ℝ)) ^ j with hc₀def
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hcrude : ∀ k : ℕ, 1 ≤ k → ∑ m ∈ Finset.Icc 1 k, τ m ≤ c₀ * (k : ℝ) ^ (5 / 4 : ℝ) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    refine (hP k hk).trans ?_
    have := log_pow_le j hj1 k hk1
    calc (k : ℝ) * (1 + Real.log k) ^ j ≤ (k : ℝ) * ((4 * (j : ℝ)) ^ j * (k : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left this hk0.le
      _ = c₀ * (k : ℝ) ^ (5 / 4 : ℝ) := by
          rw [hc₀def, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hk0, Real.rpow_one]; ring
  obtain ⟨_, habT⟩ := LarsenShiftedCarmichael.p246i_abel τ hτ0 c₀ (5 / 4) (by norm_num) hcrude
  obtain ⟨hsumS, htS⟩ := habT θ 1 (by rw [hθ]; linarith) le_rfl
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → ℝ, f = fun m => τ (m + 1) * ((m : ℝ) + 1) ^ (-θ) := ⟨_, rfl⟩
  rw [← hfdef] at hsumS
  have hfe : ∀ m, f m = τ (m + 1) * ((m : ℝ) + 1) ^ (-θ) := fun m => by rw [hfdef]
  have hf0 : ∀ m, 0 ≤ f m := fun m => by rw [hfe]; exact mul_nonneg (hτ0 _) (Real.rpow_nonneg (by positivity) _)
  refine ⟨∑' m, f m, tsum_nonneg hf0, ?_, ?_⟩
  · -- S ≤ 26 c₀ ≤ (n+1)^{2n+3}
    have hind : Summable (fun m : ℕ => if (1 : ℝ) < (m : ℝ) + 1 then f m else 0) :=
      Summable.of_nonneg_of_le (fun m => by split_ifs; exacts [hf0 m, le_rfl])
        (fun m => by split_ifs; exacts [le_rfl, hf0 m]) hsumS
    have e1 : ∑' m, f m = f 0 + ∑' m, f (m + 1) := hsumS.tsum_eq_zero_add
    have e2 : ∑' m : ℕ, (if (1 : ℝ) < (m : ℝ) + 1 then f m else 0) = ∑' m, f (m + 1) := by
      rw [hind.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_add, lt_irrefl, if_false, Nat.cast_add, Nat.cast_one]
      refine tsum_congr fun m => ?_
      rw [if_pos (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)]
    have hf00 : f 0 ≤ c₀ := by
      rw [hfe]; simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      have := hcrude 1 le_rfl
      simpa using this
    have htS' : ∑' m : ℕ, (if (1 : ℝ) < (m : ℝ) + 1 then f m else 0) ≤
        c₀ * (5 / 4) * 2 ^ θ * (1 + 1 / (θ - 5 / 4)) * (1 : ℝ) ^ ((5 / 4 : ℝ) - θ) := by
      have := htS
      simp only [← hfe] at this
      exact this
    rw [Real.one_rpow, mul_one] at htS'
    have h2θ : (2 : ℝ) ^ θ ≤ 4 := by
      calc (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hθ]; linarith)
        _ = 4 := by norm_num
    have hθ54 : 0 < θ - 5 / 4 := by rw [hθ]; linarith
    have h3θ : 1 + 1 / (θ - 5 / 4) ≤ 5 := by
      have : 1 / (θ - 5 / 4) ≤ 4 := by rw [div_le_iff₀ hθ54]; rw [hθ]; linarith
      linarith
    have h3θ0 : 0 ≤ 1 + 1 / (θ - 5 / 4) := by positivity
    have hb : ∑' m, f (m + 1) ≤ c₀ * 25 := by
      rw [← e2]
      refine htS'.trans ?_
      have : 0 ≤ c₀ * (5 / 4) := by positivity
      calc c₀ * (5 / 4) * 2 ^ θ * (1 + 1 / (θ - 5 / 4)) ≤ c₀ * (5 / 4) * 4 * 5 := by gcongr
        _ = c₀ * 25 := by ring
    have hS26 : ∑' m, f m ≤ 26 * c₀ := by rw [e1]; linarith
    refine hS26.trans ?_
    set N1 : ℝ := (n : ℝ) + 1 with hN1def
    have hN1 : (3 : ℝ) ≤ N1 := by linarith
    have h26 : (26 : ℝ) ≤ N1 ^ 3 := by
      calc (26 : ℝ) ≤ 3 ^ 3 := by norm_num
        _ ≤ N1 ^ 3 := pow_le_pow_left₀ (by norm_num) hN1 3
    have hc : c₀ ≤ N1 ^ (2 * n) := by
      rw [hc₀def]
      have h4j : 4 * (j : ℝ) ≤ N1 ^ 2 := by
        have : (n : ℝ) = (j : ℝ) + 1 := by rw [hnj]; push_cast; ring
        rw [hN1def, this]; nlinarith
      calc (4 * (j : ℝ)) ^ j ≤ (N1 ^ 2) ^ j := pow_le_pow_left₀ (by positivity) h4j j
        _ = N1 ^ (2 * j) := by rw [← pow_mul]
        _ ≤ N1 ^ (2 * n) := pow_le_pow_right₀ (by linarith) (by omega)
    calc 26 * c₀ ≤ N1 ^ 3 * N1 ^ (2 * n) := mul_le_mul h26 hc hc₀0 (by positivity)
      _ = N1 ^ (2 * n + 3) := by rw [← pow_add]; congr 1; omega
  · intro y hy
    obtain ⟨g, hgdef⟩ : ∃ g : ℕ → ℝ, g = fun m => τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y) :=
      ⟨_, rfl⟩
    have hge : ∀ m, g m = τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y) := fun m => by rw [hgdef]
    simp only [← hge]
    have hpt : ∀ m : ℕ, |g m| ≤ A * E * y ^ e * f m := by
      intro m
      have hq : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hτq : 0 ≤ τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) := by have := hτ0 (m + 1); positivity
      rw [hge, abs_mul, abs_of_nonneg hτq, hfe]
      calc τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * |F (((m : ℝ) + 1) * y)|
          ≤ τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * (A * E * (((m : ℝ) + 1) * y) ^ e) :=
            mul_le_mul_of_nonneg_left (h3 _ (by positivity)) hτq
        _ = A * E * y ^ e * (τ (m + 1) * ((m : ℝ) + 1) ^ (e - ((n + 1 : ℕ) : ℝ))) :=
            rem_alg _ _ _ _ _ _ n hq hy.le
        _ = A * E * y ^ e * (τ (m + 1) * ((m : ℝ) + 1) ^ (-θ)) := by rw [heθ']
    have hsa : Summable (fun m : ℕ => |g m|) :=
      Summable.of_nonneg_of_le (fun m => abs_nonneg _) hpt (hsumS.mul_left _)
    have hn : ‖∑' m, g m‖ ≤ ∑' m, ‖g m‖ :=
      norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsa)
    simp only [Real.norm_eq_abs] at hn
    calc |∑' m, g m| ≤ ∑' m, |g m| := hn
      _ ≤ ∑' m : ℕ, A * E * y ^ e * f m := Summable.tsum_le_tsum hpt hsa (hsumS.mul_left _)
      _ = A * E * y ^ e * ∑' m, f m := by rw [tsum_mul_left]

private lemma Omega_up (n j : ℕ) (τ : ℕ → ℝ) (hτ0 : ∀ m, 0 ≤ τ m)
    (hP : ∀ k : ℕ, 1 ≤ k → ∑ m ∈ Finset.Icc 1 k, τ m ≤ (k : ℝ) * (1 + Real.log k) ^ j) :
    ∀ y : ℝ, 1 ≤ y → (fun y => ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, τ m * (y - (m : ℝ)) ^ n / (n.factorial : ℝ)) y ≤
      y ^ n * (y * (1 + Real.log y) ^ j) / (n.factorial : ℝ) := by
  intro y hy
  simp only
  have hfl : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have hfy : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hfl1 : (1 : ℝ) ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfl
  calc ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, τ m * (y - (m : ℝ)) ^ n / (n.factorial : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, τ m * y ^ n / (n.factorial : ℝ) := by
        apply Finset.sum_le_sum; intro m hm
        have hm' : (m : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hm).2
        have hm1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have : (y - (m : ℝ)) ^ n ≤ y ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (hτ0 m)) (by positivity)
    _ = y ^ n * (∑ m ∈ Finset.Icc 1 ⌊y⌋₊, τ m) / (n.factorial : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun m _ => ?_; ring
    _ ≤ y ^ n * (y * (1 + Real.log y) ^ j) / (n.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (hP _ hfl).trans ?_
        have hl : Real.log ((⌊y⌋₊ : ℕ) : ℝ) ≤ Real.log y := Real.log_le_log (by linarith) hfy
        have hl0 : 0 ≤ Real.log ((⌊y⌋₊ : ℕ) : ℝ) := Real.log_nonneg hfl1
        exact mul_le_mul hfy (pow_le_pow_left₀ (by linarith) (by linarith) j) (by positivity) (by linarith)

private lemma Omega_low (n : ℕ) (τ : ℕ → ℝ) (hτ0 : ∀ m, 0 ≤ τ m) :
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ n * (∑ m ∈ Finset.Icc 1 k, τ m) / (n.factorial : ℝ) ≤
      (fun y => ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, τ m * (y - (m : ℝ)) ^ n / (n.factorial : ℝ)) (2 * (k : ℝ)) := by
  intro k hk
  simp only
  have hk2 : k ≤ ⌊2 * (k : ℝ)⌋₊ :=
    Nat.le_floor (by push_cast; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  calc (k : ℝ) ^ n * (∑ m ∈ Finset.Icc 1 k, τ m) / (n.factorial : ℝ)
      = ∑ m ∈ Finset.Icc 1 k, τ m * (k : ℝ) ^ n / (n.factorial : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun m _ => ?_; ring
    _ ≤ ∑ m ∈ Finset.Icc 1 k, τ m * (2 * (k : ℝ) - (m : ℝ)) ^ n / (n.factorial : ℝ) := by
        apply Finset.sum_le_sum; intro m hm
        have hm' : (m : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hm).2
        have : (k : ℝ) ^ n ≤ (2 * (k : ℝ) - (m : ℝ)) ^ n :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) n
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (hτ0 m)) (by positivity)
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * (k : ℝ)⌋₊, τ m * (2 * (k : ℝ) - (m : ℝ)) ^ n / (n.factorial : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hk2)
        intro m hm _
        have hm' : (m : ℝ) ≤ 2 * k := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hm).2
        have : 0 ≤ (2 * (k : ℝ) - (m : ℝ)) ^ n := pow_nonneg (by linarith) n
        exact div_nonneg (mul_nonneg (hτ0 m) this) (by positivity)

/-- The threshold `Y = (n+1)^{20n+21}`. -/
private lemma Y_bounds (n : ℕ) (hn2 : 2 ≤ n) (A : ℝ) (hA : A = ((n : ℝ) + 1) ^ (16 * (n + 1))) (S : ℝ) (hS0 : 0 ≤ S)
    (hS : S ≤ ((n : ℝ) + 1) ^ (2 * n + 3)) :
    1 ≤ ((n : ℝ) + 1) ^ (20 * n + 21) ∧
      2 * ((n : ℝ) + 1) + ((n + 1).factorial : ℝ) * A * S ≤ ((n : ℝ) + 1) ^ (20 * n + 21) ∧
      (n.factorial : ℝ) * A * S * 2 ^ n ≤ ((n : ℝ) + 1) ^ (20 * n + 21) ∧
      2 + Real.log (((n : ℝ) + 1) ^ (20 * n + 21)) ≤ 21 * ((n : ℝ) + 1) ^ 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set N1 : ℝ := (n : ℝ) + 1 with hN1def
  have hN1 : (3 : ℝ) ≤ N1 := by linarith
  have hN1p : (1 : ℝ) ≤ N1 := by linarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hf1 : (((n + 1).factorial : ℕ) : ℝ) ≤ N1 ^ (n + 1) := by
    calc (((n + 1).factorial : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
          exact_mod_cast Nat.factorial_le_pow (n + 1)
      _ = N1 ^ (n + 1) := by rw [hN1def]; push_cast; ring
  have hf2 : ((n.factorial : ℕ) : ℝ) ≤ N1 ^ n := by
    calc ((n.factorial : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ N1 ^ n := pow_le_pow_left₀ (Nat.cast_nonneg n) (by rw [hN1def]; linarith) n
  have h2n : (2 : ℝ) ^ n ≤ N1 ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
  refine ⟨one_le_pow₀ hN1p, ?_, ?_, ?_⟩
  · calc 2 * N1 + ((n + 1).factorial : ℝ) * A * S
        ≤ N1 ^ 2 + N1 ^ (n + 1) * N1 ^ (16 * (n + 1)) * N1 ^ (2 * n + 3) := by
          have h2N : 2 * N1 ≤ N1 ^ 2 := by nlinarith
          have : ((n + 1).factorial : ℝ) * A * S ≤ N1 ^ (n + 1) * N1 ^ (16 * (n + 1)) * N1 ^ (2 * n + 3) := by
            rw [hA]
            exact mul_le_mul (mul_le_mul hf1 le_rfl (by positivity) (by positivity)) hS hS0 (by positivity)
          linarith
      _ = N1 ^ 2 + N1 ^ (19 * n + 20) := by rw [← pow_add, ← pow_add]; congr 2; ring
      _ ≤ N1 ^ (19 * n + 20) + N1 ^ (19 * n + 20) := by
          have := pow_le_pow_right₀ hN1p (show 2 ≤ 19 * n + 20 by omega); linarith
      _ ≤ N1 ^ (20 * n + 21) := by
          rw [show 20 * n + 21 = (19 * n + 20) + (n + 1) by ring, pow_add N1 (19 * n + 20) (n + 1)]
          have h2' : 2 ≤ N1 ^ (n + 1) := le_trans (by linarith) (le_self_pow₀ hN1p (by omega))
          have hX0 : 0 ≤ N1 ^ (19 * n + 20) := by positivity
          have := mul_le_mul_of_nonneg_left h2' hX0
          linarith
  · have e : N1 ^ (20 * n + 19) = N1 ^ n * N1 ^ (16 * (n + 1)) * N1 ^ (2 * n + 3) * N1 ^ n := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have : (n.factorial : ℝ) * A * S * 2 ^ n ≤ N1 ^ (20 * n + 19) := by
      rw [e, hA]
      exact mul_le_mul (mul_le_mul (mul_le_mul hf2 le_rfl (by positivity) (by positivity)) hS hS0
        (by positivity)) h2n (by positivity) (by positivity)
    refine this.trans (pow_le_pow_right₀ hN1p (by omega))
  · rw [Real.log_pow]
    have hl : Real.log N1 ≤ N1 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hn' : ((20 * n + 21 : ℕ) : ℝ) = 20 * (n : ℝ) + 21 := by push_cast; ring
    rw [hn']
    have : (20 * (n : ℝ) + 21) * Real.log N1 ≤ (20 * (n : ℝ) + 21) * (N1 - 1) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    have : N1 - 1 = (n : ℝ) := by rw [hN1def]; ring
    nlinarith


set_option maxHeartbeats 4000000 in
/-- The abstract bookkeeping: residue and linear bound from the two-sided Riesz-mean estimates. -/
private lemma abstract_bounds (n j : ℕ) (hnj : n = j + 1) (hj1 : 1 ≤ j) (D L κ A E S e θ : ℝ)
    (hD0 : 0 < D) (hL : L = Real.log D) (hL1 : 1 ≤ L) (hsqD1 : 1 ≤ Real.sqrt D) (hsqDD : Real.sqrt D ≤ D)
    (hκ : 0 < κ) (hA0 : 0 ≤ A) (hE0 : 0 ≤ E) (hS0 : 0 ≤ S) (hen : e ≤ n) (he0 : 0 ≤ e)
    (heθ : e + θ = (n : ℝ) + 1) (hθ1 : 1 ≤ θ) (hEθ : E ≤ D ^ θ)
    (Y : ℝ) (hY1 : 1 ≤ Y) (hY1' : 2 * ((n : ℝ) + 1) + ((n + 1).factorial : ℝ) * A * S ≤ Y)
    (hY2 : (n.factorial : ℝ) * A * S * 2 ^ n ≤ Y) (hlogY : 2 + Real.log Y ≤ 21 * ((n : ℝ) + 1) ^ 2)
    (Ω : ℝ → ℝ) (P : ℕ → ℝ)
    (hP : ∀ k : ℕ, 1 ≤ k → P k ≤ (k : ℝ) * (1 + Real.log k) ^ j)
    (hΩup : ∀ y : ℝ, 1 ≤ y → Ω y ≤ y ^ n * (y * (1 + Real.log y) ^ j) / (n.factorial : ℝ))
    (hΩlow : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ n * P k / (n.factorial : ℝ) ≤ Ω (2 * (k : ℝ)))
    (hΩ : ∀ y : ℝ, 0 < y →
      |Ω y - κ * y ^ (n + 1) / ((n + 1).factorial : ℝ)| ≤
        Real.sqrt D * κ * y ^ n / (n.factorial : ℝ) + A * E * y ^ e * S) :
    κ ≤ (2 * ((n : ℝ) + 1) * (21 * ((n : ℝ) + 1) ^ 2) ^ j + 2) * L ^ j ∧
      ∀ k : ℕ, 1 ≤ k → P k ≤ ((21 * ((n : ℝ) + 1) ^ 2) ^ j + 2 ^ (n + 1) *
        (2 * ((n : ℝ) + 1) * (21 * ((n : ℝ) + 1) ^ 2) ^ j + 2) + 1) * L ^ j * (k : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by have : 2 ≤ n := by omega
                               exact_mod_cast this
  have hnf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hf : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hLj : 1 ≤ L ^ j := one_le_pow₀ hL1
  set M : ℝ := 21 * ((n : ℝ) + 1) ^ 2 with hMdef
  have hM0 : 0 ≤ M := by positivity
  -- log bounds
  have hlogle : ∀ t : ℝ, 1 ≤ t → t ≤ D * Y → (1 + Real.log t) ^ j ≤ M ^ j * L ^ j := by
    intro t ht1 ht
    have h0 : 0 ≤ 1 + Real.log t := by linarith [Real.log_nonneg ht1]
    have hl : Real.log t ≤ Real.log (D * Y) := Real.log_le_log (by linarith) ht
    rw [Real.log_mul hD0.ne' (by linarith)] at hl
    have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY1
    have h1 : 1 + Real.log t ≤ M * L := by rw [hMdef, ← hL] at *; nlinarith
    rw [← mul_pow]; exact pow_le_pow_left₀ h0 h1 j
  -- the residue
  have hκb : κ ≤ (2 * ((n : ℝ) + 1) * M ^ j + 2) * L ^ j := by
    set y₀ : ℝ := D * Y with hy₀def
    have hy₀1 : 1 ≤ y₀ := by nlinarith
    have hy₀0 : 0 < y₀ := by linarith
    have h1 := (abs_le.mp (hΩ y₀ hy₀0)).1
    have h2 := hΩup y₀ hy₀1
    -- the two small terms
    have hs1 : ((n : ℝ) + 1) * (Real.sqrt D * κ * y₀ ^ n) ≤ κ / 2 * y₀ ^ (n + 1) := by
      have : 2 * ((n : ℝ) + 1) * Real.sqrt D ≤ y₀ := by
        rw [hy₀def]
        have h2' : 2 * ((n : ℝ) + 1) ≤ Y := by
          have : 0 ≤ ((n + 1).factorial : ℝ) * A * S := by positivity
          linarith
        have : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0.le
        nlinarith
      rw [pow_succ]
      have : 0 ≤ κ * y₀ ^ n := by positivity
      nlinarith
    have hs2 : ((n + 1).factorial : ℝ) * (A * E * y₀ ^ e * S) ≤ y₀ ^ (n + 1) := by
      have hyθ : y₀ ^ (n + 1) = y₀ ^ e * y₀ ^ θ := by
        rw [← Real.rpow_add hy₀0, ← Real.rpow_natCast, heθ]; push_cast; ring_nf
      rw [hyθ]
      have hDY : D ^ θ * Y ≤ y₀ ^ θ := by
        rw [hy₀def, Real.mul_rpow hD0.le (by linarith)]
        exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hY1 hθ1) (by positivity)
      have hfAS : ((n + 1).factorial : ℝ) * A * S ≤ Y := by
        have : 0 ≤ 2 * ((n : ℝ) + 1) := by positivity
        linarith
      have hye : 0 ≤ y₀ ^ e := by positivity
      calc ((n + 1).factorial : ℝ) * (A * E * y₀ ^ e * S) = (((n + 1).factorial : ℝ) * A * S) * E * y₀ ^ e := by
            ring
        _ ≤ Y * D ^ θ * y₀ ^ e := by
            apply mul_le_mul_of_nonneg_right _ hye
            exact mul_le_mul hfAS hEθ hE0 (by positivity)
        _ ≤ y₀ ^ e * y₀ ^ θ := by nlinarith
    have hmain : κ * y₀ ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
        y₀ ^ n * (y₀ * (1 + Real.log y₀) ^ j) / (n.factorial : ℝ) +
          Real.sqrt D * κ * y₀ ^ n / (n.factorial : ℝ) + A * E * y₀ ^ e * S := by linarith
    have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ ((n + 1).factorial : ℝ))
    have e1 : ((n + 1).factorial : ℝ) * (κ * y₀ ^ (n + 1) / ((n + 1).factorial : ℝ)) = κ * y₀ ^ (n + 1) := by
      field_simp
    have e2 : ((n + 1).factorial : ℝ) * (y₀ ^ n * (y₀ * (1 + Real.log y₀) ^ j) / (n.factorial : ℝ) +
          Real.sqrt D * κ * y₀ ^ n / (n.factorial : ℝ) + A * E * y₀ ^ e * S) =
        ((n : ℝ) + 1) * y₀ ^ (n + 1) * (1 + Real.log y₀) ^ j + ((n : ℝ) + 1) * (Real.sqrt D * κ * y₀ ^ n) +
          ((n + 1).factorial : ℝ) * (A * E * y₀ ^ e * S) := by
      rw [hf]; field_simp; ring
    rw [e1, e2] at hmul
    have hyn : 0 < y₀ ^ (n + 1) := by positivity
    have h3 : κ / 2 * y₀ ^ (n + 1) ≤ (((n : ℝ) + 1) * (1 + Real.log y₀) ^ j + 1) * y₀ ^ (n + 1) := by
      have e3 : (((n : ℝ) + 1) * (1 + Real.log y₀) ^ j + 1) * y₀ ^ (n + 1) =
          ((n : ℝ) + 1) * y₀ ^ (n + 1) * (1 + Real.log y₀) ^ j + y₀ ^ (n + 1) := by ring
      rw [e3]; linarith
    have h4 := le_of_mul_le_mul_right h3 hyn
    have h5 := hlogle y₀ hy₀1 le_rfl
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have e4 : (2 * ((n : ℝ) + 1) * M ^ j + 2) * L ^ j = 2 * (((n : ℝ) + 1) * (M ^ j * L ^ j)) + 2 * L ^ j := by
      ring
    rw [e4]; linarith
  set Cκ : ℝ := 2 * ((n : ℝ) + 1) * M ^ j + 2 with hCκdef
  have hCκ0 : 0 ≤ Cκ := by positivity
  refine ⟨hκb, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  by_cases hkY : (k : ℝ) < D * Y
  · refine (hP k hk).trans ?_
    have hpow := hlogle k hk1 hkY.le
    have : 0 ≤ (2 ^ (n + 1) * Cκ + 1) * L ^ j := by positivity
    have : (k : ℝ) * (M ^ j * L ^ j) ≤ (k : ℝ) * ((M ^ j + 2 ^ (n + 1) * Cκ + 1) * L ^ j) := by
      apply mul_le_mul_of_nonneg_left _ hk0.le; nlinarith
    nlinarith
  · push Not at hkY
    have h2k : (0 : ℝ) < 2 * k := by linarith
    have hlo := hΩlow k hk
    have hup := (abs_le.mp (hΩ (2 * (k : ℝ)) h2k)).2
    have hsqk : Real.sqrt D ≤ k := le_trans hsqDD (by nlinarith)
    have ht3 : (n.factorial : ℝ) * (A * E * (2 * (k : ℝ)) ^ e * S) ≤ (k : ℝ) ^ (n + 1) := by
      have hkθ : (k : ℝ) ^ (n + 1) = (k : ℝ) ^ e * (k : ℝ) ^ θ := by
        rw [← Real.rpow_add hk0, ← Real.rpow_natCast, heθ]; push_cast; ring_nf
      rw [hkθ, Real.mul_rpow (by norm_num) hk0.le]
      have hDY : D ^ θ * Y ≤ (k : ℝ) ^ θ := by
        calc D ^ θ * Y ≤ D ^ θ * Y ^ θ :=
              mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hY1 hθ1) (by positivity)
          _ = (D * Y) ^ θ := (Real.mul_rpow hD0.le (by linarith)).symm
          _ ≤ (k : ℝ) ^ θ := Real.rpow_le_rpow (by positivity) hkY (by linarith)
      have h2e : (2 : ℝ) ^ e ≤ 2 ^ n := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hen
      have hke : 0 ≤ (k : ℝ) ^ e := by positivity
      calc (n.factorial : ℝ) * (A * E * (2 ^ e * (k : ℝ) ^ e) * S)
          = ((n.factorial : ℝ) * A * S * 2 ^ e) * E * (k : ℝ) ^ e := by ring
        _ ≤ Y * D ^ θ * (k : ℝ) ^ e := by
            apply mul_le_mul_of_nonneg_right _ hke
            apply mul_le_mul _ hEθ hE0 (by positivity)
            calc (n.factorial : ℝ) * A * S * 2 ^ e ≤ (n.factorial : ℝ) * A * S * 2 ^ n :=
                  mul_le_mul_of_nonneg_left h2e (by positivity)
              _ ≤ Y := hY2
        _ ≤ (k : ℝ) ^ e * (k : ℝ) ^ θ := by nlinarith
    have hmain : (k : ℝ) ^ n * P k / (n.factorial : ℝ) ≤
        κ * (2 * (k : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) +
          Real.sqrt D * κ * (2 * (k : ℝ)) ^ n / (n.factorial : ℝ) + A * E * (2 * (k : ℝ)) ^ e * S := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hmain hnf.le
    have e1 : (n.factorial : ℝ) * ((k : ℝ) ^ n * P k / (n.factorial : ℝ)) = (k : ℝ) ^ n * P k := by
      field_simp
    have e2 : (n.factorial : ℝ) * (κ * (2 * (k : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) +
          Real.sqrt D * κ * (2 * (k : ℝ)) ^ n / (n.factorial : ℝ) + A * E * (2 * (k : ℝ)) ^ e * S) =
        κ * 2 ^ (n + 1) / ((n : ℝ) + 1) * (k : ℝ) ^ (n + 1) + Real.sqrt D * κ * 2 ^ n * (k : ℝ) ^ n +
          (n.factorial : ℝ) * (A * E * (2 * (k : ℝ)) ^ e * S) := by
      rw [hf]; field_simp; ring
    rw [e1, e2] at hmul
    have hb1 : Real.sqrt D * κ * 2 ^ n * (k : ℝ) ^ n ≤ κ * 2 ^ n * (k : ℝ) ^ (n + 1) := by
      rw [pow_succ]
      have : 0 ≤ κ * 2 ^ n * (k : ℝ) ^ n := by positivity
      nlinarith
    have hb2 : κ * 2 ^ (n + 1) / ((n : ℝ) + 1) ≤ κ * 2 ^ n := by
      rw [div_le_iff₀ (by positivity), pow_succ]
      have : 0 ≤ κ * 2 ^ n := by positivity
      nlinarith
    have hkn : 0 < (k : ℝ) ^ n := by positivity
    have h4 : (k : ℝ) ^ n * P k ≤ (k : ℝ) ^ n * ((2 ^ (n + 1) * κ + 1) * (k : ℝ)) := by
      have : κ * 2 ^ (n + 1) / ((n : ℝ) + 1) * (k : ℝ) ^ (n + 1) ≤ κ * 2 ^ n * (k : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hb2 (by positivity)
      have e3 : (k : ℝ) ^ n * ((2 ^ (n + 1) * κ + 1) * (k : ℝ)) =
          2 * (κ * 2 ^ n * (k : ℝ) ^ (n + 1)) + (k : ℝ) ^ (n + 1) := by rw [pow_succ, pow_succ]; ring
      rw [e3]; linarith
    have h5 := le_of_mul_le_mul_left h4 hkn
    have h6 : 2 ^ (n + 1) * κ ≤ 2 ^ (n + 1) * (Cκ * L ^ j) := mul_le_mul_of_nonneg_left hκb (by positivity)
    have : 0 ≤ M ^ j * L ^ j := by positivity
    have : (2 ^ (n + 1) * κ + 1) ≤ (M ^ j + 2 ^ (n + 1) * Cκ + 1) * L ^ j := by nlinarith
    calc P k ≤ (2 ^ (n + 1) * κ + 1) * (k : ℝ) := h5
      _ ≤ _ := mul_le_mul_of_nonneg_right this hk0.le

/-- The final numerical inequalities. -/
private lemma const_final (n j : ℕ) (hnj : n = j + 1) (hj1 : 1 ≤ j) :
    2 * ((n : ℝ) + 1) * (21 * ((n : ℝ) + 1) ^ 2) ^ j + 2 ≤ ((n : ℝ) + 1) ^ (8 * (n + 1)) ∧
      (21 * ((n : ℝ) + 1) ^ 2) ^ j + 2 ^ (n + 1) * (2 * ((n : ℝ) + 1) * (21 * ((n : ℝ) + 1) ^ 2) ^ j + 2) + 1 ≤
        ((n : ℝ) + 1) ^ (8 * (n + 1)) := by
  have hnR : (2 : ℝ) ≤ n := by have : 2 ≤ n := by omega
                               exact_mod_cast this
  set N1 : ℝ := (n : ℝ) + 1 with hN1def
  have hN1 : (3 : ℝ) ≤ N1 := by linarith
  have hN1p : (1 : ℝ) ≤ N1 := by linarith
  have h21 : 21 * N1 ^ 2 ≤ N1 ^ 5 := by
    have : (21 : ℝ) ≤ N1 ^ 3 := by
      calc (21 : ℝ) ≤ 3 ^ 3 := by norm_num
        _ ≤ N1 ^ 3 := pow_le_pow_left₀ (by norm_num) hN1 3
    calc 21 * N1 ^ 2 ≤ N1 ^ 3 * N1 ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = N1 ^ 5 := by rw [← pow_add]
  have hp21 : (21 * N1 ^ 2) ^ j ≤ N1 ^ (5 * j) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h21 j
  have h2N : (2 : ℝ) ^ (n + 1) ≤ N1 ^ (n + 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hCκb : 2 * N1 * (21 * N1 ^ 2) ^ j + 2 ≤ N1 ^ (5 * j + 2) := by
    have : 2 * N1 * (21 * N1 ^ 2) ^ j ≤ 2 * N1 * N1 ^ (5 * j) := mul_le_mul_of_nonneg_left hp21 (by positivity)
    have e : N1 ^ (5 * j + 2) = N1 ^ (5 * j) * N1 * N1 := by rw [pow_add, pow_two]; ring
    rw [e]
    have hX1 : 1 ≤ N1 ^ (5 * j) := one_le_pow₀ hN1p
    have h1 : N1 ^ (5 * j) * N1 * 3 ≤ N1 ^ (5 * j) * N1 * N1 :=
      mul_le_mul_of_nonneg_left hN1 (by positivity)
    have h2 : 3 ≤ N1 ^ (5 * j) * N1 := by nlinarith
    linarith
  have hbig : N1 ^ (5 * j + 2) ≤ N1 ^ (8 * (n + 1)) := pow_le_pow_right₀ hN1p (by omega)
  refine ⟨hCκb.trans hbig, ?_⟩
  have h1' : 2 ^ (n + 1) * (2 * N1 * (21 * N1 ^ 2) ^ j + 2) ≤ N1 ^ (n + 1) * N1 ^ (5 * j + 2) :=
    mul_le_mul h2N hCκb (by positivity) (by positivity)
  have e : N1 ^ (n + 1) * N1 ^ (5 * j + 2) = N1 ^ (6 * n - 2) := by rw [← pow_add]; congr 1; omega
  have hle1 : N1 ^ (5 * j) ≤ N1 ^ (6 * n - 2) := pow_le_pow_right₀ hN1p (by omega)
  have hle2 : (1 : ℝ) ≤ N1 ^ (6 * n - 2) := one_le_pow₀ hN1p
  have h3' : 3 * N1 ^ (6 * n - 2) ≤ N1 ^ (8 * (n + 1)) := by
    rw [show 8 * (n + 1) = (6 * n - 2) + (2 * n + 10) by omega, pow_add]
    have : 3 ≤ N1 ^ (2 * n + 10) := le_trans hN1 (le_self_pow₀ hN1p (by omega))
    have : 0 ≤ N1 ^ (6 * n - 2) := by positivity
    nlinarith
  linarith

end P246iUpper

set_option maxHeartbeats 4000000 in
open P246iUpper in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_upper (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) :
    dedekindZeta_residue K ≤ ((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) * Real.log |(discr K : ℝ)| ^ (n - 1) ∧
      ∀ k : ℕ, 1 ≤ k →
        ∑ m ∈ Finset.Icc 1 k, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) ≤
          ((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) * Real.log |(discr K : ℝ)| ^ (n - 1) * (k : ℝ) := by
  obtain ⟨Z₀, F, h1, h3, _, h5⟩ := LarsenShiftedCarmichael.p246i_kernel K n hn hn2
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨j, hnj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hj1 : 1 ≤ j := by omega
  have hjn : Module.finrank ℚ K = j + 1 := by omega
  have hjdef : n - 1 = j := by omega
  rw [hjdef]
  -- the discriminant
  have hdisc : (2 : ℤ) < |discr K| := NumberField.abs_discr_gt_two (by omega)
  have hD3 : (3 : ℝ) ≤ |(discr K : ℝ)| := by
    have : (3 : ℤ) ≤ |discr K| := by omega
    rw [← Int.cast_abs]; exact_mod_cast this
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = |(discr K : ℝ)| := ⟨_, rfl⟩
  rw [← hDdef] at hD3 h1 h3 ⊢
  have hD0 : 0 < D := by linarith
  have hsqD1 : 1 ≤ Real.sqrt D := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqDD : Real.sqrt D ≤ D := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log D := ⟨_, rfl⟩
  rw [← hL]
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hD0]
    have := Real.exp_one_lt_d9
    linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = dedekindZeta_residue K := ⟨_, rfl⟩
  rw [← hκdef] at h1 h5 ⊢
  have hκ : 0 < κ := hκdef ▸ dedekindZeta_residue_pos K
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, τ = fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) :=
    ⟨_, rfl⟩
  have hτe : ∀ m : ℕ, ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℕ) : ℝ) = τ m :=
    fun m => by rw [hτ]
  simp only [hτe] at h5 ⊢
  have hτ0 : ∀ m, 0 ≤ τ m := fun m => by rw [hτ]; exact Nat.cast_nonneg _
  have hP : ∀ k : ℕ, 1 ≤ k → ∑ m ∈ Finset.Icc 1 k, τ m ≤ (k : ℝ) * (1 + Real.log k) ^ j := by
    intro k hk
    have := P_le K j hjn k hk
    simp only [hτe] at this
    exact this
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hAdef] at h3
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hAnat : A = ((n : ℝ) + 1) ^ (16 * (n + 1)) := by
    rw [hAdef, ← Real.rpow_natCast]; congr 1; push_cast; ring
  -- exponents
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = 3 / 2 + 1 / (2 * (n : ℝ)) := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = (n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ)) := ⟨_, rfl⟩
  rw [← hedef] at h3
  have hinv : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hinv4 : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have heθ' : e - ((n + 1 : ℕ) : ℝ) = -θ := by rw [hedef, hθdef]; push_cast; ring
  have heθ : e + θ = (n : ℝ) + 1 := by rw [hedef, hθdef]; ring
  have he0 : 0 ≤ e := by rw [hedef]; linarith
  have hen : e ≤ n := by rw [hedef]; linarith
  have hθ1 : 1 ≤ θ := by rw [hθdef]; linarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = D ^ (1 + 1 / (2 * (n : ℝ))) := ⟨_, rfl⟩
  rw [← hEdef] at h3
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hEθ : E ≤ D ^ θ := by
    rw [hEdef]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hθdef]; linarith)
  -- S and the remainder
  obtain ⟨S, hS0, hSnat, hrem⟩ := S_rem n hn2 j hnj τ hτ0 hP F A E e θ heθ' h3 hθdef
  -- the Riesz mean
  set Ω : ℝ → ℝ := fun y => ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, τ m * (y - (m : ℝ)) ^ n / (n.factorial : ℝ) with hΩdef
  have hΩ : ∀ y : ℝ, 0 < y →
      |Ω y - κ * y ^ (n + 1) / ((n + 1).factorial : ℝ)| ≤
        Real.sqrt D * κ * y ^ n / (n.factorial : ℝ) + A * E * y ^ e * S := by
    intro y hy
    have hid := (h5 y hy).2
    have hr := hrem y hy
    have hZ : |Z₀ * y ^ n / (n.factorial : ℝ)| ≤ Real.sqrt D * κ * y ^ n / (n.factorial : ℝ) := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ n),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
    simp only [hΩdef]
    rw [hid]
    calc |κ * y ^ (n + 1) / ((n + 1).factorial : ℝ) + Z₀ * y ^ n / (n.factorial : ℝ) +
          ∑' m : ℕ, τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y) -
          κ * y ^ (n + 1) / ((n + 1).factorial : ℝ)|
        = |Z₀ * y ^ n / (n.factorial : ℝ) +
            ∑' m : ℕ, τ (m + 1) / ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hZ hr)
  have hΩup := Omega_up n j τ hτ0 hP
  have hΩlow := Omega_low n τ hτ0
  -- the threshold
  have hYb := Y_bounds n hn2 A hAnat S hS0 hSnat
  obtain ⟨hab1, hab2⟩ := abstract_bounds n j hnj hj1 D L κ A E S e θ hD0 hL hL1 hsqD1 hsqDD hκ hA0 hE0 hS0 hen he0
    heθ hθ1 hEθ _ hYb.1 hYb.2.1 hYb.2.2.1 hYb.2.2.2 Ω (fun k => ∑ m ∈ Finset.Icc 1 k, τ m) hP hΩup hΩlow hΩ
  obtain ⟨hc1, hc2⟩ := const_final n j hnj hj1
  have hC8 : ((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) = ((n : ℝ) + 1) ^ (8 * (n + 1)) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  rw [hC8]
  have hLj0 : 0 ≤ L ^ j := by positivity
  refine ⟨hab1.trans (mul_le_mul_of_nonneg_right hc1 hLj0), fun k hk => (hab2 k hk).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hLj0) (Nat.cast_nonneg k)
