/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_at_scale`, Prove2Me theorem 8188572a-6965-5441-a3a8-d65480d767c1
  https://prove2.me/theorems/8188572a-6965-5441-a3a8-d65480d767c1
Submission 5f432c4d-6cf9-4e5d-9c38-9dc358ac4352 by vincentmele,
  submitted 2026-12-30 05:41 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 04:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_at_scale`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246f_config
import Theorems.Thm_LarsenShiftedCarmichael_p246f_numpool
import Theorems.Thm_LarsenShiftedCarmichael_p246f_numfinal
import Theorems.Thm_LarsenShiftedCarmichael_p246f_numscale
import Theorems.Thm_LarsenShiftedCarmichael_p246f_poolcount
import Theorems.Thm_LarsenShiftedCarmichael_p246f_assemble

/-!
# The count of seeds at the scales of the construction

For each large `y` the configuration (`p246f_config`) gives the moduli `L₁, L₂`, the cofactors `k₁, k₂`, the pools
`C₁, C₂`, the residue `τ` and the fixed pieces `A₁, A₂` (targets `2` and `0`). For every `J'` in the range
`[λ(L)^20, N^ι]` the count for one pool (`p246f_poolcount`, with the numerical conditions of `p246f_numpool`) gives the
families `Z₁, Z₂` of products with the residues of v3 §4.5 and target `0` mod `ℓ₀`; the four pieces give seeds
(`p246f_assemble`), at most `P^(2Hλ^10 + (1+2ι)J')`; and `p246f_numfinal` compares the two sizes. The functions `J`, `P`,
`N` of the statement are read off the configuration, and their bounds are `p246f_numscale`.
-/

namespace P246fAtScale

open LarsenShiftedCarmichael

/-- The lower bound of `p246f_poolcount` in the clean form used by `p246f_numfinal`. -/
private lemma clean (q c BR err Z : ℝ) (hq : q ≤ 1 / 4) (hc : 0 ≤ c) (hBR : 0 ≤ BR) (herr : err ≤ BR / 2)
    (h : (1 - (1 / 4 + q)) * c * (BR - err) ≤ Z) : 1 / 2 * c * (BR / 2) ≤ Z := by
  have h1 : (1 : ℝ) / 2 ≤ 1 - (1 / 4 + q) := by linarith
  have h2 : BR / 2 ≤ BR - err := by linarith
  calc 1 / 2 * c * (BR / 2) ≤ (1 - (1 / 4 + q)) * c * (BR - err) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 hc) h2 (by positivity)
        exact mul_nonneg (by linarith) hc
    _ ≤ Z := h

/-- A product of primes of a set, each at most `P`, is at most `P ^ e` for `e ≥ |S|` and `P ≥ 1`. -/
private lemma prod_le_rpow (S : Finset ℕ) (P : ℕ) (hP : 1 ≤ P) (hS : ∀ p ∈ S, p ≤ P) (e : ℝ) (he : (S.card : ℝ) ≤ e) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (P : ℝ) ^ e := by
  have h1 : (∏ p ∈ S, p) ≤ P ^ S.card := Finset.prod_le_pow_card S (fun p => p) P hS
  have h2 : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ ((P ^ S.card : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 : ((P ^ S.card : ℕ) : ℝ) = (P : ℝ) ^ (S.card : ℝ) := by
    rw [Nat.cast_pow, Real.rpow_natCast]
  rw [h3] at h2
  exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP) he)

end P246fAtScale

set_option maxHeartbeats 1600000 in
open Classical LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_at_scale (a b : ℤ) (m q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hm : 0 < m) (hmo : Odd m) (hms : Squarefree m) (hbm : Int.gcd b m = 1) (hE : ¬ LarsenShiftedCarmichael.InE (b * m))
    (hq₀ : 0 < q₀) (hq₀e : Even q₀) (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2)
    (hℓ₀ : 0 < ℓ₀) (hpar : a = -1 → Even ℓ₀)
    (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) :
    ∃ (H : ℕ) (y₁ : ℝ) (Jf Pf : ℝ → ℕ) (Nf : ℝ → ℝ), 1 ≤ H ∧ 2 ≤ y₁ ∧
      (∀ y, y₁ ≤ y → y ≤ (Jf y : ℝ) ∧ 2 ≤ Pf y ∧
        Real.log (Pf y) ≤ 7 * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y ∧
        Real.log (Jf y) ≤ 400 * y ^ (1 / 6 - 2 * ι) * Real.log y ∧
        y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y / 100 ≤ Real.log (Nf y) ∧ Real.log (Nf y) ≤ y) ∧
      ∀ η : ℝ, 0 < η → ∃ y₂ : ℝ, ∀ y, y₂ ≤ y → y₁ ≤ y → ∀ J' : ℕ, Jf y ^ 2 ≤ J' → (J' : ℝ) ≤ Nf y ^ ι →
        ((Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ))) ^ ((1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) * ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) - η) <
          (LarsenShiftedCarmichael.seedCount a b m q₀ a₀ ℓ₀ ((Pf y : ℝ) ^ ((2 * H * Jf y + (1 + 2 * ι) * J' : ℝ))) : ℝ) := by
  obtain ⟨T, n, hT, hn, y₀c, hcfg⟩ := LarsenShiftedCarmichael.p246f_config a b m q₀ a₀ ℓ₀ ha hb hm hmo hms hbm hE
    hq₀ hq₀e ha₀ ha₀' hℓ₀ hpar ι hι hι'
  have hH1 : 1 ≤ 2 ^ ((T - 1) * ⌊1 / ι⌋₊) := Nat.one_le_two_pow
  obtain ⟨y₀s, hsc⟩ := LarsenShiftedCarmichael.p246f_numscale ι hι hι' (2 ^ ((T - 1) * ⌊1 / ι⌋₊))
  obtain ⟨y₀p, hpl⟩ := LarsenShiftedCarmichael.p246f_numpool ι hι hι' ℓ₀ (2 ^ ((T - 1) * ⌊1 / ι⌋₊)) n hℓ₀ hn
  have hcf := fun (y : ℝ) (hy : max (max y₀c y₀s) (max y₀p 2) ≤ y) =>
    hcfg y (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy) _ _ _ rfl rfl rfl
  choose! L₁f L₂f k₁f k₂f τf mo₁f mo₂f C₁f C₂f A₁f A₂f hP using hcf
  refine ⟨2 ^ ((T - 1) * ⌊1 / ι⌋₊), max (max y₀c y₀s) (max y₀p 2),
    fun y => carLam (L₁f y * L₂f y) ^ 10,
    fun y => ⌊y⌋₊ ^ ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ *
      ⌊(y ^ ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊) ^ (1 / (1 / 5 - 5 * ι))⌋₊ + 1,
    fun y => ((min ((C₁f y).card - (A₁f y).card) ((C₂f y).card - (A₂f y).card) : ℕ) : ℝ),
    hH1, le_trans (le_max_right _ _) (le_max_right _ _), ?_, ?_⟩
  · intro y hy
    obtain ⟨hL₁, hL₂, _, _, hlo, hhi, hlogL, hk₁, hk₂, hk₁x, hk₂x, _, _, _, _, _, _, _, _, _, _, _,
      hC₁lo, hC₂lo, hC₁y, hC₂y, _, _, _, _, _, _, _, _, hA₁C, hA₂C, hA₁H, hA₂H, _⟩ := hP y hy
    have hL1 : 1 ≤ L₁f y * L₂f y := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hL₁.ne' hL₂.ne')
    have := hsc y (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy) _ _ _ rfl rfl rfl
      (carLam (L₁f y * L₂f y)) (L₁f y * L₂f y) (k₁f y) (k₂f y) (C₁f y).card (C₂f y).card (A₁f y).card
      (A₂f y).card hlo hhi hlogL hL1 hk₁ hk₁x hC₁lo hC₁y hA₁H (Finset.card_le_card hA₁C)
      hlogL hL1 hk₂ hk₂x hC₂lo hC₂y hA₂H (Finset.card_le_card hA₂C)
    exact this
  · intro η hη
    obtain ⟨y₀f, hfin⟩ := LarsenShiftedCarmichael.p246f_numfinal ι hι hι' ℓ₀ (2 ^ ((T - 1) * ⌊1 / ι⌋₊)) hℓ₀ hH1 η hη
    refine ⟨y₀f, ?_⟩
    intro y hyf hy J' hJ1 hJ2
    obtain ⟨hL₁, hL₂, hL₁₂, hL4, hlo, hhi, hlogL, hk₁, hk₂, hk₁x, hk₂x, hk₁L, hk₂L, hLk, hk2₁, hk2₂, hB₀,
      h16, hyx, hdisj, hpool₁, hpool₂, hC₁lo, hC₂lo, hC₁y, hC₂y, hNC₁, hNC₂, hcov₁, hcov₂, hτk₁, hτk₂, hτ₁, hτ₂,
      hA₁C, hA₂C, hA₁H, hA₂H, hA₁L₁, hA₁L₂, hA₁ℓ, hA₂L₁, hA₂L₂, hA₂ℓ, hmo₁, hA₁τ, hmo₂, hA₂τ⟩ := hP y hy
    have hL1 : 1 ≤ L₁f y * L₂f y := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hL₁.ne' hL₂.ne')
    have hLpos : 0 < L₁f y * L₂f y := hL1
    -- the range of J'
    have hJ20 : carLam (L₁f y * L₂f y) ^ 20 ≤ J' := by
      have : (carLam (L₁f y * L₂f y) ^ 10) ^ 2 = carLam (L₁f y * L₂f y) ^ 20 := by rw [← pow_mul]
      rw [← this]; exact hJ1
    have hNle₁ : ((min ((C₁f y).card - (A₁f y).card) ((C₂f y).card - (A₂f y).card) : ℕ) : ℝ) ≤
        (((C₁f y).card - (A₁f y).card : ℕ) : ℝ) := by exact_mod_cast min_le_left _ _
    have hNle₂ : ((min ((C₁f y).card - (A₁f y).card) ((C₂f y).card - (A₂f y).card) : ℕ) : ℝ) ≤
        (((C₂f y).card - (A₂f y).card : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
    have hJ₁ : (J' : ℝ) ≤ (((C₁f y).card - (A₁f y).card : ℕ) : ℝ) ^ ι :=
      hJ2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hNle₁ hι.le)
    have hJ₂ : (J' : ℝ) ≤ (((C₂f y).card - (A₂f y).card : ℕ) : ℝ) ^ ι :=
      hJ2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hNle₂ hι.le)
    have hyp : y₀p ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
    -- the numerical conditions for the two pools
    obtain ⟨hD, hR, hnC₁, hnDη, hlam, hDav₁, hlamR₁, hmJ, hcosm, hδ₁, hJJ', hJ'U₁, hM₁, hq₁⟩ :=
      hpl y hyp _ _ _ rfl rfl rfl (carLam (L₁f y * L₂f y)) (L₁f y * L₂f y) (k₂f y) (C₁f y).card
        (A₁f y).card J' hlo hhi hlogL hL1 hk₂ hk₂x hC₁lo hC₁y hA₁H (Finset.card_le_card hA₁C) hJ20 hJ₁
    obtain ⟨-, -, hnC₂, -, -, hDav₂, hlamR₂, -, -, hδ₂, -, hJ'U₂, hM₂, hq₂⟩ :=
      hpl y hyp _ _ _ rfl rfl rfl (carLam (L₁f y * L₂f y)) (L₁f y * L₂f y) (k₁f y) (C₂f y).card
        (A₂f y).card J' hlo hhi hlogL hL1 hk₁ hk₁x hC₂lo hC₂y hA₂H (Finset.card_le_card hA₂C) hJ20 hJ₂
    have hn1 : 1 ≤ n := by rw [hn]; norm_num
    have hR' : Real.log ((y ^ ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊) ^ (1 / (1 / 5 - 5 * ι))) *
        Real.log (Real.log ((y ^ ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊) ^ (1 / (1 / 5 - 5 * ι)))) ^ 3 /
          ℓ₀ * ℓ₀ ≤ Real.log ((y ^ ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊) ^ (1 / (1 / 5 - 5 * ι))) *
        Real.log (Real.log ((y ^ ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊) ^ (1 / (1 / 5 - 5 * ι)))) ^ 3 := by
      rw [div_mul_cancel₀]; exact_mod_cast hℓ₀.ne'
    have hsd₁ : ((C₁f y) \ (A₁f y)).card = (C₁f y).card - (A₁f y).card := Finset.card_sdiff_of_subset hA₁C
    have hsd₂ : ((C₂f y) \ (A₂f y)).card = (C₂f y).card - (A₂f y).card := Finset.card_sdiff_of_subset hA₂C
    have hpool₁' : ∀ p ∈ C₁f y, p.Prime ∧ Nat.Coprime p (L₁f y * L₂f y) ∧ Nat.Coprime p (k₂f y) :=
      fun p hp => ⟨(hpool₁ p hp).1, (hpool₁ p hp).2.2.2.2.2.1, (hpool₁ p hp).2.2.2.2.2.2⟩
    have hpool₂' : ∀ p ∈ C₂f y, p.Prime ∧ Nat.Coprime p (L₁f y * L₂f y) ∧ Nat.Coprime p (k₁f y) :=
      fun p hp => ⟨(hpool₂ p hp).1, (hpool₂ p hp).2.2.2.2.2.1, (hpool₂ p hp).2.2.2.2.2.2⟩
    -- the counts of the two pools
    have hZ₁ := LarsenShiftedCarmichael.p246f_poolcount (L₁f y * L₂f y) (k₂f y) ℓ₀ hLpos hk₂ hℓ₀ (C₁f y) (A₁f y)
      hA₁C hpool₁' (τf y) (mo₁f y) hτk₂ hmo₁ hA₁τ hL4 (fun r hr h2 => (hLk r hr h2).2)
      (2 ^ ((T - 1) * ⌊1 / ι⌋₊)) hk2₂ _ _ hD hR hNC₁ n _ _ hn1 hnC₁ hnDη hR' hcov₁ hlam hDav₁ hlamR₁
      (16 * carLam (L₁f y * L₂f y) ^ 9) hmJ hcosm (1 / 4) hδ₁ ι hι (by linarith) J' hJJ'
      (by rw [hsd₁]; exact hJ'U₁) (hM₁.trans (half_le_self (by positivity)))
    have hZ₂ := LarsenShiftedCarmichael.p246f_poolcount (L₁f y * L₂f y) (k₁f y) ℓ₀ hLpos hk₁ hℓ₀ (C₂f y) (A₂f y)
      hA₂C hpool₂' (τf y) (mo₂f y) hτk₁ hmo₂ hA₂τ hL4 (fun r hr h2 => (hLk r hr h2).1)
      (2 ^ ((T - 1) * ⌊1 / ι⌋₊)) hk2₁ _ _ hD hR hNC₂ n _ _ hn1 hnC₂ hnDη hR' hcov₂ hlam hDav₂ hlamR₂
      (16 * carLam (L₁f y * L₂f y) ^ 9) hmJ hcosm (1 / 4) hδ₂ ι hι (by linarith) J' hJJ'
      (by rw [hsd₂]; exact hJ'U₂) (hM₂.trans (half_le_self (by positivity)))
    rw [hsd₁] at hZ₁
    rw [hsd₂] at hZ₂
    have hc₁ := P246fAtScale.clean _ _ _ _ _ hq₁ (Nat.cast_nonneg _) (by positivity) hM₁ hZ₁
    have hc₂ := P246fAtScale.clean _ _ _ _ _ hq₂ (Nat.cast_nonneg _) (by positivity) hM₂ hZ₂
    -- the seeds
    have hbne : b ≠ 0 := by rintro rfl; obtain ⟨k, hk⟩ := hb; omega
    have hB : ∀ (X : ℝ) (p : ℕ), ((b.natAbs + m + q₀ + 2 : ℕ) : ℝ) < X → X < p →
        b.natAbs < p ∧ m < p ∧ q₀ < p ∧ 2 < p := by
      intro X p h1 h2
      have : b.natAbs + m + q₀ + 2 < p := by exact_mod_cast h1.trans h2
      omega
    have hS := LarsenShiftedCarmichael.p246f_assemble a b ha hbne m q₀ hm hq₀ a₀ ℓ₀ hpar (L₁f y) (L₂f y)
      (k₁f y) (k₂f y) (τf y) (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hk₁L) (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hk₂L)
      hτ₁ hτ₂ (C₁f y) (C₂f y) hdisj
      (fun p hp => by
        obtain ⟨h1, h2, _, h4, h5, _⟩ := hpool₁ p hp
        obtain ⟨b1, b2, b3, b4⟩ := hB _ p hB₀ h2
        exact ⟨h1, b1, b2, b3, b4, h4, h5⟩)
      (fun p hp => by
        obtain ⟨h1, h2, _, h4, h5, _⟩ := hpool₂ p hp
        obtain ⟨b1, b2, b3, b4⟩ := hB _ p hB₀ h2
        exact ⟨h1, b1, b2, b3, b4, h4, h5⟩)
      (A₁f y) (A₂f y) hA₁C hA₂C ⟨hA₁L₁, hA₁L₂, hA₁ℓ⟩ ⟨hA₂L₁, hA₂L₂, hA₂ℓ⟩
      ((C₁f y \ A₁f y).powerset.filter fun T => (1 / 2 - ι) * (J' : ℝ) ≤ T.card ∧ (T.card : ℝ) ≤ (1 / 2 + ι) * J' ∧
          (∏ p ∈ T, p) ≡ 1 [MOD L₁f y * L₂f y] ∧ (∏ p ∈ A₁f y, p) * (∏ p ∈ T, p) ≡ τf y [MOD k₂f y] ∧
          T.card ≡ 0 [MOD ℓ₀])
      ((C₂f y \ A₂f y).powerset.filter fun T => (1 / 2 - ι) * (J' : ℝ) ≤ T.card ∧ (T.card : ℝ) ≤ (1 / 2 + ι) * J' ∧
          (∏ p ∈ T, p) ≡ 1 [MOD L₁f y * L₂f y] ∧ (∏ p ∈ A₂f y, p) * (∏ p ∈ T, p) ≡ τf y [MOD k₁f y] ∧
          T.card ≡ 0 [MOD ℓ₀])
      (fun T hT => by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        exact ⟨hT.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2⟩)
      (fun T hT => by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        exact ⟨hT.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2⟩)
      ((((⌊y⌋₊ ^ ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ *
        ⌊(y ^ ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊) ^ (1 / (1 / 5 - 5 * ι))⌋₊ + 1 : ℕ) : ℝ)) ^
          ((2 * (2 ^ ((T - 1) * ⌊1 / ι⌋₊) : ℕ) * (carLam (L₁f y * L₂f y) ^ 10 : ℕ) + (1 + 2 * ι) * J' : ℝ)))
      (fun T₁ hT₁ T₂ hT₂ => by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
        apply P246fAtScale.prod_le_rpow _ _ (Nat.le_add_left 1 _)
        · intro p hp
          simp only [Finset.mem_union] at hp
          rcases hp with ((hp | hp) | hp) | hp
          · exact (hpool₁ p (hA₁C hp)).2.2.1
          · exact (hpool₂ p (hA₂C hp)).2.2.1
          · exact (hpool₁ p (Finset.mem_sdiff.mp (hT₁.1 hp)).1).2.2.1
          · exact (hpool₂ p (Finset.mem_sdiff.mp (hT₂.1 hp)).1).2.2.1
        · have hcard : ((A₁f y ∪ A₂f y ∪ T₁ ∪ T₂).card : ℝ) ≤
              (A₁f y).card + (A₂f y).card + T₁.card + T₂.card := by
            have := (Finset.card_union_le (A₁f y ∪ A₂f y ∪ T₁) T₂).trans
              (Nat.add_le_add_right ((Finset.card_union_le (A₁f y ∪ A₂f y) T₁).trans
                (Nat.add_le_add_right (Finset.card_union_le (A₁f y) (A₂f y)) _)) _)
            exact_mod_cast this
          have hA₁' : ((A₁f y).card : ℝ) ≤ (2 ^ ((T - 1) * ⌊1 / ι⌋₊) : ℕ) * (carLam (L₁f y * L₂f y) ^ 10 : ℕ) := by
            exact_mod_cast hA₁H
          have hA₂' : ((A₂f y).card : ℝ) ≤ (2 ^ ((T - 1) * ⌊1 / ι⌋₊) : ℕ) * (carLam (L₁f y * L₂f y) ^ 10 : ℕ) := by
            exact_mod_cast hA₂H
          have h1 := hT₁.2.2.1
          have h2 := hT₂.2.2.1
          push_cast at hA₁' hA₂' ⊢
          nlinarith)
    have hfinal := hfin y hyf _ _ _ rfl rfl rfl (carLam (L₁f y * L₂f y)) (L₁f y * L₂f y) (k₁f y) (k₂f y)
      (C₁f y).card (C₂f y).card (A₁f y).card (A₂f y).card J' hlo hhi hlogL hL1 hk₁ hk₁x hC₁lo hC₁y hA₁H
      (Finset.card_le_card hA₁C) hlogL hL1 hk₂ hk₂x hC₂lo hC₂y hA₂H (Finset.card_le_card hA₂C) hJ20 hJ₁ hJ₂
    refine lt_of_lt_of_le ?_ hS
    refine lt_of_lt_of_le ?_ (le_of_eq (Nat.cast_mul _ _).symm)
    push_cast at hfinal hc₁ hc₂ ⊢
    refine lt_of_lt_of_le hfinal ?_
    exact mul_le_mul hc₁ hc₂ (by positivity) (Nat.cast_nonneg _)
