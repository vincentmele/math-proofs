/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_badr`, Prove2Me theorem c56d8c81-eab4-5b43-ae7c-66c71780379d
  https://prove2.me/theorems/c56d8c81-eab4-5b43-ae7c-66c71780379d
Submission b19cf063-9eb3-47ad-ac16-33dbc457126b by vincentmele,
  submitted 2026-12-30 02:50 UTC, accepted 2026-12-30 02:53 UTC.
Statement by vincentmele, published 2026-12-30 02:16 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:53 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_badr`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_larsen_lemma_3
import Theorems.Thm_LarsenShiftedCarmichael_lemma_4_3_minus
import Theorems.Thm_LarsenShiftedCarmichael_p246u_bt_recip

/-!
# Few `k` with `dk + a` prime have a prime factor `ℓ ≡ 1 (mod r)`

If `k/2` is composite with all prime factors `> x^ι` and `ℓ ∣ k`, `ℓ ≡ 1 (mod r)`, then `k = 2ℓn` with `n > x^ι`, so
`x^ι < ℓ < x^{1-ι}/2`. For each such `ℓ`, Larsen's Lemma 3 (Lemma 4.3 for `a = −1`) applied to `2ℓd` and `x/(2ℓ)`
bounds the number of `n` by `≪ P(d) x / (ℓ log² x)`, and the Brun–Titchmarsh inequality (`p246u_bt_recip`) bounds
`Σ 1/ℓ ≪ 1/(ι φ(r))`.
-/

namespace P246uBadr

open Finset

/-- Lemma 3 for both signs, with `natAbs`. -/
private lemma lemma3 (a : ℤ) (ha : a = 1 ∨ a = -1) (ι : ℝ) (hι : 0 < ι) :
    ∃ C : ℝ, ∀ (D : ℕ) (X : ℝ), 2 ≤ X →
      ({n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ (((D * n : ℕ) : ℤ) + a).natAbs.Prime ∧ X ^ ι ≤ (n.minFac : ℝ)}.ncard : ℝ) ≤
        C * (∏ p ∈ D.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) * X / Real.log X ^ 2 := by
  rcases ha with rfl | rfl
  · obtain ⟨C, hC⟩ := LarsenShiftedCarmichael.larsen_lemma_3 ι hι
    refine ⟨C, fun D X hX => ?_⟩
    have e : {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ (((D * n : ℕ) : ℤ) + 1).natAbs.Prime ∧ X ^ ι ≤ (n.minFac : ℝ)} =
        {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ (D * n + 1).Prime ∧ X ^ ι ≤ (n.minFac : ℝ)} := by
      ext n; simp only [Set.mem_setOf_eq]
      have : (((D * n : ℕ) : ℤ) + 1).natAbs = D * n + 1 := by omega
      rw [this]
    rw [e]; exact hC D X hX
  · obtain ⟨C, hC⟩ := LarsenShiftedCarmichael.lemma_4_3_minus ι hι
    refine ⟨C, fun D X hX => ?_⟩
    have e : {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ (((D * n : ℕ) : ℤ) + -1).natAbs.Prime ∧ X ^ ι ≤ (n.minFac : ℝ)} =
        {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ (D * n - 1).Prime ∧ X ^ ι ≤ (n.minFac : ℝ)} := by
      ext n; simp only [Set.mem_setOf_eq]
      have : (((D * n : ℕ) : ℤ) + -1).natAbs.Prime ↔ (D * n - 1).Prime := by
        rcases Nat.eq_zero_or_pos (D * n) with h | h
        · rw [h]; simp [Nat.not_prime_one, Nat.not_prime_zero]
        · have : (((D * n : ℕ) : ℤ) + -1).natAbs = D * n - 1 := by omega
          rw [this]
      rw [this]
    rw [e]; exact hC D X hX

private lemma P_le (d ℓ : ℕ) (hd : 0 < d) (hℓ : ℓ.Prime) (hℓ4 : 4 ≤ ℓ) :
    ∏ p ∈ (2 * ℓ * d).primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ ≤
      2 * ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ := by
  have hone : ∀ p : ℕ, 2 < p → 1 ≤ (1 - 2 / (p : ℝ))⁻¹ := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have h1 : 0 < 1 - 2 / (p : ℝ) := by
      have : 2 / (p : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
      linarith
    rw [one_le_inv₀ h1]; have : 0 < 2 / (p : ℝ) := by positivity
    linarith
  have hsub : (2 * ℓ * d).primeFactors.filter (fun p => 2 < p) ⊆
      insert ℓ (d.primeFactors.filter (fun p => 2 < p)) := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    rw [Finset.mem_insert, Finset.mem_filter, Nat.mem_primeFactors]
    obtain ⟨⟨hpp, hdvd, _⟩, hp2⟩ := hp
    rcases (Nat.Prime.dvd_mul hpp).1 hdvd with h | h
    · rcases (Nat.Prime.dvd_mul hpp).1 h with h | h
      · exfalso; have := Nat.le_of_dvd (by norm_num) h; omega
      · left; exact (Nat.prime_dvd_prime_iff_eq hpp hℓ).1 h
    · right; exact ⟨⟨hpp, h, hd.ne'⟩, hp2⟩
  have hℓR : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ4
  have hℓfac : (1 - 2 / (ℓ : ℝ))⁻¹ ≤ 2 := by
    have h1 : 1 / 2 ≤ 1 - 2 / (ℓ : ℝ) := by
      have : 2 / (ℓ : ℝ) ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hℓR
      linarith
    calc (1 - 2 / (ℓ : ℝ))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 2 := by norm_num
  calc ∏ p ∈ (2 * ℓ * d).primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹
      ≤ ∏ p ∈ insert ℓ (d.primeFactors.filter (fun p => 2 < p)), (1 - 2 / (p : ℝ))⁻¹ := by
        apply Finset.prod_le_prod_of_subset_of_one_le hsub
        · intro p hp; exact le_trans zero_le_one (hone p (Finset.mem_filter.1 hp).2)
        · intro p hp _
          rcases Finset.mem_insert.1 hp with rfl | h
          · exact hone _ (by omega)
          · exact hone p (Finset.mem_filter.1 h).2
    _ ≤ (1 - 2 / (ℓ : ℝ))⁻¹ * ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ := by
        by_cases hmem : ℓ ∈ d.primeFactors.filter (fun p => 2 < p)
        · rw [Finset.insert_eq_of_mem hmem]
          have hnn : 0 ≤ ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ :=
            Finset.prod_nonneg fun p hp => le_trans zero_le_one (hone p (Finset.mem_filter.1 hp).2)
          have := hone ℓ (by omega)
          nlinarith
        · rw [Finset.prod_insert hmem]
    _ ≤ 2 * ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right hℓfac (Finset.prod_nonneg fun p hp =>
          le_trans zero_le_one (hone p (Finset.mem_filter.1 hp).2))

end P246uBadr

open P246uBadr Finset in
open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_badr (a : ℤ) (ha : a = 1 ∨ a = -1) (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ d r : ℕ, 0 < d → 1 ≤ r → (r : ℝ) ≤ x ^ (ι / 2) →
      (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
          ¬ (k / 2).Prime ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
          ∃ ℓ ∈ k.primeFactors, ℓ ≠ 2 ∧ r ∣ ℓ - 1).card : ℝ) ≤
        C * (∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) * x /
          (Nat.totient r * Real.log x ^ 2) := by
  obtain ⟨C₃, hC₃⟩ := lemma3 a ha ι hι
  obtain ⟨CB, hCB, hbt⟩ := LarsenShiftedCarmichael.p246u_bt_recip
  set C₃' := max C₃ 1 with hC₃'
  have hC₃'pos : 0 < C₃' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨4 * C₃' * CB / ι ^ 3, by positivity, max 3 ((2 : ℝ) ^ (2 / ι)), fun x hx d r hd hr hrx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hLpos : 0 < Real.log x := by linarith
  have hxh : 2 ≤ x ^ (ι / 2) := by
    have := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hx) (show 0 ≤ ι / 2 by positivity)
    rwa [← Real.rpow_mul (by norm_num), show 2 / ι * (ι / 2) = 1 by field_simp, Real.rpow_one] at this
  have hxι : x ^ ι = x ^ (ι / 2) * x ^ (ι / 2) := by rw [← Real.rpow_add hx0]; ring_nf
  have hxι4 : 4 ≤ x ^ ι := by rw [hxι]; nlinarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h2r : 2 * (r : ℝ) ≤ x ^ ι := by rw [hxι]; nlinarith
  have hphi : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 hr
  set P := ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun p hp => by
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2
    have : 0 < 1 - 2 / (p : ℝ) := by
      have : 2 / (p : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
      linarith
    positivity
  -- the primes `ℓ`
  set Lset := (Finset.Icc 1 ⌊x⌋₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ x ^ ι < (ℓ : ℝ) ∧ ℓ ≡ 1 [MOD r] ∧
    2 * (ℓ : ℝ) ≤ x ^ (1 - ι)) with hLset
  set S : ℕ → Finset ℕ := fun ℓ => (Finset.Icc 1 ⌊x / (2 * (ℓ : ℝ))⌋₊).filter (fun n : ℕ =>
    ((((2 * ℓ * d) * n : ℕ) : ℤ) + a).natAbs.Prime ∧ (x / (2 * (ℓ : ℝ))) ^ ι ≤ (n.minFac : ℝ)) with hS
  set T := (Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
      ¬ (k / 2).Prime ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
      ∃ ℓ ∈ k.primeFactors, ℓ ≠ 2 ∧ r ∣ ℓ - 1 with hT
  have hsub : T ⊆ Lset.biUnion (fun ℓ => (S ℓ).image (fun n => 2 * ℓ * n)) := by
    intro k hk
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkx⟩, hev, hmin, hnp, hpr, ℓ, hℓk, hℓ2, hrℓ⟩ := hk
    have hℓp := Nat.prime_of_mem_primeFactors hℓk
    have hℓdk := Nat.dvd_of_mem_primeFactors hℓk
    set m := k / 2 with hm
    have hkm : k = 2 * m := (Nat.two_mul_div_two_of_even hev).symm
    have hℓm : ℓ ∣ m := by
      rw [hkm] at hℓdk
      have hcop : Nat.Coprime ℓ 2 := (Nat.coprime_primes hℓp Nat.prime_two).2 hℓ2
      exact hcop.dvd_of_dvd_mul_left hℓdk
    have hm1 : 1 ≤ m := by omega
    obtain ⟨n, hn⟩ := hℓm
    have hn0 : n ≠ 0 := by rintro rfl; omega
    have hn1 : n ≠ 1 := by rintro rfl; rw [mul_one] at hn; exact hnp (hn ▸ hℓp)
    have hmin_n : m.minFac ≤ n.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime hn1).two_le
        ((Nat.minFac_dvd n).trans (Dvd.intro_left ℓ hn.symm))
    have hmin_ℓ : m.minFac ≤ ℓ := Nat.minFac_le_of_dvd hℓp.two_le (Dvd.intro n hn.symm)
    have hnfac : n.minFac ≤ n := Nat.minFac_le (Nat.pos_of_ne_zero hn0)
    have hℓx : x ^ ι < (ℓ : ℝ) := lt_of_lt_of_le hmin (by exact_mod_cast hmin_ℓ)
    have hnx : x ^ ι < (n.minFac : ℝ) := lt_of_lt_of_le hmin (by exact_mod_cast hmin_n)
    have hnxn : x ^ ι < (n : ℝ) := lt_of_lt_of_le hnx (by exact_mod_cast hnfac)
    have hk2ln : k = 2 * ℓ * n := by rw [hkm, hn]; ring
    have hkR : (2 * (ℓ : ℝ) * n) ≤ x := by
      have : ((2 * ℓ * n : ℕ) : ℝ) ≤ x := by
        rw [← hk2ln]; exact le_trans (by exact_mod_cast hkx) (Nat.floor_le hx0.le)
      push_cast at this; exact this
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓp.pos
    have hxpos : 0 < x ^ ι := Real.rpow_pos_of_pos hx0 _
    rw [Finset.mem_biUnion]
    refine ⟨ℓ, ?_, ?_⟩
    · rw [hLset, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hℓp.one_lt.le, ?_⟩, hℓp, hℓx, ?_, ?_⟩
      · have : ℓ ≤ k := Nat.le_of_dvd (by omega) hℓdk
        omega
      · exact ((Nat.modEq_iff_dvd' hℓp.one_lt.le).2 hrℓ).symm
      · -- `2ℓ ≤ x/n < x^{1-ι}`
        have h1 : 2 * (ℓ : ℝ) ≤ x / n := by
          rw [le_div_iff₀ (by linarith)]; linarith
        have h2 : x / n < x / x ^ ι := div_lt_div_of_pos_left hx0 hxpos hnxn
        have h3 : x / x ^ ι = x ^ (1 - ι) := by
          rw [Real.rpow_sub hx0, Real.rpow_one]
        linarith
    · rw [Finset.mem_image]
      refine ⟨n, ?_, hk2ln.symm⟩
      rw [hS, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.one_le_iff_ne_zero.2 hn0, ?_⟩, ?_, ?_⟩
      · apply Nat.le_floor
        rw [le_div_iff₀ (by linarith)]; linarith
      · have : 2 * ℓ * d * n = d * k := by rw [hk2ln]; ring
        rw [this]; exact hpr
      · have hX : x / (2 * ℓ) ≤ x := div_le_self hx0.le (by linarith)
        have : (x / (2 * ℓ)) ^ ι ≤ x ^ ι :=
          Real.rpow_le_rpow (by positivity) hX hι.le
        linarith
  -- the bound for each `ℓ`
  have hSℓ : ∀ ℓ ∈ Lset, ((S ℓ).card : ℝ) ≤ C₃' / ι ^ 2 * P * x / (ℓ * Real.log x ^ 2) := by
    intro ℓ hℓ
    rw [hLset, Finset.mem_filter] at hℓ
    obtain ⟨_, hℓp, hℓx, _, hℓ2⟩ := hℓ
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓp.pos
    set X := x / (2 * (ℓ : ℝ)) with hX
    have hXge : x ^ ι ≤ X := by
      rw [hX, le_div_iff₀ (by linarith)]
      have : x ^ ι * x ^ (1 - ι) = x := by rw [← Real.rpow_add hx0]; norm_num
      have hxpos : 0 < x ^ ι := Real.rpow_pos_of_pos hx0 _
      nlinarith
    have hX2 : 2 ≤ X := by linarith
    have hXpos : 0 < X := by linarith
    have hlogX : ι * Real.log x ≤ Real.log X := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hXge
      rwa [Real.log_rpow hx0] at this
    have h1 := hC₃ (2 * ℓ * d) X hX2
    have hset : {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ ((((2 * ℓ * d) * n : ℕ) : ℤ) + a).natAbs.Prime ∧
        X ^ ι ≤ (n.minFac : ℝ)} = ↑(S ℓ) := by
      ext n
      rw [hS]
      simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, Nat.le_floor h2⟩, h3, h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        have h2' : (n : ℝ) ≤ (⌊x / ((2 * ℓ : ℕ) : ℝ)⌋₊ : ℝ) := by exact_mod_cast h2
        have e : x / ((2 * ℓ : ℕ) : ℝ) = X := by rw [hX]; push_cast; ring
        rw [e] at h2'
        exact ⟨h1, le_trans h2' (Nat.floor_le hXpos.le), h3, h4⟩
    rw [hset, Set.ncard_coe_finset] at h1
    have hPl := P_le d ℓ hd hℓp (by
      have : (4 : ℝ) < ℓ := lt_of_le_of_lt hxι4 hℓx
      exact_mod_cast this.le)
    have hP2 : 0 ≤ ∏ p ∈ (2 * ℓ * d).primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ :=
      Finset.prod_nonneg fun p hp => by
        have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2
        have : 0 < 1 - 2 / (p : ℝ) := by
          have : 2 / (p : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
          linarith
        positivity
    have hC₃le : C₃ ≤ C₃' := le_max_left _ _
    have hlogXpos : 0 < Real.log X := lt_of_lt_of_le (by positivity) hlogX
    calc ((S ℓ).card : ℝ)
        ≤ C₃ * (∏ p ∈ (2 * ℓ * d).primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) * X /
            Real.log X ^ 2 := h1
      _ ≤ C₃' * (2 * P) * X / Real.log X ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hXpos.le
          calc C₃ * (∏ p ∈ (2 * ℓ * d).primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹)
              ≤ C₃' * (∏ p ∈ (2 * ℓ * d).primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) :=
                mul_le_mul_of_nonneg_right hC₃le hP2
            _ ≤ C₃' * (2 * P) := mul_le_mul_of_nonneg_left hPl hC₃'pos.le
      _ ≤ C₃' * (2 * P) * X / (ι * Real.log x) ^ 2 := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact pow_le_pow_left₀ (by positivity) hlogX 2
      _ = C₃' / ι ^ 2 * P * x / (ℓ * Real.log x ^ 2) := by
          rw [hX]; field_simp
  -- the sum over `ℓ`
  have hsumℓ : ∑ ℓ ∈ Lset, (1 : ℝ) / ℓ ≤ 4 * CB / (ι * Nat.totient r) := by
    have h1 : ∑ ℓ ∈ Lset, (1 : ℝ) / ℓ ≤
        ∑ ℓ ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ x ^ ι < (ℓ : ℝ) ∧ ℓ ≡ 1 [MOD r]),
          (1 : ℝ) / ℓ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro ℓ hℓ
        rw [hLset, Finset.mem_filter] at hℓ
        exact Finset.mem_filter.2 ⟨hℓ.1, hℓ.2.1, hℓ.2.2.1, hℓ.2.2.2.1⟩
      · intro _ _ _; positivity
    have hxιx : x ^ ι ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (show ι ≤ 1 by linarith); rwa [Real.rpow_one] at this
    have h2 := hbt r (x ^ ι) x hr h2r hxιx
    have hlBA : Real.log (x / x ^ ι) ≤ Real.log x := by
      apply Real.log_le_log (by positivity); exact div_le_self hx0.le (by linarith)
    have hlAr : ι / 2 * Real.log x ≤ Real.log (x ^ ι / r) := by
      have h3 : x ^ ι / x ^ (ι / 2) ≤ x ^ ι / r := div_le_div_of_nonneg_left (by positivity) hr0 hrx
      have h4 : x ^ ι / x ^ (ι / 2) = x ^ (ι / 2) := by
        rw [← Real.rpow_sub hx0]; ring_nf
      rw [h4] at h3
      have := Real.log_le_log (by positivity) h3
      rwa [Real.log_rpow hx0] at this
    have hlAr0 : 0 < Real.log (x ^ ι / r) := lt_of_lt_of_le (by positivity) hlAr
    calc ∑ ℓ ∈ Lset, (1 : ℝ) / ℓ ≤ _ := h1
      _ ≤ CB * (Real.log (x / x ^ ι) + 1) / (Nat.totient r * Real.log (x ^ ι / r)) := h2
      _ ≤ CB * (2 * Real.log x) / (Nat.totient r * (ι / 2 * Real.log x)) := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hCB.le)
            (by positivity) (mul_le_mul_of_nonneg_left hlAr hphi.le)
      _ = 4 * CB / (ι * Nat.totient r) := by field_simp; ring
  -- combine
  have hcard : (T.card : ℝ) ≤ ∑ ℓ ∈ Lset, ((S ℓ).card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Lset) (t := fun ℓ => (S ℓ).image (fun n => 2 * ℓ * n))
    have h3 : ∑ ℓ ∈ Lset, ((S ℓ).image (fun n => 2 * ℓ * n)).card ≤ ∑ ℓ ∈ Lset, (S ℓ).card :=
      Finset.sum_le_sum fun ℓ _ => Finset.card_image_le
    have : T.card ≤ ∑ ℓ ∈ Lset, (S ℓ).card := h1.trans (h2.trans h3)
    exact_mod_cast this
  calc (T.card : ℝ) ≤ ∑ ℓ ∈ Lset, ((S ℓ).card : ℝ) := hcard
    _ ≤ ∑ ℓ ∈ Lset, C₃' / ι ^ 2 * P * x / (ℓ * Real.log x ^ 2) := Finset.sum_le_sum hSℓ
    _ = (C₃' / ι ^ 2 * P * x / Real.log x ^ 2) * ∑ ℓ ∈ Lset, (1 : ℝ) / ℓ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ℓ _; field_simp
    _ ≤ (C₃' / ι ^ 2 * P * x / Real.log x ^ 2) * (4 * CB / (ι * Nat.totient r)) :=
        mul_le_mul_of_nonneg_left hsumℓ (by positivity)
    _ = 4 * C₃' * CB / ι ^ 3 * P * x / (Nat.totient r * Real.log x ^ 2) := by field_simp
