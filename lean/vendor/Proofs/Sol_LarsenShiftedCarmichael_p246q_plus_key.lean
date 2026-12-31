/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246q_plus_key`, Prove2Me theorem 7d180800-87b6-5355-8b53-ca9e018a30af
  https://prove2.me/theorems/7d180800-87b6-5355-8b53-ca9e018a30af
Submission 478c0e8c-9256-44dd-a0f8-ab3325e2a286 by vincentmele,
  submitted 2026-12-30 22:36 UTC, accepted 2026-12-30 22:38 UTC.
Statement by vincentmele, published 2026-12-30 22:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 22:38 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246q_plus_key`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246q_plus_survivors
import Theorems.Thm_LarsenShiftedCarmichael_p246q_plus_kills

open LarsenShiftedCarmichael

namespace QYP

/-- the primes `p ∈ (Z, 2Z]` with `p + 1` free of `S` and without a prime factor `> Y`. -/
private noncomputable def Tb (S : Finset ℕ) (Y Z : ℕ) : Finset ℕ := open Classical in
  (Finset.Ioc Z (2 * Z)).filter (fun p => p.Prime ∧ (∀ q ∈ S, ¬ q ∣ p + 1) ∧
    ¬ ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ p + 1)

private lemma mem_Tb {S : Finset ℕ} {Y Z p : ℕ} : p ∈ Tb S Y Z ↔ Z < p ∧ p ≤ 2 * Z ∧ p.Prime ∧
    (∀ q ∈ S, ¬ q ∣ p + 1) ∧ ¬ ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ p + 1 := by
  classical
  simp only [Tb, Finset.mem_filter, Finset.mem_Ioc]
  tauto

private lemma Tb_card (S : Finset ℕ) (Y Z : ℕ) (c C η : ℝ)
    (hsv : c * Z / Real.log Z ≤ ((((Finset.Ioc Z (2 * Z)).filter
        (fun p : ℕ => p.Prime ∧ ∀ q ∈ S, ¬ q ∣ p + 1)).card : ℕ) : ℝ))
    (hk : ({p : ℕ | p.Prime ∧ Z < p ∧ p ≤ 2 * Z ∧ ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ p + 1}.ncard : ℝ) ≤
      C * η * Z / Real.log Z)
    (hCη : C * η * Z / Real.log Z ≤ c * Z / Real.log Z / 2) :
    c * Z / Real.log Z / 2 ≤ (((Tb S Y Z).card : ℕ) : ℝ) := by
  classical
  set SV := (Finset.Ioc Z (2 * Z)).filter (fun p : ℕ => p.Prime ∧ ∀ q ∈ S, ¬ q ∣ p + 1) with hSV
  set K : Set ℕ := {p : ℕ | p.Prime ∧ Z < p ∧ p ≤ 2 * Z ∧ ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ p + 1} with hK
  have hKfin : K.Finite := (Set.finite_Icc 0 (2 * Z)).subset (fun p hp => ⟨Nat.zero_le _, hp.2.2.1⟩)
  have hsub : (↑SV : Set ℕ) ⊆ ↑(Tb S Y Z) ∪ K := by
    intro p hp
    simp only [hSV, Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    by_cases h5 : ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ p + 1
    · right; exact ⟨h3, h1, h2, h5⟩
    · left; exact_mod_cast mem_Tb.mpr ⟨h1, h2, h3, h4, h5⟩
  have h1 : SV.card ≤ (Tb S Y Z).card + K.ncard := by
    calc SV.card = (↑SV : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (↑(Tb S Y Z) ∪ K).ncard := Set.ncard_le_ncard hsub ((Finset.finite_toSet _).union hKfin)
      _ ≤ (↑(Tb S Y Z) : Set ℕ).ncard + K.ncard := Set.ncard_union_le _ _
      _ = _ := by rw [Set.ncard_coe_finset]
  have h2 : (SV.card : ℝ) ≤ ((Tb S Y Z).card : ℝ) + (K.ncard : ℝ) := by exact_mod_cast h1
  linarith

private lemma Tb_sum (S : Finset ℕ) (Y Z : ℕ) (hZ : 1 ≤ Z) :
    ((Tb S Y Z).card : ℝ) / (2 * Z) ≤ ∑ p ∈ Tb S Y Z, 1 / ((p : ℝ) - 1) := by
  have hZR : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  have : ∀ p ∈ Tb S Y Z, 1 / (2 * (Z : ℝ)) ≤ 1 / ((p : ℝ) - 1) := by
    intro p hp
    obtain ⟨h1, h2, h3, _⟩ := mem_Tb.mp hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast h3.two_le
    have hp2Z : (p : ℝ) ≤ 2 * Z := by exact_mod_cast h2
    apply one_div_le_one_div_of_le (by linarith)
    linarith
  calc ((Tb S Y Z).card : ℝ) / (2 * Z) = ∑ p ∈ Tb S Y Z, 1 / (2 * (Z : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum this

end QYP

open QYP in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246q_plus_key (M : ℝ) (hM : 0 < M) : ∃ δ : ℝ, 0 < δ ∧ ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 ≤ q) →
    (∀ q ∈ S, ∀ q' ∈ S, ¬ q ∣ q' + 1) → ∑ q ∈ S, 1 / ((q : ℝ) - 1) ≤ M →
    ∃ T : Finset ℕ, Disjoint S T ∧ (∀ q ∈ T, q.Prime ∧ 3 ≤ q) ∧
      (∀ q ∈ S ∪ T, ∀ q' ∈ S ∪ T, ¬ q ∣ q' + 1) ∧ δ ≤ ∑ q ∈ T, 1 / ((q : ℝ) - 1) := by
  classical
  obtain ⟨c, hc, hsurv⟩ := p246q_plus_survivors M hM
  obtain ⟨C, hC, hkill⟩ := p246q_plus_kills
  set η : ℝ := min (1 / 2) (c / (2 * C)) with hη
  have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hCη : C * η ≤ c / 2 := by
    have : η ≤ c / (2 * C) := min_le_right _ _
    calc C * η ≤ C * (c / (2 * C)) := mul_le_mul_of_nonneg_left this hC.le
      _ = c / 2 := by field_simp
  obtain ⟨Y₀, hY₀⟩ := hkill η hηpos hη2
  refine ⟨c * η / 12, by positivity, fun S hS hvalid hSM => ?_⟩
  obtain ⟨Z₀, hZ₀⟩ := hsurv S hS hSM
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => (hS q hq).1
  set w : ℕ := S.sup id with hw
  have hwS : ∀ q ∈ S, q ≤ w := fun q hq => Finset.le_sup (f := id) hq
  -- choose Y
  obtain ⟨Y, hY⟩ := exists_nat_ge ((Y₀ : ℝ) + Z₀ + w + 4 + Real.exp (2 / η))
  have hexp0 : 0 < Real.exp (2 / η) := Real.exp_pos _
  have hY₀0 : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
  have hZ₀0 : (0 : ℝ) ≤ Z₀ := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hYY₀ : Y₀ ≤ Y := by
    have : (Y₀ : ℝ) ≤ Y := by linarith
    exact_mod_cast this
  have hYZ₀ : Z₀ ≤ Y := by
    have : (Z₀ : ℝ) ≤ Y := by linarith
    exact_mod_cast this
  have hYw : w + 1 ≤ Y := by
    have : (w : ℝ) + 1 ≤ Y := by linarith
    exact_mod_cast this
  have hY4R : (4 : ℝ) ≤ Y := by linarith
  have hY4 : 4 ≤ Y := by exact_mod_cast hY4R
  have hYpos : (0 : ℝ) < Y := by linarith
  have hlogY : 2 / η ≤ Real.log Y := by
    have h : Real.exp (2 / η) ≤ Y := by linarith
    have := Real.log_le_log hexp0 h
    rwa [Real.log_exp] at this
  have hlogYpos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hηlog : 2 ≤ η * Real.log Y := by
    have := (div_le_iff₀ hηpos).mp hlogY
    linarith
  set L : ℕ := ⌊η * Real.log Y⌋₊ with hL
  have hLge : η * Real.log Y / 2 ≤ L := by
    have := Nat.lt_floor_add_one (η * Real.log Y)
    linarith
  have hLle : (L : ℝ) ≤ η * Real.log Y := Nat.floor_le (by positivity)
  -- blocks
  have hblock : ∀ i ∈ Finset.range L, c / (6 * Real.log Y) ≤
      ∑ p ∈ Tb S Y (Y * 2 ^ i), 1 / ((p : ℝ) - 1) := by
    intro i hi
    have hi' : (i : ℝ) ≤ η * Real.log Y := by
      have : i ≤ L := (Finset.mem_range.mp hi).le
      exact (by exact_mod_cast this : (i : ℝ) ≤ L).trans hLle
    set Z : ℕ := Y * 2 ^ i with hZ
    have hYZ : Y ≤ Z := Nat.le_mul_of_pos_right _ (by positivity)
    have hZpos : (0 : ℝ) < Z := by
      have : (Y : ℝ) ≤ Z := by exact_mod_cast hYZ
      linarith
    have hZY : (Z : ℝ) ≤ (Y : ℝ) ^ (1 + η) := by
      have h2i : (2 : ℝ) ^ i ≤ Real.exp (η * Real.log Y) := by
        calc (2 : ℝ) ^ i = Real.exp (i * Real.log 2) := by
              rw [← Real.log_rpow (by norm_num), Real.exp_log (by positivity)]
              simp
          _ ≤ Real.exp (η * Real.log Y) := by
              apply Real.exp_le_exp.mpr
              have : Real.log 2 ≤ 1 := by
                have := Real.log_two_lt_d9; linarith
              have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
              nlinarith
      have h2 : Real.exp (η * Real.log Y) = (Y : ℝ) ^ η := by
        rw [Real.rpow_def_of_pos hYpos]; ring_nf
      rw [Real.rpow_add hYpos, Real.rpow_one, hZ]
      push_cast
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h2i hYpos.le
    have hlogZ : Real.log Z ≤ (3 / 2) * Real.log Y := by
      have h1 := Real.log_le_log hZpos hZY
      rw [Real.log_rpow hYpos] at h1
      nlinarith
    have hlogZpos : 0 < Real.log Z := by
      have hZ1 : (1 : ℝ) < Z := by
        have : (Y : ℝ) ≤ Z := by exact_mod_cast hYZ
        linarith
      exact Real.log_pos hZ1
    have hsv := hZ₀ Z (hYZ₀.trans hYZ)
    have hk := hY₀ Y Z hYY₀ hYZ hZY
    have hCη' : C * η * Z / Real.log Z ≤ c * Z / Real.log Z / 2 := by
      have : 0 ≤ (Z : ℝ) / Real.log Z := by positivity
      calc C * η * Z / Real.log Z = (C * η) * ((Z : ℝ) / Real.log Z) := by ring
        _ ≤ (c / 2) * ((Z : ℝ) / Real.log Z) := mul_le_mul_of_nonneg_right hCη this
        _ = c * Z / Real.log Z / 2 := by ring
    have hcard := Tb_card S Y Z c C η hsv hk hCη'
    have hsum := Tb_sum S Y Z (by omega)
    have h1 : c / (4 * Real.log Z) ≤ ((Tb S Y Z).card : ℝ) / (2 * Z) := by
      rw [le_div_iff₀ (by positivity)]
      have : c / (4 * Real.log Z) * (2 * Z) = c * Z / Real.log Z / 2 := by field_simp; ring
      rw [this]; exact hcard
    have h2 : c / (6 * Real.log Y) ≤ c / (4 * Real.log Z) := by
      apply div_le_div_of_nonneg_left hc.le (by positivity)
      linarith
    exact h2.trans (h1.trans hsum)
  -- the set T
  set T : Finset ℕ := (Finset.range L).biUnion (fun i => Tb S Y (Y * 2 ^ i)) with hT
  have hmemT : ∀ p ∈ T, ∃ i, Y * 2 ^ i < p ∧ Y ≤ Y * 2 ^ i ∧ p ≤ 2 * (Y * 2 ^ i) ∧ p.Prime ∧
      (∀ q ∈ S, ¬ q ∣ p + 1) ∧ ¬ ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ∣ p + 1 := by
    intro p hp
    simp only [hT, Finset.mem_biUnion, Finset.mem_range] at hp
    obtain ⟨i, _, hpi⟩ := hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_Tb.mp hpi
    exact ⟨i, h1, Nat.le_mul_of_pos_right _ (by positivity), h2, h3, h4, h5⟩
  have hTY : ∀ p ∈ T, Y < p := by
    intro p hp
    obtain ⟨i, h1, h2, _⟩ := hmemT p hp
    omega
  have hSw : ∀ q ∈ S, q < Y := fun q hq => by have := hwS q hq; omega
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro q hq hqT
    have := hSw q hq
    have := hTY q hqT
    omega
  · intro q hq
    obtain ⟨i, h1, h2, h3, h4, _⟩ := hmemT q hq
    exact ⟨h4, by have := hTY q hq; omega⟩
  · intro q hq q' hq'
    rw [Finset.mem_union] at hq hq'
    rcases hq with hq | hq <;> rcases hq' with hq' | hq'
    · exact hvalid q hq q' hq'
    · obtain ⟨i, _, _, _, _, h5, _⟩ := hmemT q' hq'
      exact h5 q hq
    · -- q in T, q' in S: `0 < q' + 1 ≤ Y < q`
      have hqY := hTY q hq
      have hq'Y := hSw q' hq'
      intro hdvd
      have : q ≤ q' + 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    · -- both in T
      obtain ⟨i, h1, h2, h3, h4, _⟩ := hmemT q hq
      obtain ⟨j, _, _, _, _, _, h7⟩ := hmemT q' hq'
      intro hdvd
      exact h7 ⟨q, h4, by omega, hdvd⟩
  · -- the mass
    have hdisj : (↑(Finset.range L) : Set ℕ).PairwiseDisjoint (fun i => Tb S Y (Y * 2 ^ i)) := by
      intro i hi j hj hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpi hpj
      obtain ⟨a1, a2, a3, _⟩ := mem_Tb.mp hpi
      obtain ⟨b1, b2, b3, _⟩ := mem_Tb.mp hpj
      rcases lt_or_gt_of_ne hij with h | h
      · have : 2 * (Y * 2 ^ i) ≤ Y * 2 ^ j := by
          have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
          calc 2 * (Y * 2 ^ i) = Y * 2 ^ (i + 1) := by ring
            _ ≤ Y * 2 ^ j := Nat.mul_le_mul_left _ this
        omega
      · have : 2 * (Y * 2 ^ j) ≤ Y * 2 ^ i := by
          have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
          calc 2 * (Y * 2 ^ j) = Y * 2 ^ (j + 1) := by ring
            _ ≤ Y * 2 ^ i := Nat.mul_le_mul_left _ this
        omega
    rw [hT, Finset.sum_biUnion hdisj]
    calc c * η / 12 ≤ (L : ℝ) * (c / (6 * Real.log Y)) := by
          have : η * Real.log Y / 2 * (c / (6 * Real.log Y)) = c * η / 12 := by
            field_simp; ring
          rw [← this]
          exact mul_le_mul_of_nonneg_right hLge (by positivity)
      _ = ∑ i ∈ Finset.range L, c / (6 * Real.log Y) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hblock
