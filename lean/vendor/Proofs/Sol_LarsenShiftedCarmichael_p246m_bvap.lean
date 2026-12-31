/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246m_bvap`, Prove2Me theorem 4a2cd53f-1188-5580-aafc-f38cfa491df7
  https://prove2.me/theorems/4a2cd53f-1188-5580-aafc-f38cfa491df7
Submission 477588a6-52e4-49d1-8bea-05a7d3305181 by vincentmele,
  submitted 2026-12-29 17:55 UTC, accepted 2026-12-29 17:56 UTC.
Statement by vincentmele, published 2026-12-29 17:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_bvap`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_ABCarmichael_bombieri_vinogradov
import Theorems.Thm_LarsenShiftedCarmichael_p246m_invphi

open LarsenShiftedCarmichael Filter Topology

namespace M32b

private lemma piAP_eq (Y : ℝ) (hY : 0 ≤ Y) (q c : ℕ) :
    piAP Y q (c : ℤ) =
      ((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ c [MOD q])).card := by
  unfold piAP
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
  rw [← Int.natCast_modEq_iff, Nat.lt_succ_iff, Nat.le_floor_iff hY]
  tauto

private lemma pi_eq (Y : ℝ) :
    Nat.primeCounting ⌊Y⌋₊ = ((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime)).card := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private lemma exists_max (Y : ℝ) (q : ℕ) (hq : 1 ≤ q) :
    ∃ c : ℕ, Nat.Coprime c q ∧
      apError Y q = |(piAP Y q (c : ℤ) : ℝ) - (Nat.primeCounting ⌊Y⌋₊ : ℝ) / (Nat.totient q : ℝ)| := by
  unfold apError
  haveI : Nonempty {c : ℕ // c < q ∧ Nat.Coprime c q} := by
    refine ⟨⟨1 % q, Nat.mod_lt _ hq, ?_⟩⟩
    rcases Nat.lt_or_ge 1 q with h | h
    · rw [Nat.mod_eq_of_lt h]; exact Nat.coprime_one_left _
    · have : q = 1 := by omega
      subst this; simp
  haveI : Finite {c : ℕ // c < q ∧ Nat.Coprime c q} :=
    Finite.of_injective (fun c : {c : ℕ // c < q ∧ Nat.Coprime c q} => (⟨c.1, c.2.1⟩ : Fin q))
      (by intro a b h; apply Subtype.ext; simpa using h)
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
    (f := fun c : {c : ℕ // c < q ∧ Nat.Coprime c q} =>
      |(piAP Y q (c.1 : ℤ) : ℝ) - (Nat.primeCounting ⌊Y⌋₊ : ℝ) / (Nat.totient q : ℝ)|)
  exact ⟨c.1, c.2.2, hc.symm⟩

end M32b

open M32b in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_bvap (A : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ Q : ℝ, Q ≤ Y ^ ((1 : ℝ) / 2 - κ) →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, apError Y q ≤ C * Y / Real.log Y ^ A := by
  obtain ⟨B, C₁, hB, hBV⟩ := ABCarmichael.bombieri_vinogradov ((A : ℝ) + 2) (by positivity)
  have hev1 : ∀ᶠ Y : ℝ in atTop, Real.log Y ^ B ≤ Y ^ κ := by
    have := (isLittleO_log_rpow_rpow_atTop B hκ).bound (c := 1) one_pos
    filter_upwards [this, eventually_gt_atTop 1] with Y hY hY1
    have h1 : 0 < Real.log Y := Real.log_pos hY1
    rw [Real.norm_of_nonneg (by positivity), one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hY
    exact hY
  have hev2 : ∀ᶠ Y : ℝ in atTop, Real.log Y ^ B ≤ Y ^ ((1 : ℝ) / 2) := by
    have := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 2)).bound (c := 1) one_pos
    filter_upwards [this, eventually_gt_atTop 1] with Y hY hY1
    have h1 : 0 < Real.log Y := Real.log_pos hY1
    rw [Real.norm_of_nonneg (by positivity), one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hY
    exact hY
  have hev : ∀ᶠ Y : ℝ in atTop, 2 ≤ Y ∧ Real.exp 1 ≤ Y ∧ Real.log Y ^ B ≤ Y ^ κ ∧
      Real.log Y ^ B ≤ Y ^ ((1 : ℝ) / 2) :=
    (eventually_ge_atTop 2).and ((eventually_ge_atTop (Real.exp 1)).and (hev1.and hev2))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 hev
  refine ⟨13 * max C₁ 0, Y₀, fun Y hY Q hQ => ?_⟩
  obtain ⟨hY2, hYe, h1, h2⟩ := hY₀ Y hY
  have hYpos : 0 < Y := by linarith
  have hL1 : 1 ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hYpos]; exact hYe
  have hLpos : 0 < Real.log Y := by linarith
  set L := Real.log Y with hL
  -- the upper limit of the Bombieri-Vinogradov sum
  set M := ⌊Y ^ ((1 : ℝ) / 2) * L ^ (-B)⌋₊ with hM
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hLpos B
  have hrpow : L ^ (-B) = (L ^ B)⁻¹ := Real.rpow_neg hLpos.le B
  have hMge : 1 ≤ M := by
    rw [hM, Nat.one_le_floor_iff, hrpow]
    rw [← div_eq_mul_inv, le_div_iff₀ hLB]; linarith
  have hQM : ⌊Q⌋₊ ≤ M := by
    apply Nat.floor_le_floor
    refine hQ.trans ?_
    rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ hLB, Real.rpow_sub hYpos]
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hYpos κ)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- choose maximising classes
  classical
  let j : ℕ → ℕ := fun q => if h : 1 ≤ q then Classical.choose (exists_max Y q h) else 1
  have hj : ∀ q, Nat.Coprime (j q) q := by
    intro q
    by_cases h : 1 ≤ q
    · simp only [j, dif_pos h]; exact (Classical.choose_spec (exists_max Y q h)).1
    · simp only [j, dif_neg h]; exact Nat.coprime_one_left _
  have hjeq : ∀ q, 1 ≤ q → apError Y q =
      |(piAP Y q (j q : ℤ) : ℝ) - (Nat.primeCounting ⌊Y⌋₊ : ℝ) / (Nat.totient q : ℝ)| := by
    intro q h
    simp only [j, dif_pos h]; exact (Classical.choose_spec (exists_max Y q h)).2
  have hBVY := hBV Y hY2 (fun _ => Y) j (fun _ => ⟨hY2, le_rfl⟩) hj
  set li := ∫ t in (2 : ℝ)..Y, 1 / Real.log t with hli
  let T : ℕ → ℝ := fun q =>
    |(((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℝ) -
      li / (Nat.totient q : ℝ)|
  have hT : ∑ q ∈ Finset.Icc 1 M, T q ≤ C₁ * Y / L ^ ((A : ℝ) + 2) := hBVY
  have hTnn : ∀ q, 0 ≤ T q := fun q => abs_nonneg _
  have hπ : (Nat.primeCounting ⌊Y⌋₊ : ℝ) =
      (((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ j 1 [MOD 1])).card : ℝ) := by
    rw [pi_eq]
    congr 2
    apply Finset.filter_congr
    intro p _; simp [Nat.modEq_one]
  set b₁ := |(Nat.primeCounting ⌊Y⌋₊ : ℝ) - li| with hb₁
  have hb₁T : b₁ = T 1 := by
    simp only [hb₁, T, ← hπ]; simp
  have hb₁le : b₁ ≤ C₁ * Y / L ^ ((A : ℝ) + 2) := by
    rw [hb₁T]
    refine le_trans ?_ hT
    exact Finset.single_le_sum (f := T) (fun q _ => hTnn q) (Finset.mem_Icc.2 ⟨le_rfl, hMge⟩)
  have hb₁nn : 0 ≤ b₁ := abs_nonneg _
  -- term by term
  have hterm : ∀ q ∈ Finset.Icc 1 M, apError Y q ≤ T q + b₁ * (1 / (Nat.totient q : ℝ)) := by
    intro q hq
    have hq1 := (Finset.mem_Icc.1 hq).1
    have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq1
    rw [hjeq q hq1, piAP_eq Y hYpos.le]
    simp only [T]
    have : (((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℝ) -
        (Nat.primeCounting ⌊Y⌋₊ : ℝ) / (Nat.totient q : ℝ) =
        ((((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℝ) -
          li / (Nat.totient q : ℝ)) + (li - (Nat.primeCounting ⌊Y⌋₊ : ℝ)) / (Nat.totient q : ℝ) := by
      ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    gcongr
    rw [abs_div, abs_of_pos hφ, abs_sub_comm, mul_one_div]
  have hsum : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, apError Y q ≤ ∑ q ∈ Finset.Icc 1 M, apError Y q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc le_rfl hQM
    · intro q _ _
      unfold apError
      exact Real.iSup_nonneg (fun c => abs_nonneg _)
  have hφsum := LarsenShiftedCarmichael.p246m_invphi M
  have hMY : Real.log M ≤ L := by
    rw [hL]
    apply Real.log_le_log (by exact_mod_cast hMge)
    rw [hM]
    refine (Nat.floor_le (by positivity)).trans ?_
    calc Y ^ ((1 : ℝ) / 2) * L ^ (-B) ≤ Y ^ ((1 : ℝ) / 2) * 1 := by
          gcongr
          rw [hrpow]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL1 hB.le)
      _ ≤ Y := by
          rw [mul_one]
          exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hMge)
  have hsq : (1 + Real.log M) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have hLA : L ^ ((A : ℝ) + 2) = L ^ A * L ^ 2 := by
    rw [Real.rpow_add hLpos, Real.rpow_natCast, Real.rpow_two]
  have hLA' : 0 < L ^ A := by positivity
  calc ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, apError Y q
      ≤ ∑ q ∈ Finset.Icc 1 M, apError Y q := hsum
    _ ≤ ∑ q ∈ Finset.Icc 1 M, (T q + b₁ * (1 / (Nat.totient q : ℝ))) := Finset.sum_le_sum hterm
    _ = ∑ q ∈ Finset.Icc 1 M, T q + b₁ * ∑ q ∈ Finset.Icc 1 M, (1 / (Nat.totient q : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ C₁ * Y / L ^ ((A : ℝ) + 2) + b₁ * (3 * (4 * L ^ 2)) := by
        gcongr
        exact hφsum.trans (by gcongr)
    _ ≤ C₁ * Y / L ^ ((A : ℝ) + 2) + (C₁ * Y / L ^ ((A : ℝ) + 2)) * (12 * L ^ 2) := by
        have h12 : 0 ≤ 12 * L ^ 2 := by positivity
        have h3 := mul_le_mul_of_nonneg_right hb₁le h12
        have h4 : b₁ * (3 * (4 * L ^ 2)) = b₁ * (12 * L ^ 2) := by ring
        rw [h4]
        linarith
    _ = C₁ * Y / L ^ A * (1 / L ^ 2 + 12) := by
        rw [hLA]; field_simp
    _ ≤ (13 * max C₁ 0) * Y / L ^ A := by
        have hC : C₁ ≤ max C₁ 0 := le_max_left _ _
        have hL2 : 1 / L ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        have : C₁ * Y / L ^ A * (1 / L ^ 2 + 12) ≤ (max C₁ 0) * Y / L ^ A * 13 := by
          apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
          gcongr
        calc _ ≤ (max C₁ 0) * Y / L ^ A * 13 := this
          _ = _ := by ring
