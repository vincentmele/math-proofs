/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246v_reduction`, Prove2Me theorem bed58c2e-0249-5a28-bae1-8331392183d9
  https://prove2.me/theorems/bed58c2e-0249-5a28-bae1-8331392183d9
Submission af6014b8-85bb-4364-8e70-00b6a408e95b by vincentmele,
  submitted 2026-12-29 21:26 UTC, accepted 2026-12-29 21:27 UTC.
Statement by vincentmele, published 2026-12-29 21:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_reduction`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246v_apchar
import Theorems.Thm_LarsenShiftedCarmichael_p246v_regroup
import Theorems.Thm_LarsenShiftedCarmichael_p246m_invphi
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_phi_facts

/-!
From primes in progressions to primitive characters, for the moduli `q ≤ Q` divisible by `2d`:
`Σ_{q ≤ Q, 2d | q} E(X, q) ≤ 6 (1 + log Q)² Σ_{q₁ ≤ Q} (q₁, 2d)/(φ(q₁) φ(2d)) Σ*_{χ mod q₁} max_{X' ≤ X} |ψ'(X', χ)|
  + (2Q/d)(log Q + √X log X)`.

Apply the one-modulus bound (`p246v_apchar`) to each `q`, group the characters by their primitive characters
(`p246v_regroup`), and bound `Σ_{q ≤ Q, [q₁, 2d] | q} 1/φ(q) ≤ 3(1 + log Q)²/φ([q₁, 2d])` (from `p246m_invphi` and
`φ(ab) ≥ φ(a)φ(b)`), with `1/φ([a, b]) ≤ (a, b)/(φ(a)φ(b))`.
-/

open LarsenShiftedCarmichael Finset

namespace PaReduction

private lemma norm_psiPrime_le {q : ℕ} (χ : DirichletCharacter ℂ q) {X Y : ℝ} (hY0 : 0 ≤ Y) (hYX : Y ≤ X) :
    ‖psiPrime χ Y‖ ≤ (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n) + X := by
  unfold psiPrime psiChar
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hYX)
  · split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hY0]; exact hYX
    · rw [norm_zero]; linarith

private lemma sup_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) (hX : 0 ≤ X) :
    0 ≤ ⨆ Y : Set.Icc (0 : ℝ) X, ‖psiPrime χ Y‖ := by
  have hb : BddAbove (Set.range fun Y : Set.Icc (0 : ℝ) X => ‖psiPrime χ Y‖) := by
    refine ⟨(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n) + X, ?_⟩
    rintro _ ⟨Y, rfl⟩
    exact norm_psiPrime_le χ Y.2.1 Y.2.2
  exact le_trans (norm_nonneg _) (le_ciSup hb ⟨0, Set.mem_Icc.2 ⟨le_rfl, hX⟩⟩)

/-- The multiples of `L` in `[1, N]` are the `L m`, `1 ≤ m ≤ N/L`. -/
private lemma filter_dvd_eq (N L : ℕ) (hL : 0 < L) :
    (Finset.Icc 1 N).filter (fun q => L ∣ q) = (Finset.Icc 1 (N / L)).image (fun m => L * m) := by
  ext q
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at h1; omega
      · exact h
    · rw [Nat.le_div_iff_mul_le hL, mul_comm]; exact h2
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨Nat.mul_pos hL h1, ?_⟩, dvd_mul_right L m⟩
    rw [Nat.le_div_iff_mul_le hL] at h2
    rw [mul_comm]; exact h2

private lemma card_filter_dvd_le (N L : ℕ) (hL : 0 < L) :
    ((Finset.Icc 1 N).filter (fun q => L ∣ q)).card ≤ N / L := by
  rw [filter_dvd_eq N L hL]
  refine (Finset.card_image_le).trans ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel]

/-- `Σ_{q ≤ N, L | q} 1/φ(q) ≤ 3(1 + log N)²/φ(L)`. -/
private lemma sum_inv_totient_mult (N L : ℕ) (hL : 0 < L) :
    ∑ q ∈ (Finset.Icc 1 N).filter (fun q => L ∣ q), (1 : ℝ) / (Nat.totient q : ℝ) ≤
      (1 / (Nat.totient L : ℝ)) * (3 * (1 + Real.log N) ^ 2) := by
  rw [filter_dvd_eq N L hL, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hL h)]
  have hφL : (0 : ℝ) < Nat.totient L := by exact_mod_cast Nat.totient_pos.2 hL
  calc ∑ m ∈ Finset.Icc 1 (N / L), (1 : ℝ) / (Nat.totient (L * m) : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 (N / L), (1 / (Nat.totient L : ℝ)) * ((1 : ℝ) / (Nat.totient m : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [mem_Icc] at hm
        have hφm : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.2 (by omega)
        have hsup : (Nat.totient L : ℝ) * Nat.totient m ≤ Nat.totient (L * m) := by
          exact_mod_cast Nat.totient_super_multiplicative L m
        rw [div_mul_div_comm, one_mul]
        exact one_div_le_one_div_of_le (by positivity) hsup
    _ = (1 / (Nat.totient L : ℝ)) * ∑ m ∈ Finset.Icc 1 (N / L), (1 : ℝ) / (Nat.totient m : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / (Nat.totient L : ℝ)) * (3 * (1 + Real.log (N / L : ℕ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (LarsenShiftedCarmichael.p246m_invphi (N / L)) (by positivity)
    _ ≤ (1 / (Nat.totient L : ℝ)) * (3 * (1 + Real.log N) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h0 : 0 ≤ Real.log ((N / L : ℕ) : ℝ) := Real.log_natCast_nonneg _
        have hle : Real.log ((N / L : ℕ) : ℝ) ≤ Real.log N := by
          rcases Nat.eq_zero_or_pos (N / L) with h | h
          · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
          · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self N L)
        nlinarith

/-- `1/φ([a, b]) ≤ (a, b)/(φ(a) φ(b))`. -/
private lemma inv_totient_lcm (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (1 : ℝ) / (Nat.totient (Nat.lcm a b) : ℝ) ≤
      (Nat.gcd a b : ℝ) / ((Nat.totient a : ℝ) * (Nat.totient b : ℝ)) := by
  set g := Nat.gcd a b
  set L := Nat.lcm a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hL : 0 < L := Nat.lcm_pos ha hb
  have h1 := Nat.totient_gcd_mul_totient_mul a b
  have h2 : a * b = L * g := by rw [mul_comm L g]; exact (Nat.gcd_mul_lcm a b).symm
  have h3 := (LarsenShiftedCarmichael.p246g_l2_phi_facts).1 L g
  have h4 : Nat.totient g ≤ g := Nat.totient_le g
  have h5 : Nat.totient a * Nat.totient b * g ≤ g * (g * Nat.totient L) := by
    calc Nat.totient a * Nat.totient b * g = Nat.totient g * Nat.totient (a * b) := h1.symm
      _ = Nat.totient g * Nat.totient (L * g) := by rw [h2]
      _ ≤ Nat.totient g * (g * Nat.totient L) := Nat.mul_le_mul_left _ h3
      _ ≤ g * (g * Nat.totient L) := Nat.mul_le_mul_right _ h4
  have h6 : Nat.totient a * Nat.totient b ≤ g * Nat.totient L := by
    have : Nat.totient a * Nat.totient b * g ≤ g * Nat.totient L * g := by
      calc _ ≤ g * (g * Nat.totient L) := h5
        _ = g * Nat.totient L * g := by ring
    exact Nat.le_of_mul_le_mul_right this hg
  have hφa : (0 : ℝ) < Nat.totient a := by exact_mod_cast Nat.totient_pos.2 ha
  have hφb : (0 : ℝ) < Nat.totient b := by exact_mod_cast Nat.totient_pos.2 hb
  have hφL : (0 : ℝ) < Nat.totient L := by exact_mod_cast Nat.totient_pos.2 hL
  rw [div_le_div_iff₀ hφL (by positivity), one_mul]
  have : ((Nat.totient a * Nat.totient b : ℕ) : ℝ) ≤ ((g * Nat.totient L : ℕ) : ℝ) := by exact_mod_cast h6
  push_cast at this
  linarith

end PaReduction

open Classical in
open PaReduction in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_reduction (d : ℕ) (hd : 1 ≤ d) (Q X : ℝ) (hQ : 1 ≤ Q) (hX : 1 ≤ X) :
    ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => 2 * d ∣ q), apError X q ≤
      6 * (1 + Real.log Q) ^ 2 *
          (∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊,
            ((Nat.gcd q₁ (2 * d) : ℝ) / ((Nat.totient q₁ : ℝ) * (Nat.totient (2 * d) : ℝ))) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive),
                ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ X'‖) +
        2 * Q / d * (Real.log Q + Real.sqrt X * Real.log X) := by
  set N := ⌊Q⌋₊ with hN
  set S := (Finset.Icc 1 N).filter (fun q => 2 * d ∣ q) with hS
  set F : (n : ℕ) → DirichletCharacter ℂ n → ℝ :=
    fun n ψ => ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime ψ X'‖ with hFdef
  have hX0 : 0 ≤ X := by linarith
  have hF : ∀ n ψ, 0 ≤ F n ψ := fun n ψ => sup_nonneg ψ X hX0
  have hQ0 : 0 < Q := by linarith
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hQ)
  have hNQ : (N : ℝ) ≤ Q := Nat.floor_le hQ0.le
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hSmem : ∀ q ∈ S, 1 ≤ q ∧ q ≤ N := by
    intro q hq; rw [hS, mem_filter, mem_Icc] at hq; exact hq.1
  set W : ℕ → ℝ := fun q₁ =>
    (Nat.gcd q₁ (2 * d) : ℝ) / ((Nat.totient q₁ : ℝ) * (Nat.totient (2 * d) : ℝ)) with hW
  set G : ℕ → ℝ := fun q₁ =>
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive), F q₁ χ with hG
  -- Step 1: one modulus at a time
  have step1 : ∑ q ∈ S, apError X q ≤
      2 * ∑ q ∈ S, (1 / (Nat.totient q : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter +
        ∑ q ∈ S, (4 * Real.log q + 4 * (Real.sqrt X * Real.log X)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    have h := LarsenShiftedCarmichael.p246v_apchar q (hSmem q hq).1 X hX
    simp only [hFdef]
    linarith
  -- Step 2: group by primitive characters
  have step2 := LarsenShiftedCarmichael.p246v_regroup S N hSmem F hF
  -- Step 3: the sums of `1/φ(q)`
  have step3 : ∀ q₁ ∈ Finset.Icc 1 N, ∑ q ∈ S.filter (fun q => q₁ ∣ q), (1 / (Nat.totient q : ℝ)) ≤
      3 * (1 + Real.log Q) ^ 2 * W q₁ := by
    intro q₁ hq₁
    rw [mem_Icc] at hq₁
    have hd2 : 0 < 2 * d := by omega
    have hLpos : 0 < Nat.lcm q₁ (2 * d) := Nat.lcm_pos (by omega) hd2
    have hfilt : S.filter (fun q => q₁ ∣ q) = (Finset.Icc 1 N).filter (fun q => Nat.lcm q₁ (2 * d) ∣ q) := by
      rw [hS, Finset.filter_filter]
      refine Finset.filter_congr fun q _ => ?_
      rw [Nat.lcm_dvd_iff]; tauto
    rw [hfilt]
    refine (sum_inv_totient_mult N _ hLpos).trans ?_
    have hlcm := inv_totient_lcm q₁ (2 * d) (by omega) hd2
    have hlogN : Real.log N ≤ Real.log Q := Real.log_le_log (by exact_mod_cast hN1) hNQ
    have hlogN0 : 0 ≤ Real.log N := Real.log_natCast_nonneg _
    have hsq : (1 + Real.log N) ^ 2 ≤ (1 + Real.log Q) ^ 2 := by nlinarith
    have hWnn : 0 ≤ W q₁ := by rw [hW]; positivity
    have hL0 : 0 ≤ (1 : ℝ) / (Nat.totient (Nat.lcm q₁ (2 * d)) : ℝ) := by positivity
    calc 1 / (Nat.totient (Nat.lcm q₁ (2 * d)) : ℝ) * (3 * (1 + Real.log N) ^ 2)
        ≤ W q₁ * (3 * (1 + Real.log Q) ^ 2) := by
          refine mul_le_mul hlcm ?_ (by positivity) hWnn
          nlinarith
      _ = 3 * (1 + Real.log Q) ^ 2 * W q₁ := by ring
  have main : ∑ q ∈ S, (1 / (Nat.totient q : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter ≤
      3 * (1 + Real.log Q) ^ 2 * ∑ q₁ ∈ Finset.Icc 1 N, W q₁ * G q₁ := by
    refine step2.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q₁ hq₁ => ?_
    have hGnn : 0 ≤ G q₁ := Finset.sum_nonneg fun χ _ => hF _ _
    have := step3 q₁ hq₁
    calc G q₁ * ∑ q ∈ S.filter (fun q => q₁ ∣ q), (1 / (Nat.totient q : ℝ))
        ≤ G q₁ * (3 * (1 + Real.log Q) ^ 2 * W q₁) := mul_le_mul_of_nonneg_left this hGnn
      _ = 3 * (1 + Real.log Q) ^ 2 * (W q₁ * G q₁) := by ring
  -- Step 4: the error terms
  have herr : ∑ q ∈ S, (4 * Real.log q + 4 * (Real.sqrt X * Real.log X)) ≤
      2 * Q / d * (Real.log Q + Real.sqrt X * Real.log X) := by
    have hterm : ∀ q ∈ S, 4 * Real.log q + 4 * (Real.sqrt X * Real.log X) ≤
        4 * (Real.log Q + Real.sqrt X * Real.log X) := by
      intro q hq
      have h := hSmem q hq
      have : Real.log q ≤ Real.log Q :=
        Real.log_le_log (by exact_mod_cast h.1) ((Nat.cast_le.2 h.2).trans hNQ)
      linarith
    have hcard : (S.card : ℝ) ≤ Q / (2 * d) := by
      have h1 := card_filter_dvd_le N (2 * d) (by omega)
      rw [← hS] at h1
      have h2 : ((N / (2 * d) : ℕ) : ℝ) ≤ (N : ℝ) / ((2 * d : ℕ) : ℝ) := Nat.cast_div_le
      have h3 : (N : ℝ) / ((2 * d : ℕ) : ℝ) ≤ Q / (2 * d) := by
        push_cast
        exact div_le_div_of_nonneg_right hNQ (by positivity)
      calc (S.card : ℝ) ≤ ((N / (2 * d) : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ _ := h2.trans h3
    have hnn : 0 ≤ Real.log Q + Real.sqrt X * Real.log X := by positivity
    calc ∑ q ∈ S, (4 * Real.log q + 4 * (Real.sqrt X * Real.log X))
        ≤ ∑ _q ∈ S, 4 * (Real.log Q + Real.sqrt X * Real.log X) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (4 * (Real.log Q + Real.sqrt X * Real.log X)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q / (2 * d) * (4 * (Real.log Q + Real.sqrt X * Real.log X)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * Q / d * (Real.log Q + Real.sqrt X * Real.log X) := by
          have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          field_simp
          ring
  -- assemble
  have hfinal : 6 * (1 + Real.log Q) ^ 2 * ∑ q₁ ∈ Finset.Icc 1 N, W q₁ * G q₁ =
      6 * (1 + Real.log Q) ^ 2 *
          (∑ q₁ ∈ Finset.Icc 1 N,
            ((Nat.gcd q₁ (2 * d) : ℝ) / ((Nat.totient q₁ : ℝ) * (Nat.totient (2 * d) : ℝ))) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive),
                ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ X'‖) := rfl
  rw [← hfinal]
  calc ∑ q ∈ S, apError X q
      ≤ 2 * ∑ q ∈ S, (1 / (Nat.totient q : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter +
        ∑ q ∈ S, (4 * Real.log q + 4 * (Real.sqrt X * Real.log X)) := step1
    _ ≤ 2 * (3 * (1 + Real.log Q) ^ 2 * ∑ q₁ ∈ Finset.Icc 1 N, W q₁ * G q₁) +
        2 * Q / d * (Real.log Q + Real.sqrt X * Real.log X) := by
        have := main
        linarith
    _ = 6 * (1 + Real.log Q) ^ 2 * ∑ q₁ ∈ Finset.Icc 1 N, W q₁ * G q₁ +
        2 * Q / d * (Real.log Q + Real.sqrt X * Real.log X) := by ring
