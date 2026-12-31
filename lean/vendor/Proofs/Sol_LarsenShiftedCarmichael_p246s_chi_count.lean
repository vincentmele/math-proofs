/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246s_chi_count`, Prove2Me theorem 0c036d9f-4155-535f-a701-90f1bc414d0b
  https://prove2.me/theorems/0c036d9f-4155-535f-a701-90f1bc414d0b
Submission dee13681-950e-4351-be41-6b6d61fbfcef by vincentmele,
  submitted 2026-12-29 23:24 UTC, accepted 2026-12-29 23:25 UTC.
Statement by vincentmele, published 2026-12-29 23:13 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:25 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_chi_count`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246s_jacobi_sum
import Theorems.Thm_LarsenShiftedCarmichael_p246s_class_count

open LarsenShiftedCarmichael

namespace S6Chi

private lemma cop_mod (m n : ℕ) : Nat.Coprime (m % n) n ↔ Nat.Coprime m n := by
  unfold Nat.Coprime; rw [← Nat.gcd_rec n m, Nat.gcd_comm]

private lemma odd_of_coprime_even {a W : ℕ} (hW2 : 2 ∣ W) (ha : Nat.Coprime a W) : Odd a :=
  Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right hW2 ha)

private lemma jac_mod (v : ℤ) (W : ℕ) (h4 : 4 * v.natAbs ∣ W) (hW2 : 2 ∣ W) (k : ℕ) (hk : Odd k) :
    jacobiSym v (k % W) = jacobiSym v k := by
  have hodd : Odd (k % W) := by
    rw [Nat.odd_iff, Nat.mod_mod_of_dvd k hW2]; exact Nat.odd_iff.mp hk
  rw [jacobiSym.mod_right v hodd, jacobiSym.mod_right v hk, Nat.mod_mod_of_dvd k h4]

end S6Chi

open S6Chi in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_chi_count (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime ∧ Nat.Coprime k W then (jacobiSym v k : ℝ) else 0)| ≤
        C * t / Real.log t ^ 2 := by
  classical
  have h4 : 4 * v.natAbs ∣ W := by
    have h : (4 * v : ℤ) ∣ (W : ℤ) := (Dvd.intro 2 (by ring)).trans hWv
    have h' := Int.natAbs_dvd_natAbs.mpr h
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h'
  have hW2 : 2 ∣ W := (Dvd.intro (2 * v.natAbs) (by ring)).trans h4
  obtain ⟨C₀, hC₀⟩ := p246s_class_count W hW
  have hzero := p246s_jacobi_sum v hv hv1 W hW hWv
  set U := (Finset.range W).filter (fun a => Nat.Coprime a W) with hU
  refine ⟨(U.card : ℝ) * |C₀|, ?_⟩
  intro t ht
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  set s := (Finset.Icc 0 ⌊t⌋₊).filter (fun k => k.Prime ∧ Nat.Coprime k W) with hs
  set Li : ℝ := (∫ u in (2 : ℝ)..t, 1 / Real.log u) with hLi
  set N : ℕ → ℝ := fun a => ((((Finset.range (⌊t⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ p ≡ a [MOD W])).card : ℕ) : ℝ) with hN
  -- regroup by classes
  have h1 : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime ∧ Nat.Coprime k W then (jacobiSym v k : ℝ) else 0) =
      ∑ k ∈ s, (jacobiSym v k : ℝ) := by
    rw [hs, Finset.sum_filter]
  have hmaps : ∀ k ∈ s, k % W ∈ U := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    simp only [hU, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hW, (cop_mod k W).mpr hk'.2⟩
  have h2 : ∑ k ∈ s, (jacobiSym v k : ℝ) =
      ∑ a ∈ U, ∑ k ∈ s.filter (fun k => k % W = a), (jacobiSym v k : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have h3 : ∀ a ∈ U, ∑ k ∈ s.filter (fun k => k % W = a), (jacobiSym v k : ℝ) =
      (jacobiSym v a : ℝ) * N a := by
    intro a ha
    obtain ⟨haW, hac⟩ : a < W ∧ Nat.Coprime a W := by
      simpa [hU, Finset.mem_filter, Finset.mem_range] using ha
    have hterm : ∀ k ∈ s.filter (fun k => k % W = a), (jacobiSym v k : ℝ) = (jacobiSym v a : ℝ) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
      have hkc := (Finset.mem_filter.mp hk1).2.2
      have hkodd := odd_of_coprime_even hW2 hkc
      rw [← hk2, jac_mod v W h4 hW2 k hkodd]
    have hfil : s.filter (fun k => k % W = a) =
        (Finset.range (⌊t⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ a [MOD W]) := by
      ext k
      simp only [hs, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨⟨_, hk⟩, hkp, _⟩, hka⟩
        refine ⟨by omega, hkp, ?_⟩
        show k % W = a % W
        rw [hka, Nat.mod_eq_of_lt haW]
      · rintro ⟨hk, hkp, hka⟩
        have hka' : k % W = a := by
          have : k % W = a % W := hka
          rw [this, Nat.mod_eq_of_lt haW]
        refine ⟨⟨⟨Nat.zero_le _, by omega⟩, hkp, ?_⟩, hka'⟩
        rw [← cop_mod, hka']; exact hac
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm, hfil]
  have hsum0 : ∑ a ∈ U, (jacobiSym v a : ℝ) = 0 := by
    have : ((∑ a ∈ U, jacobiSym v a : ℤ) : ℝ) = 0 := by rw [hzero]; simp
    push_cast at this; exact this
  have h5 : ∑ a ∈ U, (jacobiSym v a : ℝ) * N a =
      ∑ a ∈ U, (jacobiSym v a : ℝ) * (N a - Li / (Nat.totient W : ℝ)) := by
    have : ∑ a ∈ U, (jacobiSym v a : ℝ) * (N a - Li / (Nat.totient W : ℝ)) =
        ∑ a ∈ U, (jacobiSym v a : ℝ) * N a -
          (∑ a ∈ U, (jacobiSym v a : ℝ)) * (Li / (Nat.totient W : ℝ)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [this, hsum0]; ring
  rw [h1, h2, Finset.sum_congr rfl h3, h5]
  have hbd : ∀ a ∈ U, |(jacobiSym v a : ℝ) * (N a - Li / (Nat.totient W : ℝ))| ≤
      |C₀| * t / Real.log t ^ 2 := by
    intro a ha
    obtain ⟨_, hac⟩ : a < W ∧ Nat.Coprime a W := by
      simpa [hU, Finset.mem_filter, Finset.mem_range] using ha
    have hJ : |(jacobiSym v a : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy v a with h | h | h <;> rw [h] <;> norm_num
    rw [abs_mul]
    calc |(jacobiSym v a : ℝ)| * |N a - Li / (Nat.totient W : ℝ)|
        ≤ 1 * |N a - Li / (Nat.totient W : ℝ)| :=
          mul_le_mul_of_nonneg_right hJ (abs_nonneg _)
      _ ≤ C₀ * t / Real.log t ^ 2 := by rw [one_mul]; exact hC₀ a hac t ht
      _ ≤ |C₀| * t / Real.log t ^ 2 := by
          rw [mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  calc |∑ a ∈ U, (jacobiSym v a : ℝ) * (N a - Li / (Nat.totient W : ℝ))|
      ≤ ∑ a ∈ U, |(jacobiSym v a : ℝ) * (N a - Li / (Nat.totient W : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ U, |C₀| * t / Real.log t ^ 2 := Finset.sum_le_sum hbd
    _ = (U.card : ℝ) * |C₀| * t / Real.log t ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
