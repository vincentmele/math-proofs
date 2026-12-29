/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210n_root_single`, Prove2Me theorem c8a6b7f5-9ae5-54aa-a33f-be7c450fea3f
  https://prove2.me/theorems/c8a6b7f5-9ae5-54aa-a33f-be7c450fea3f
Submission c3a239ed-4218-469f-8c5e-18bfc3771ea4 by vincentmele,
  submitted 2026-12-24 17:33 UTC, accepted 2026-12-24 17:34 UTC.
Statement by vincentmele, published 2026-12-24 17:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210n_root_single`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_p210n_subset_count
import Theorems.Thm_HigherCarmichael_p210n_root_pool
open Real Filter
open scoped Topology

namespace HigherCarmichael

private theorem p210n_root_arith (f : ℕ → ℕ) (r c p₀ : ℕ) (B : Finset ℕ) (hp₀ : p₀.Prime)
    (hp₀B : p₀ ∉ B)
    (hB : ∀ q ∈ B, q.Prime ∧ f q ∣ f p₀ ∧ p₀ ≡ q [MOD f q] ∧ q % r = c) (hp₀r : p₀ % r = c)
    (hne : B.Nonempty) (hprod : ∏ q ∈ B, q ≡ 1 [MOD f p₀]) :
    Squarefree (p₀ * ∏ q ∈ B, q) ∧ 1 < p₀ * ∏ q ∈ B, q ∧ ¬ (p₀ * ∏ q ∈ B, q).Prime ∧
      (∀ q ∈ (p₀ * ∏ q ∈ B, q).primeFactors, f q ∣ p₀ * ∏ q ∈ B, q - q ∧ q % r = c) ∧
      (p₀ * ∏ q ∈ B, q).primeFactors = insert p₀ B := by
  have hn : p₀ * ∏ q ∈ B, q = ∏ q ∈ insert p₀ B, q := by rw [Finset.prod_insert hp₀B]
  have hpr : ∀ q ∈ insert p₀ B, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hp₀
    · exact (hB q hq).1
  have hpf : (p₀ * ∏ q ∈ B, q).primeFactors = insert p₀ B := by
    rw [hn]; exact Nat.primeFactors_prod hpr
  have hsq : Squarefree (p₀ * ∏ q ∈ B, q) := by
    rw [hn]
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun a ha b hb hab => ?_)
      (fun q hq => (hpr q hq).squarefree)
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hpr a ha) (hpr b hb)).2 hab
  obtain ⟨q1, hq1⟩ := hne
  have hq1p := (hB q1 hq1).1
  have hprodpos : 2 ≤ ∏ q ∈ B, q := by
    have h1 : q1 ∣ ∏ q ∈ B, q := Finset.dvd_prod_of_mem _ hq1
    have h2 : 0 < ∏ q ∈ B, q := Finset.prod_pos (fun q hq => (hB q hq).1.pos)
    exact le_trans hq1p.two_le (Nat.le_of_dvd h2 h1)
  have h2le := hp₀.two_le
  refine ⟨hsq, by nlinarith, ?_, ?_, hpf⟩
  · exact Nat.not_prime_mul (by omega) (by omega)
  · intro q hq
    rw [hpf] at hq
    rcases Finset.mem_insert.1 hq with rfl | hqB
    · refine ⟨?_, hp₀r⟩
      have h1 : f q ∣ ∏ q ∈ B, q - 1 := (Nat.modEq_iff_dvd' (by omega)).1 hprod.symm
      rw [← Nat.mul_sub_one]
      exact Dvd.dvd.mul_left h1 _
    · refine ⟨?_, (hB q hqB).2.2.2⟩
      have h1 : p₀ * ∏ q ∈ B, q ≡ p₀ * 1 [MOD f p₀] := Nat.ModEq.mul_left p₀ hprod
      rw [mul_one] at h1
      have h2 : p₀ * ∏ q ∈ B, q ≡ p₀ [MOD f q] := Nat.ModEq.of_dvd (hB q hqB).2.1 h1
      have h3 : p₀ * ∏ q ∈ B, q ≡ q [MOD f q] := h2.trans (hB q hqB).2.2.1
      have hle : q ≤ p₀ * ∏ q ∈ B, q := by
        have h4 : q ∣ p₀ * ∏ q ∈ B, q :=
          Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hqB) _
        exact Nat.le_of_dvd (by nlinarith) h4
      exact (Nat.modEq_iff_dvd' hle).1 h3.symm

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_p210n_root_single (hGRH : ABCarmichael.GRHStatement)
    (f : ℕ → ℕ) (C : ℕ → Prop) (r c : ℕ)
    (hf0 : ∀ p, 3 ≤ p → 2 ≤ f p) (hfle : ∀ p, f p ≤ 2 * p ^ 4)
    (hfcop : ∀ p, 1 ≤ p → Nat.Coprime p (f p))
    (hfmod : ∀ a b, 1 ≤ b → a ≡ b [MOD f b] → f b ∣ f a)
    (hrc : ∀ p, C p → r ∣ f p ∧ p % r = c)
    (hcompat : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ P₀ : Finset ℕ,
      (∀ p ∈ P₀, p.Prime ∧ (p : ℝ) ≤ x ∧ C p) → ∃ P₁ : Finset ℕ, P₁ ⊆ P₀ ∧
        x ^ (-ε) * (P₀.card : ℝ) ≤ (P₁.card : ℝ) ∧ ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD f p])
    (σ β ε : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (h1 : σ + β + 3 * ε < 1 / 2) (h2 : σ + 3 * β + 12 * ε < 1)
    (hS : SmoothSupply C f σ β) :
    ∀ᶠ x : ℝ in atTop, ∃ m : ℕ, x ^ (σ + 2 * (β + 3 * ε) + 2 * ε) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ x ^ (σ + 2 * (β + 3 * ε) + 2 * ε) + 1 ∧
      ∃ F : Finset ℕ, (∀ n ∈ F, Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
          (∀ q ∈ n.primeFactors, f q ∣ n - q ∧ q % r = c) ∧ (n : ℝ) ≤ x ^ ((1 + 2 * ε) * m)) ∧
        x ^ ((1 - σ - 3 * (β + 3 * ε) - 5 * ε) * m) ≤ (F.card : ℝ) := by
  obtain ⟨K, hK⟩ := p210n_root_pool hGRH f C r c hf0 hfle hfcop hfmod hrc hcompat σ β ε hσ hβ hε
    h1 hS
  have hSC := p210n_subset_count hGRH σ (β + 3 * ε) ε K hσ (by linarith) hε (by linarith)
    (by linarith) (by linarith)
  have eA : ∀ᶠ x : ℝ in atTop, (|K| + 1) / ε ≤ x ^ (2 * ε) :=
    (tendsto_rpow_atTop (by positivity : 0 < 2 * ε)).eventually_ge_atTop _
  filter_upwards [hK, hSC, eA, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℝ)] with x hKx hSCx hAx hl hx2
  obtain ⟨P, p₀, hp₀, hxp₀, hlogp₀, hM2, hlogM, hPc, hp₀r, hPel⟩ := hKx
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨m, hm1, hm2, F, hF, hFc⟩ := hSCx (f p₀) hM2 hlogM P
    (fun p hp => ⟨(hPel p hp).1, (hPel p hp).2.1, (hPel p hp).2.2.1, (hPel p hp).2.2.2.1⟩) hPc
  have hxa1 : 1 ≤ x ^ (σ + 2 * (β + 3 * ε) + 2 * ε) :=
    Real.one_le_rpow hx1 (by linarith)
  have hmpos : (0 : ℝ) < m := by linarith
  have hKm : (|K| + 1) * x ^ σ ≤ ε * m := by
    have hxs : 0 < x ^ σ := by positivity
    have h5 : x ^ σ * ((|K| + 1) / ε) ≤ x ^ σ * x ^ (2 * ε) := mul_le_mul_of_nonneg_left hAx hxs.le
    have h6 : x ^ σ * x ^ (2 * ε) ≤ m := by
      rw [← Real.rpow_add hxpos]
      exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hm1
    have h7 : x ^ σ * ((|K| + 1) / ε) ≤ m := h5.trans h6
    have h8 : ε * (x ^ σ * ((|K| + 1) / ε)) = (|K| + 1) * x ^ σ := by field_simp
    rw [← h8]
    exact mul_le_mul_of_nonneg_left h7 hε.le
  have hp₀le : (p₀ : ℝ) ≤ x ^ (ε * m) := by
    have hp0pos : (0 : ℝ) < p₀ := by linarith
    rw [Real.rpow_def_of_pos hxpos]
    calc (p₀ : ℝ) = Real.exp (Real.log p₀) := (Real.exp_log hp0pos).symm
      _ ≤ Real.exp (Real.log x * (ε * m)) := by
          apply Real.exp_le_exp.2
          refine hlogp₀.trans ?_
          have : K * x ^ σ ≤ (|K| + 1) * x ^ σ :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (by positivity)
          have h9 : ε * (m : ℝ) * 1 ≤ ε * m * Real.log x :=
            mul_le_mul_of_nonneg_left hl (by positivity)
          nlinarith
  have hBel : ∀ B ∈ F, B ⊆ P ∧ ∏ p ∈ B, p ≡ 1 [MOD f p₀] ∧ (1 - ε) * m ≤ (B.card : ℝ) ∧
      (B.card : ℝ) ≤ (1 + ε) * m := hF
  have hp₀notin : ∀ B ∈ F, p₀ ∉ B := by
    intro B hB hin
    have := (hPel p₀ ((hBel B hB).1 hin)).2.2.1
    linarith
  have harith : ∀ B ∈ F, Squarefree (p₀ * ∏ q ∈ B, q) ∧ 1 < p₀ * ∏ q ∈ B, q ∧
      ¬ (p₀ * ∏ q ∈ B, q).Prime ∧
      (∀ q ∈ (p₀ * ∏ q ∈ B, q).primeFactors, f q ∣ p₀ * ∏ q ∈ B, q - q ∧ q % r = c) ∧
      (p₀ * ∏ q ∈ B, q).primeFactors = insert p₀ B := by
    intro B hB
    obtain ⟨hBP, hprod, hlow, hhigh⟩ := hBel B hB
    refine p210n_root_arith f r c p₀ B hp₀ (hp₀notin B hB)
      (fun q hq => ⟨(hPel q (hBP hq)).1, (hPel q (hBP hq)).2.2.2.2.1, (hPel q (hBP hq)).2.2.2.2.2.1,
        (hPel q (hBP hq)).2.2.2.2.2.2⟩) hp₀r ?_ hprod
    rw [← Finset.card_pos]
    have : (0 : ℝ) < B.card := by
      have : (1 / 2 : ℝ) * m ≤ (1 - ε) * m := by nlinarith
      linarith
    exact_mod_cast this
  have hinj : Set.InjOn (fun B : Finset ℕ => p₀ * ∏ q ∈ B, q) (F : Set (Finset ℕ)) := by
    intro B₁ h₁ B₂ h₂ he
    have e1 := (harith B₁ h₁).2.2.2.2
    have e2 := (harith B₂ h₂).2.2.2.2
    have : insert p₀ B₁ = insert p₀ B₂ := by rw [← e1, ← e2]; simp only [] at he; rw [he]
    have h3 := congrArg (fun s => Finset.erase s p₀) this
    simpa [Finset.erase_insert (hp₀notin B₁ h₁), Finset.erase_insert (hp₀notin B₂ h₂)] using h3
  refine ⟨m, hm1, hm2, F.image (fun B => p₀ * ∏ q ∈ B, q), ?_, ?_⟩
  · intro n hn
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨h1', h2', h3', h4', _⟩ := harith B hB
    refine ⟨h1', h2', h3', h4', ?_⟩
    obtain ⟨hBP, _, _, hhigh⟩ := hBel B hB
    have hprodle : ((∏ q ∈ B, q : ℕ) : ℝ) ≤ x ^ (B.card : ℝ) := by
      rw [Real.rpow_natCast, Nat.cast_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => (hPel q (hBP hq)).2.2.1)
    have hle2 : x ^ (B.card : ℝ) ≤ x ^ ((1 + ε) * m) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hhigh
    rw [Nat.cast_mul]
    refine le_trans (mul_le_mul hp₀le (hprodle.trans hle2) (by positivity) (by positivity))
      (le_of_eq ?_)
    rw [← Real.rpow_add hxpos]; congr 1; ring
  · rw [Finset.card_image_of_injOn hinj]
    exact hFc
