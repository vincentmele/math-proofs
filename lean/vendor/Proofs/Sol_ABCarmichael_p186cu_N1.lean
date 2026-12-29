/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cu_N1`, Prove2Me theorem 67622fbc-47d2-5619-893b-84d6f7680522
  https://prove2.me/theorems/67622fbc-47d2-5619-893b-84d6f7680522
Submission fe2204dc-db45-4b49-b444-03da78e9a349 by vincentmele,
  submitted 2026-12-23 07:17 UTC, accepted 2026-12-23 07:19 UTC.
Statement by vincentmele, published 2026-12-23 07:13 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:19 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cu_N1`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_p186cu_est
import Theorems.Thm_ABCarmichael_p186cu_Hbad
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186cu_swap (c : ℕ) (a r : ℤ) (k₁ : ℕ) (I P : Finset ℕ) :
    ∑ p ∈ P, (((I.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) =
      ∑ m ∈ I, (((P.filter (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) := by
  simp_rw [Finset.card_filter]
  push_cast
  exact Finset.sum_comm


private lemma p186cu_swap2 (c : ℕ) (a : ℤ) (I P : Finset ℕ) (B : ℕ → Prop) [DecidablePred B] :
    ∑ p ∈ P, (((I.filter (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧ B m)).card : ℕ) : ℝ) =
      ∑ m ∈ I.filter B, (((P.filter (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) := by
  classical
  simp_rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hB : B m
  · simp [hB]
  · simp [hB]


private theorem p186cu_N1_aux (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) (C : ℝ)
    (hBV : ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η / 2)⌉₊).filter
          (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η / 2)),
        |(((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v q [MOD q])).card : ℝ) -
          (∫ t in (2 : ℝ)..Y, 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
        C * (Y * Real.log Y ^ (-2 : ℝ)))
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁))
    (β : ℝ) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧ ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ)).card : ℝ) ≤
        (Real.log ((1 / 2 - η) / β) + δ) *
          (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ)) := by
  classical
  obtain ⟨κ, hκ, hI, hbad⟩ := p186cu_Hbad c hc a ha hca k₁ hk₁ r hr η hη hη2 M hM β hβ0 hβη
  set A : ℝ := κ * Real.log 2 with hA
  have hApos : 0 < A := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); rw [hA]; positivity
  set L : ℝ := Real.log ((1 / 2 - η) / β) with hL
  have hLpos : 0 < L := by
    rw [hL]
    apply Real.log_pos
    rw [lt_div_iff₀ hβ0]; linarith
  set δ₂ : ℝ := δ * A / (4 * (L + δ)) with hδ₂
  have hδ₂pos : 0 < δ₂ := by positivity
  set K : ℝ := (k₁.divisors.card : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hX : 0 < 12 * (1 + L + δ) * K * |C| / (δ * A) + 1 := by positivity
  filter_upwards [p186cu_est c hc a ha hca k₁ hk₁ r hr η hη hη2 C hBV M hM,
    hI δ₂ hδ₂pos, hbad (δ / 4) (by linarith),
    eventually_ge_atTop (Real.exp (12 * (1 + L + δ) * K * |C| / (δ * A)))]
    with x ⟨hx2, hPi, hlow, hup⟩ hIx hbx hxe
  have hxpos : 0 < x := by linarith only [hx2]
  have hlx : 0 < Real.log x := Real.log_pos (by linarith only [hx2])
  have hlxL : 12 * (1 + L + δ) * K * |C| / (δ * A) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hxpos).mpr hxe
  set I : Finset ℕ := Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊ with hIdef
  set P : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]) with hP
  set Pi : ℝ := (∫ t in (2 : ℝ)..(2 * x), 1 / Real.log t) - (∫ t in (2 : ℝ)..x, 1 / Real.log t) with hPidef
  have hPipos : 0 ≤ Pi := le_trans (by positivity) hPi
  rw [p186cu_swap2 c a I P (fun m => ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ), p186cu_swap c a r k₁ I P]
  have hN1 := hup (I.filter (fun m : ℕ => ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ)) (Finset.filter_subset _ _)
  set E : ℝ := 3 * K * |C| * (x / Real.log x ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hHI := (abs_le.mp hIx).1
  -- E (1 + L + δ) ≤ Pi * δ * A / 2
  have hEPi : E * (1 + L + δ) ≤ Pi * (δ * A / 2) := by
    have h1 : 12 * (1 + L + δ) * K * |C| ≤ Real.log x * (δ * A) := by
      have := (div_le_iff₀ (by positivity : 0 < δ * A)).mp hlxL
      linarith only [this]
    have h2 : E * (1 + L + δ) = 3 * K * |C| * (1 + L + δ) * (x / Real.log x ^ 2) := by rw [hE]; ring
    rw [h2]
    have h3 : x / (2 * Real.log x) * (δ * A / 2) ≤ Pi * (δ * A / 2) :=
      mul_le_mul_of_nonneg_right hPi (by positivity)
    refine le_trans ?_ h3
    have h4 : 3 * K * |C| * (1 + L + δ) * (x / Real.log x ^ 2) =
        (3 * K * |C| * (1 + L + δ) * x) / (Real.log x ^ 2) := by ring
    have h5 : x / (2 * Real.log x) * (δ * A / 2) = (x * (δ * A)) / (4 * Real.log x) := by
      field_simp; ring
    rw [h4, h5, div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : 12 * (1 + L + δ) * K * |C| * x ≤ Real.log x * (δ * A) * x :=
      mul_le_mul_of_nonneg_right h1 hxpos.le
    nlinarith only [h6, hlx]
  have hbx' : ∑ m ∈ I.filter (fun m : ℕ => ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ), hWeight c a k₁ r m ≤
      (L + δ / 4) * A := hbx
  have hLd : 0 < L + δ := by linarith only [hLpos, hδ]
  -- N1 ≤ Pi * (L + δ/4) * A + E
  have h1 : ∑ m ∈ I.filter (fun m : ℕ => ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ),
        (((P.filter (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) ≤
      Pi * ((L + δ / 4) * A) + E := by
    have := mul_le_mul_of_nonneg_left hbx' hPipos
    linarith only [hN1, this]
  have h2 : (L + δ) * (Pi * (A - δ₂) - E) ≤ (L + δ) *
      ∑ m ∈ I, (((P.filter (fun p : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℕ) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hLd.le
    have h3 : Pi * (A - δ₂) ≤ Pi * ∑ m ∈ I, hWeight c a k₁ r m :=
      mul_le_mul_of_nonneg_left (by linarith only [hHI]) hPipos
    linarith only [hlow, h3]
  have h4 : Pi * ((L + δ / 4) * A) + E ≤ (L + δ) * (Pi * (A - δ₂) - E) := by
    have e1 : (L + δ) * δ₂ = δ * A / 4 := by
      rw [hδ₂]; field_simp
    have e2 : (L + δ) * (Pi * (A - δ₂) - E) = Pi * ((L + δ) * A) - Pi * ((L + δ) * δ₂) - (L + δ) * E := by ring
    rw [e2, e1]
    nlinarith only [hEPi, hPipos, hApos, hδ]
  linarith only [h1, h2, h4]

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cu_N1 (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2) (C : ℝ)
    (hBV : ∀ Y : ℝ, 2 ≤ Y → ∀ v : ℕ → ℕ, (∀ q, Nat.Coprime (v q) q) →
      ∑ q ∈ (Finset.range ⌈Y ^ (1 / 2 - η / 2)⌉₊).filter
          (fun q : ℕ => 1 ≤ q ∧ (q : ℝ) < Y ^ (1 / 2 - η / 2)),
        |(((Finset.range (⌊Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ v q [MOD q])).card : ℝ) -
          (∫ t in (2 : ℝ)..Y, 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
        C * (Y * Real.log Y ^ (-2 : ℝ)))
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁))
    (β : ℝ) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a ∧ ∃ ℓ ∈ m.primeFactors, x ^ β < ℓ)).card : ℝ) ≤
        (Real.log ((1 / 2 - η) / β) + δ) *
          (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ r [ZMOD k₁]),
          (((Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊).filter
            (fun m : ℕ => (m : ℤ) ∣ (c : ℤ) * p - a)).card : ℝ)) :=
  p186cu_N1_aux c hc a ha hca k₁ hk₁ r hr η hη hη2 C hBV M hM β hβ0 hβη δ hδ
