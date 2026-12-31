/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_qsplit`, Prove2Me theorem a152de43-3d48-5578-92e5-d920012b0061
  https://prove2.me/theorems/a152de43-3d48-5578-92e5-d920012b0061
Submission ef31f058-e000-429b-a710-e737e8be3c41 by vincentmele,
  submitted 2026-12-30 01:12 UTC, accepted 2026-12-30 01:14 UTC.
Statement by vincentmele, published 2026-12-30 00:56 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:14 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_qsplit`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246r_split
import Theorems.Thm_LarsenShiftedCarmichael_p246r_step4
import Theorems.Thm_LarsenShiftedCarmichael_p246r_count

/-!
# Steps 3–4 of Proposition 7.6: the split `𝒬₁, 𝒬₂` and the variance form (7^V)

Index the far families of `𝒬` by `(T, χ, j)` (`T ⊆ 𝒬` nonempty, `|T| ≤ R`, `χ` primitive modulo `∏_T q`,
`j < N_net`). `p246r_split` gives `𝒬₁, 𝒬₂` meeting every family in more than a `2^{-ℓ-1}` share, and then the
hypothesis of `p246r_step4` holds with `V₀ = X₁/2^{ℓ+1}`, in both directions.
-/

namespace LarsenShiftedCarmichael

open Finset

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_qsplit (y R X₁ : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ y)
    (ℓ m Nn : ℕ) (hℓ : 1 ≤ ℓ) (hA : ∀ q ∈ Q, ((q - 1) / 2).primeFactors.card = ℓ)
    (hm : ∀ g, (Q.filter fun q => g ∈ ((q - 1) / 2).primeFactors).card ≤ m) (hNn : 1 ≤ Nn)
    (Hfar : ∀ T ⊆ Q, T.Nonempty → (T.card : ℝ) ≤ R →
      ∀ χ₁ : DirichletCharacter ℂ (∏ q ∈ T, q), χ₁.IsPrimitive → ∀ j : ℕ, j < Nn →
        ∃ (η : ℝ) (F : Finset ℕ), 2 / (Nn : ℝ) ≤ η ∧ F ⊆ Q ∧
          (∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ₁ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) -
            j / (Nn : ℝ))) ∧
          X₁ ≤ (F.card : ℝ) ∧ X₁ ≤ η ^ 2 * (F.card : ℝ))
    (hQX : X₁ ≤ (Q.card : ℝ))
    (hsum : 2 * (((Q.card : ℝ) + 1) ^ ⌊R⌋₊ * y ^ ⌊R⌋₊ * Nn + 1) *
      Real.exp (-(X₁ / 2 ^ ℓ) / (8 * ℓ * m)) < 1) :
    ∃ Q₁ Q₂ : Finset ℕ, Q₁ ⊆ Q ∧ Q₂ ⊆ Q ∧ Disjoint Q₁ Q₂ ∧
      (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Disjoint ((q₁ - 1) / 2).primeFactors ((q₂ - 1) / 2).primeFactors) ∧
      (Q.card : ℝ) / 2 ^ ℓ / 2 < Q₁.card ∧ (Q.card : ℝ) / 2 ^ ℓ / 2 < Q₂.card ∧
      (∀ S ⊆ Q₁, (S.card : ℝ) ≤ R → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        X₁ / 2 ^ (ℓ + 3) ≤ ∑ q ∈ Q₂, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) ∧
      (∀ S ⊆ Q₂, (S.card : ℝ) ≤ R → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        X₁ / 2 ^ (ℓ + 3) ≤ ∑ q ∈ Q₁, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) := by
  classical
  set 𝒯 := Q.powerset.filter (fun T => T.Nonempty ∧ (T.card : ℝ) ≤ R) with h𝒯
  let τ := Σ T : {T // T ∈ 𝒯}, {χ : DirichletCharacter ℂ (∏ q ∈ T.1, q) // χ.IsPrimitive} × Fin Nn
  have hchoice : ∀ i : τ, ∃ (η : ℝ) (F : Finset ℕ), 2 / (Nn : ℝ) ≤ η ∧ F ⊆ Q ∧
      (∀ q ∈ F, η ≤ distNearestInt (Complex.arg (i.2.1.1 (q : ZMod (∏ q ∈ i.1.1, q))) / (2 * Real.pi) -
        ((i.2.2 : ℕ) : ℝ) / (Nn : ℝ))) ∧ X₁ ≤ (F.card : ℝ) ∧ X₁ ≤ η ^ 2 * (F.card : ℝ) := by
    intro i
    have hT := Finset.mem_filter.1 i.1.2
    exact Hfar i.1.1 (Finset.mem_powerset.1 hT.1) hT.2.1 hT.2.2 i.2.1.1 i.2.1.2 (i.2.2 : ℕ) i.2.2.2
  choose η G hG using hchoice
  -- the size of the index set
  have hRf : ∀ T ∈ 𝒯, T.card ≤ ⌊R⌋₊ := fun T hT => Nat.le_floor (Finset.mem_filter.1 hT).2.2
  have hcardτ : (Fintype.card τ : ℝ) ≤ ((Q.card : ℝ) + 1) ^ ⌊R⌋₊ * y ^ ⌊R⌋₊ * Nn := by
    have e : Fintype.card τ = ∑ T : {T // T ∈ 𝒯},
        Fintype.card {χ : DirichletCharacter ℂ (∏ q ∈ T.1, q) // χ.IsPrimitive} * Nn := by
      simp only [τ, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    have hT : ∀ T : {T // T ∈ 𝒯},
        (Fintype.card {χ : DirichletCharacter ℂ (∏ q ∈ T.1, q) // χ.IsPrimitive} : ℝ) ≤ y ^ ⌊R⌋₊ := by
      intro T
      have hTQ : T.1 ⊆ Q := Finset.mem_powerset.1 (Finset.mem_filter.1 T.2).1
      have hne : (∏ q ∈ T.1, q) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => (hQ q (hTQ hq)).1.ne_zero
      haveI : NeZero (∏ q ∈ T.1, q) := ⟨hne⟩
      have h1 : Fintype.card {χ : DirichletCharacter ℂ (∏ q ∈ T.1, q) // χ.IsPrimitive} ≤
          Fintype.card (DirichletCharacter ℂ (∏ q ∈ T.1, q)) := Fintype.card_subtype_le _
      have hc : Fintype.card (DirichletCharacter ℂ (∏ q ∈ T.1, q)) = (∏ q ∈ T.1, q).totient := by
        rw [Fintype.card_eq_nat_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ]
      calc (Fintype.card {χ : DirichletCharacter ℂ (∏ q ∈ T.1, q) // χ.IsPrimitive} : ℝ)
          ≤ ((∏ q ∈ T.1, q).totient : ℝ) := by rw [← hc]; exact_mod_cast h1
        _ ≤ ((∏ q ∈ T.1, q : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le _
        _ = ∏ q ∈ T.1, (q : ℝ) := by push_cast; rfl
        _ ≤ ∏ q ∈ T.1, y := Finset.prod_le_prod (fun q _ => Nat.cast_nonneg q) (fun q hq => (hQ q (hTQ hq)).2)
        _ = y ^ T.1.card := Finset.prod_const _
        _ ≤ y ^ ⌊R⌋₊ := pow_le_pow_right₀ hy (hRf T.1 T.2)
    have h𝒯c : ((𝒯.card : ℕ) : ℝ) ≤ ((Q.card : ℝ) + 1) ^ ⌊R⌋₊ := by
      have h1 : 𝒯 ⊆ Q.powerset.filter (fun T => T.card ≤ ⌊R⌋₊) := by
        intro T hT
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hT).1, hRf T hT⟩
      exact le_trans (by exact_mod_cast Finset.card_le_card h1) (p246r_count Q ⌊R⌋₊)
    rw [e]
    push_cast
    calc ∑ T : {T // T ∈ 𝒯}, (Fintype.card {χ : DirichletCharacter ℂ (∏ q ∈ T.1, q) // χ.IsPrimitive} : ℝ) *
          (Nn : ℝ)
        ≤ ∑ T : {T // T ∈ 𝒯}, y ^ ⌊R⌋₊ * (Nn : ℝ) :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (hT T) (Nat.cast_nonneg _)
      _ = (𝒯.card : ℝ) * (y ^ ⌊R⌋₊ * Nn) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ((Q.card : ℝ) + 1) ^ ⌊R⌋₊ * (y ^ ⌊R⌋₊ * Nn) := mul_le_mul_of_nonneg_right h𝒯c (by positivity)
      _ = ((Q.card : ℝ) + 1) ^ ⌊R⌋₊ * y ^ ⌊R⌋₊ * Nn := by ring
  -- the hypothesis of the split
  have hmono : ∀ a b : ℝ, a ≤ b →
      Real.exp (-(b / 2 ^ ℓ) / (8 * ℓ * m)) ≤ Real.exp (-(a / 2 ^ ℓ) / (8 * ℓ * m)) := by
    intro a b hab
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_right hab (by positivity)
  have hE0 : 0 ≤ Real.exp (-(X₁ / 2 ^ ℓ) / (8 * ℓ * m)) := (Real.exp_pos _).le
  have hsplit_sum : 2 * Real.exp (-((Q.card : ℝ) / 2 ^ ℓ) / (8 * ℓ * m)) +
      ∑ i, 2 * Real.exp (-(((G i).card : ℝ) / 2 ^ ℓ) / (8 * ℓ * m)) < 1 := by
    have h1 : 2 * Real.exp (-((Q.card : ℝ) / 2 ^ ℓ) / (8 * ℓ * m)) ≤ 2 * Real.exp (-(X₁ / 2 ^ ℓ) / (8 * ℓ * m)) :=
      mul_le_mul_of_nonneg_left (hmono _ _ hQX) (by norm_num)
    have h2 : ∑ i, 2 * Real.exp (-(((G i).card : ℝ) / 2 ^ ℓ) / (8 * ℓ * m)) ≤
        (Fintype.card τ : ℝ) * (2 * Real.exp (-(X₁ / 2 ^ ℓ) / (8 * ℓ * m))) := by
      calc ∑ i, 2 * Real.exp (-(((G i).card : ℝ) / 2 ^ ℓ) / (8 * ℓ * m))
          ≤ ∑ _i : τ, 2 * Real.exp (-(X₁ / 2 ^ ℓ) / (8 * ℓ * m)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmono _ _ (hG i).2.2.2.1) (by norm_num)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 : (Fintype.card τ : ℝ) * (2 * Real.exp (-(X₁ / 2 ^ ℓ) / (8 * ℓ * m))) ≤
        ((Q.card : ℝ) + 1) ^ ⌊R⌋₊ * y ^ ⌊R⌋₊ * Nn * (2 * Real.exp (-(X₁ / 2 ^ ℓ) / (8 * ℓ * m))) :=
      mul_le_mul_of_nonneg_right hcardτ (by positivity)
    have e : 2 * (((Q.card : ℝ) + 1) ^ ⌊R⌋₊ * y ^ ⌊R⌋₊ * Nn + 1) * Real.exp (-(X₁ / 2 ^ ℓ) / (8 * ℓ * m)) =
        ((Q.card : ℝ) + 1) ^ ⌊R⌋₊ * y ^ ⌊R⌋₊ * Nn * (2 * Real.exp (-(X₁ / 2 ^ ℓ) / (8 * ℓ * m))) +
          2 * Real.exp (-(X₁ / 2 ^ ℓ) / (8 * ℓ * m)) := by ring
    linarith
  obtain ⟨Q₁, Q₂, h1, h2, hdisj, hAdisj, hQ₁, hQ₂, hGi⟩ :=
    p246r_split Q (fun q => ((q - 1) / 2).primeFactors) ℓ m hℓ hA hm τ G (fun i => (hG i).2.1) hsplit_sum
  have hQp : ∀ q ∈ Q₁ ∪ Q₂, q.Prime := fun q hq => by
    rcases Finset.mem_union.1 hq with h | h
    · exact (hQ q (h1 h)).1
    · exact (hQ q (h2 h)).1
  have hQp' : ∀ q ∈ Q₂ ∪ Q₁, q.Prime := fun q hq => hQp q (by rw [Finset.union_comm]; exact hq)
  -- the hypothesis of step 4, in both directions
  have hV : X₁ / 2 ^ (ℓ + 3) = X₁ / 2 ^ (ℓ + 1) / 4 := by rw [pow_add, pow_add]; ring
  have Hstep : ∀ (Qa Qb : Finset ℕ), Qa ⊆ Q → (∀ i, ((G i).card : ℝ) / 2 ^ ℓ / 2 < ((G i ∩ Qb).card : ℝ)) →
      ∀ T ⊆ Qa, T.Nonempty → (T.card : ℝ) ≤ R → ∀ (d : ℕ), d = ∏ q ∈ T, q →
        ∀ χ₁ : DirichletCharacter ℂ d, χ₁.IsPrimitive → ∀ k : ℕ, k < Nn → ∃ η : ℝ, 2 / Nn ≤ η ∧
          X₁ / 2 ^ (ℓ + 1) ≤ η ^ 2 * ((Qb.filter fun q : ℕ =>
            η ≤ distNearestInt (Complex.arg (χ₁ (q : ZMod d)) / (2 * Real.pi) - k / Nn)).card : ℝ) := by
    intro Qa Qb hQa hQb T hTa hne hTR d hd χ₁ hχ₁ k hk
    subst hd
    have hT𝒯 : T ∈ 𝒯 := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hTa.trans hQa), hne, hTR⟩
    set i : τ := ⟨⟨T, hT𝒯⟩, (⟨χ₁, hχ₁⟩, ⟨k, hk⟩)⟩ with hi
    obtain ⟨hη, hGQ, hGd, hGc, hGη⟩ := hG i
    refine ⟨η i, hη, ?_⟩
    have hsub : G i ∩ Qb ⊆ Qb.filter fun q : ℕ =>
        η i ≤ distNearestInt (Complex.arg (χ₁ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - k / Nn) := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_inter.1 hq
      exact Finset.mem_filter.2 ⟨hq2, hGd q hq1⟩
    have hc := Finset.card_le_card hsub
    have hb := hQb i
    have hη2 : 0 ≤ η i ^ 2 := sq_nonneg _
    calc X₁ / 2 ^ (ℓ + 1) ≤ η i ^ 2 * (G i).card / 2 ^ (ℓ + 1) :=
          div_le_div_of_nonneg_right hGη (by positivity)
      _ = η i ^ 2 * (((G i).card : ℝ) / 2 ^ ℓ / 2) := by rw [pow_succ]; ring
      _ ≤ η i ^ 2 * ((G i ∩ Qb).card : ℝ) := mul_le_mul_of_nonneg_left hb.le hη2
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hη2
  refine ⟨Q₁, Q₂, h1, h2, hdisj, hAdisj, hQ₁, hQ₂, ?_, ?_⟩
  · intro S hS hSR χ hχ β
    rw [hV]
    exact p246r_step4 Q₁ Q₂ hQp hdisj R (X₁ / 2 ^ (ℓ + 1)) Nn hNn
      (Hstep Q₁ Q₂ h1 (fun i => (hGi i).2)) S hS hSR χ hχ β
  · intro S hS hSR χ hχ β
    rw [hV]
    exact p246r_step4 Q₂ Q₁ hQp' hdisj.symm R (X₁ / 2 ^ (ℓ + 1)) Nn hNn
      (Hstep Q₂ Q₁ h2 (fun i => (hGi i).1)) S hS hSR χ hχ β
