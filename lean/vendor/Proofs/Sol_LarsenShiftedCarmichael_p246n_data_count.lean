/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_data_count`, Prove2Me theorem 187c09fa-3df7-5da5-b6b3-40452b511918
  https://prove2.me/theorems/187c09fa-3df7-5da5-b6b3-40452b511918
Submission de401c09-f5f2-4eed-ae23-bb3250bd275f by vincentmele,
  submitted 2026-12-30 04:33 UTC, accepted 2026-12-30 04:34 UTC.
Statement by vincentmele, published 2026-12-30 04:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_data_count`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246n_local_sum

/-! Proof of `LarsenShiftedCarmichael.p246n_data_count`: the families of local characters (of order dividing `s`,
supported on at most `w` primes above `z`, conductor below `Y`) whose support contains `ℓ₀` number at most
`s^w · Y/z`. A support `T ∋ ℓ₀` is determined by its product, a multiple of `ℓ₀` below `Y`; a family is determined by
its values on its support, at most `s` characters at each prime (from `p246n_local_sum` at `a = b = 1`). -/

namespace LarsenShiftedCarmichael.P246nDC

open Classical

/-- At most `s` characters `χ` modulo a prime with `χ ^ s = 1`. -/
private lemma dc_char_count (ℓ s : ℕ) (hℓ : ℓ.Prime) (hs : 0 < s) :
    ((Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ^ s = 1)).card ≤ s := by
  have h := LarsenShiftedCarmichael.p246n_local_sum ℓ s hℓ hs 1 1
  rw [Finset.sum_filter] at h
  simp only [Nat.cast_one, map_one, mul_one, one_pow] at h
  rw [Finset.sum_boole] at h
  have hroots : Nat.card {z : ZMod ℓ // z ^ s = 1} ≤ s := by
    have := Fact.mk hℓ
    rw [Nat.card_congr (Equiv.subtypeEquivRight
      (fun z => (Polynomial.mem_nthRootsFinset hs (1 : ZMod ℓ) (x := z)).symm)),
      Nat.card_eq_fintype_card, Fintype.card_coe, Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have key : ∀ F : Finset (DirichletCharacter ℂ ℓ),
      ((F.card : ℕ) : ℂ) = (Nat.card {z : ZMod ℓ // z ^ s = 1} : ℂ) - 1 →
      (∀ χ : DirichletCharacter ℂ ℓ, χ ≠ 1 → χ ^ s = 1 → χ ∈ F) →
      ((Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ^ s = 1)).card ≤ s := by
    intro F hF hmem
    have h1 : F.card + 1 = Nat.card {z : ZMod ℓ // z ^ s = 1} := by
      have := eq_sub_iff_add_eq.mp hF
      exact_mod_cast this
    have hsub : (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ^ s = 1) ⊆
        insert 1 F := by
      intro χ hχ
      rw [Finset.mem_filter] at hχ
      rw [Finset.mem_insert]
      by_cases h1 : χ = 1
      · exact Or.inl h1
      · exact Or.inr (hmem χ h1 hχ.2)
    calc _ ≤ (insert 1 F).card := Finset.card_le_card hsub
      _ ≤ F.card + 1 := Finset.card_insert_le _ _
      _ ≤ s := by omega
  refine key _ h (fun χ h1 h2 => ?_)
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, h1, h2⟩

end LarsenShiftedCarmichael.P246nDC

open LarsenShiftedCarmichael.P246nDC in
open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_data_count (s w : ℕ) (hs : 0 < s) (z Y : ℝ) (hz : 0 < z) (hY : 0 ≤ Y) (ℓ₀ : ℕ)
    (S : ((ℓ : ℕ) → DirichletCharacter ℂ ℓ) → Finset ℕ) (𝒴 : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ))
    (h𝒴 : ∀ ψ ∈ 𝒴, (∀ ℓ ∈ S ψ, ℓ.Prime ∧ z < ℓ ∧ ψ ℓ ^ s = 1) ∧ (∀ ℓ ∉ S ψ, ψ ℓ = 1) ∧
      (S ψ).card ≤ w ∧ ((∏ ℓ ∈ S ψ, ℓ : ℕ) : ℝ) < Y) :
    ((𝒴.filter fun ψ => ℓ₀ ∈ S ψ).card : ℝ) ≤ (s : ℝ) ^ w * (Y / z) := by
  have hRHS : 0 ≤ (s : ℝ) ^ w * (Y / z) := by positivity
  by_cases hne : (𝒴.filter fun ψ => ℓ₀ ∈ S ψ) = ∅
  · rw [hne, Finset.card_empty, Nat.cast_zero]
    exact hRHS
  obtain ⟨ψ₀, hψ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hψ₀' := Finset.mem_filter.mp hψ₀
  obtain ⟨hℓ₀p, hℓ₀z, -⟩ := (h𝒴 ψ₀ hψ₀'.1).1 ℓ₀ hψ₀'.2
  have hY1 : (1 : ℝ) < Y := by
    have h1 := (h𝒴 ψ₀ hψ₀'.1).2.2.2
    have h2 : 1 ≤ ∏ ℓ ∈ S ψ₀, ℓ :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun ℓ hℓ =>
        ((h𝒴 ψ₀ hψ₀'.1).1 ℓ hℓ).1.ne_zero)
    have h3 : (1 : ℝ) ≤ ((∏ ℓ ∈ S ψ₀, ℓ : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  -- the supports
  set 𝒴₀ := 𝒴.filter fun ψ => ℓ₀ ∈ S ψ with h𝒴₀
  have hmem₀ : ∀ ψ ∈ 𝒴₀, ψ ∈ 𝒴 ∧ ℓ₀ ∈ S ψ := fun ψ hψ => Finset.mem_filter.mp hψ
  set 𝒯 := 𝒴₀.image S with h𝒯
  -- (A) at most `s^w` families per support
  have hper : ∀ T ∈ 𝒯, (𝒴₀.filter fun ψ => S ψ = T).card ≤ s ^ w := by
    intro T hT
    obtain ⟨ψ₁, hψ₁, rfl⟩ := Finset.mem_image.mp hT
    have hprime : ∀ ℓ ∈ S ψ₁, ℓ.Prime := fun ℓ hℓ => ((h𝒴 ψ₁ (hmem₀ ψ₁ hψ₁).1).1 ℓ hℓ).1
    let φ : ((ℓ : ℕ) → DirichletCharacter ℂ ℓ) → ((ℓ : ℕ) → ℓ ∈ S ψ₁ → DirichletCharacter ℂ ℓ) :=
      fun ψ ℓ _ => ψ ℓ
    have hmaps : ∀ ψ ∈ 𝒴₀.filter (fun ψ => S ψ = S ψ₁),
        φ ψ ∈ (S ψ₁).pi (fun ℓ => (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ^ s = 1)) := by
      intro ψ hψ
      rw [Finset.mem_filter] at hψ
      rw [Finset.mem_pi]
      intro ℓ hℓ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hψ.2] at hℓ
      exact ((h𝒴 ψ (hmem₀ ψ hψ.1).1).1 ℓ hℓ).2.2
    have hinj : Set.InjOn φ (𝒴₀.filter (fun ψ => S ψ = S ψ₁) : Set _) := by
      intro ψ hψ ψ' hψ' heq
      rw [Finset.coe_filter] at hψ hψ'
      obtain ⟨hψa, hψb⟩ := hψ
      obtain ⟨hψa', hψb'⟩ := hψ'
      funext ℓ
      by_cases hℓ : ℓ ∈ S ψ₁
      · exact congrFun (congrFun heq ℓ) hℓ
      · have h1 : ψ ℓ = 1 := (h𝒴 ψ (hmem₀ ψ hψa).1).2.1 ℓ (by rw [hψb]; exact hℓ)
        have h2 : ψ' ℓ = 1 := (h𝒴 ψ' (hmem₀ ψ' hψa').1).2.1 ℓ (by rw [hψb']; exact hℓ)
        rw [h1, h2]
    calc (𝒴₀.filter fun ψ => S ψ = S ψ₁).card
        ≤ ((S ψ₁).pi (fun ℓ => (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter
            (fun χ => χ ^ s = 1))).card := Finset.card_le_card_of_injOn φ hmaps hinj
      _ = ∏ ℓ ∈ S ψ₁, ((Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ^ s = 1)).card :=
          Finset.card_pi _ _
      _ ≤ ∏ _ℓ ∈ S ψ₁, s := Finset.prod_le_prod' fun ℓ hℓ => dc_char_count ℓ s (hprime ℓ hℓ) hs
      _ = s ^ (S ψ₁).card := Finset.prod_const s
      _ ≤ s ^ w := Nat.pow_le_pow_right hs (h𝒴 ψ₁ (hmem₀ ψ₁ hψ₁).1).2.2.1
  have hA : 𝒴₀.card ≤ 𝒯.card * s ^ w := by
    rw [Finset.card_eq_sum_card_image S 𝒴₀]
    calc ∑ T ∈ 𝒴₀.image S, (𝒴₀.filter fun ψ => S ψ = T).card ≤ ∑ _T ∈ 𝒴₀.image S, s ^ w :=
          Finset.sum_le_sum hper
      _ = 𝒯.card * s ^ w := by rw [Finset.sum_const, smul_eq_mul]
  -- (B) the supports are determined by their products, multiples of `ℓ₀` below `Y`
  set N := ⌈Y⌉₊ with hN
  have hN1 : 1 ≤ N := by
    rw [hN, Nat.one_le_ceil_iff]
    linarith
  have hB : 𝒯.card ≤ (N - 1) / ℓ₀ := by
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ ℓ ∈ T, ℓ) (𝒯 : Set (Finset ℕ)) := by
      intro T hT T' hT' heq
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨ψ', hψ', rfl⟩ := Finset.mem_image.mp hT'
      have h1 := Nat.primeFactors_prod (fun ℓ hℓ => ((h𝒴 ψ (hmem₀ ψ hψ).1).1 ℓ hℓ).1)
      have h2 := Nat.primeFactors_prod (fun ℓ hℓ => ((h𝒴 ψ' (hmem₀ ψ' hψ').1).1 ℓ hℓ).1)
      simp only at heq
      rw [← h1, ← h2, heq]
    have hsub : 𝒯.image (fun T : Finset ℕ => ∏ ℓ ∈ T, ℓ) ⊆
        (Finset.range (N - 1).succ).filter (fun k => k ≠ 0 ∧ ℓ₀ ∣ k) := by
      intro k hk
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨hψ𝒴, hℓ₀ψ⟩ := hmem₀ ψ hψ
      have hprod := (h𝒴 ψ hψ𝒴).2.2.2
      have hne0 : ∏ ℓ ∈ S ψ, ℓ ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun ℓ hℓ => ((h𝒴 ψ hψ𝒴).1 ℓ hℓ).1.ne_zero
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hne0, Finset.dvd_prod_of_mem _ hℓ₀ψ⟩
      have hlt : ((∏ ℓ ∈ S ψ, ℓ : ℕ) : ℝ) < N := hprod.trans_le (Nat.le_ceil Y)
      have hlt' : ∏ ℓ ∈ S ψ, ℓ < N := by exact_mod_cast hlt
      omega
    calc 𝒯.card = (𝒯.image (fun T : Finset ℕ => ∏ ℓ ∈ T, ℓ)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range (N - 1).succ).filter (fun k => k ≠ 0 ∧ ℓ₀ ∣ k)).card := Finset.card_le_card hsub
      _ = (N - 1) / ℓ₀ := Nat.card_multiples' _ _
  -- (C) combine
  have hℓ₀pos : (0 : ℝ) < ℓ₀ := by exact_mod_cast hℓ₀p.pos
  have hNY : ((N - 1 : ℕ) : ℝ) ≤ Y := by
    have := Nat.ceil_lt_add_one hY
    rw [Nat.cast_sub hN1, Nat.cast_one]
    linarith
  have hC : (𝒯.card : ℝ) ≤ Y / z := by
    calc (𝒯.card : ℝ) ≤ (((N - 1) / ℓ₀ : ℕ) : ℝ) := by exact_mod_cast hB
      _ ≤ ((N - 1 : ℕ) : ℝ) / ℓ₀ := Nat.cast_div_le
      _ ≤ Y / ℓ₀ := div_le_div_of_nonneg_right hNY hℓ₀pos.le
      _ ≤ Y / z := div_le_div_of_nonneg_left hY hz hℓ₀z.le
  calc (𝒴₀.card : ℝ) ≤ ((𝒯.card * s ^ w : ℕ) : ℝ) := by exact_mod_cast hA
    _ = (s : ℝ) ^ w * 𝒯.card := by push_cast; ring
    _ ≤ (s : ℝ) ^ w * (Y / z) := mul_le_mul_of_nonneg_left hC (by positivity)
