/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246d_pool`, Prove2Me theorem 68e49019-1168-5446-b8db-8c3c5893a7c6
  https://prove2.me/theorems/68e49019-1168-5446-b8db-8c3c5893a7c6
Submission ebde5cd6-bb96-44fb-af3e-a1954c1dd287 by vincentmele,
  submitted 2026-12-30 01:52 UTC, accepted 2026-12-30 01:53 UTC.
Statement by vincentmele, published 2026-12-30 01:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:53 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246d_pool`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246d_choice
import Theorems.Thm_LarsenShiftedCarmichael_p246d_pieces

/-!
Fact F10 with Larsen's Proposition 4. Let `s` be the set of non-trivial characters of odd order modulo `L₂` and `K χ` the
set of pool primes with `χ p = 1`. By hypothesis `|C ∩ K χ| ≤ |C|/4`, so by `p246d_choice` all but a proportion
`|s| exp (-J/16) ≤ exp (λ - J/16) ≤ exp (-J/32)` of the `J`-subsets `T` of `C` satisfy `|T ∩ K χ| ≤ J/2` for all `χ ∈ s`;
for these `p246d_pieces` gives, for every square `sq`, a piece `A ⊆ T` with at least `(1/2 - γ) J` elements in the
prescribed class.
-/

open LarsenShiftedCarmichael Finset


namespace P246dPool

/-- `p246d_choice` for `ι = ℕ`, with the instances of the ambient context (the stub's own are classical). -/
private theorem choice_nat {κ : Type} (C : Finset ℕ) (J : ℕ) (hJ : J ≤ C.card) (s : Finset κ) (K : κ → Finset ℕ)
    (hK : ∀ k ∈ s, ((C ∩ K k).card : ℝ) ≤ (C.card : ℝ) / 4) :
    (((C.powersetCard J).filter fun T => ∃ k ∈ s, (J : ℝ) / 2 < ((T ∩ K k).card : ℝ)).card : ℝ) ≤
      (s.card : ℝ) * Real.exp (-(J : ℝ) / 16) * ((C.powersetCard J).card : ℝ) := by
  classical
  have := LarsenShiftedCarmichael.p246d_choice C J hJ s K (by convert hK)
  convert this

end P246dPool

open LarsenShiftedCarmichael in
open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246d_pool (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (w : ℕ) (hw : ∃ u : ℕ, w ≡ 2 * u [MOD ℓ₀])
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ l₀ : ℕ, ∀ (Q₁ Q₂ C : Finset ℕ),
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Odd ((q - 1) / 2) ∧ Nat.Coprime ((q - 1) / 2) ℓ₀) →
      Disjoint Q₁ Q₂ → (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) →
      l₀ ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) →
      Real.log ((∏ q ∈ Q₁ ∪ Q₂, q : ℕ) : ℝ) ≤ (carLam (∏ q ∈ Q₁ ∪ Q₂, q) : ℝ) / (4 * ℓ₀) →
      (∀ p ∈ C, p.Prime ∧ Nat.Coprime p (∏ q ∈ Q₁ ∪ Q₂, q)) →
      carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 ≤ C.card →
      (∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
          (((C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (C.card : ℝ) / 4) →
      ((((C.powersetCard (carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10)).filter fun T =>
          ¬ ∀ sq : ℕ, IsSquare (sq : ZMod (∏ q ∈ Q₂, q)) → Nat.Coprime sq (∏ q ∈ Q₂, q) →
            ∃ A ∈ T.powerset, (1 / 2 - γ) * (T.card : ℝ) ≤ (A.card : ℝ) ∧ A.card ≡ w [MOD ℓ₀] ∧
              (∏ p ∈ A, p) ≡ 1 [MOD ∏ q ∈ Q₁, q] ∧ (∏ p ∈ A, p) ≡ sq [MOD ∏ q ∈ Q₂, q]).card : ℕ) : ℝ) ≤
        Real.exp (-((carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 : ℕ) : ℝ) / 32) *
          ((C.powersetCard (carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10)).card : ℝ) := by
  obtain ⟨l₁, hl₁⟩ := LarsenShiftedCarmichael.p246d_pieces ℓ₀ hℓ₀ w hw γ hγ
  refine ⟨max l₁ 2, ?_⟩
  intro Q₁ Q₂ C hQ hdisj hcross hl hlog hCp hJC hquarter
  have hl1 : l₁ ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) := (le_max_left _ _).trans hl
  have hl2 : 2 ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) := (le_max_right _ _).trans hl
  set L := ∏ q ∈ Q₁ ∪ Q₂, q with hL
  set lam := carLam L with hlam
  set L₂ := ∏ q ∈ Q₂, q with hL₂
  have hQ2 : ∀ q ∈ Q₂, q.Prime := fun q hq => (hQ q (Finset.mem_union_right _ hq)).1
  have hL₂pos : 0 < L₂ := Finset.prod_pos (fun q hq => (hQ2 q hq).pos)
  have hLpos : 0 < L := Finset.prod_pos (fun q hq => (hQ q hq).1.pos)
  have : NeZero L₂ := ⟨hL₂pos.ne'⟩
  have hL₂L : L₂ ≤ L := by
    have : L₂ ∣ L := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_union_right)
    exact Nat.le_of_dvd hLpos this
  set J : ℕ := lam ^ 10 with hJ
  -- the family of characters
  let s : Finset (DirichletCharacter ℂ L₂) := Finset.univ.filter fun χ => χ ≠ 1 ∧ Odd (orderOf χ)
  let K : DirichletCharacter ℂ L₂ → Finset ℕ := fun χ => C.filter fun p : ℕ => χ (p : ZMod L₂) = 1
  have hK : ∀ k ∈ s, ((C ∩ K k).card : ℝ) ≤ (C.card : ℝ) / 4 := by
    intro k hk
    have hk' : k ≠ 1 ∧ Odd (orderOf k) := (Finset.mem_filter.1 hk).2
    have : C ∩ K k = K k := Finset.inter_eq_right.2 (Finset.filter_subset _ _)
    rw [this]
    exact hquarter k hk'.1 hk'.2
  have hchoice := P246dPool.choice_nat C J hJC s K hK
  -- the bad set is inside the choice-bad set
  have hsub : ((C.powersetCard J).filter fun T =>
        ¬ ∀ sq : ℕ, IsSquare (sq : ZMod L₂) → Nat.Coprime sq L₂ →
          ∃ A ∈ T.powerset, (1 / 2 - γ) * (T.card : ℝ) ≤ (A.card : ℝ) ∧ A.card ≡ w [MOD ℓ₀] ∧
            (∏ p ∈ A, p) ≡ 1 [MOD ∏ q ∈ Q₁, q] ∧ (∏ p ∈ A, p) ≡ sq [MOD L₂]) ⊆
      ((C.powersetCard J).filter fun T => ∃ k ∈ s, (J : ℝ) / 2 < ((T ∩ K k).card : ℝ)) := by
    intro T hT
    simp only [mem_filter] at hT ⊢
    refine ⟨hT.1, ?_⟩
    by_contra hno
    push Not at hno
    apply hT.2
    have hTC := (mem_powersetCard.1 hT.1)
    have hTcard : T.card = lam ^ 10 := hTC.2
    refine hl₁ Q₁ Q₂ T hQ hdisj hcross hl1 hlog hTcard (fun p hp => hCp p (hTC.1 hp)) ?_
    intro χ hχ1 hχodd
    have hχs : χ ∈ s := by simp [s, hχ1, hχodd]
    have := hno χ hχs
    have e : T ∩ K χ = T.filter fun p : ℕ => χ (p : ZMod L₂) = 1 := by
      ext x
      simp only [K, mem_inter, mem_filter]
      constructor
      · rintro ⟨hx, _, h⟩; exact ⟨hx, h⟩
      · rintro ⟨hx, h⟩; exact ⟨hx, hTC.1 hx, h⟩
    rw [e] at this
    have hTr : (T.card : ℝ) = (J : ℝ) := by rw [hTcard]
    rw [hTr]
    linarith
  have hcardsub := Nat.cast_le (α := ℝ) |>.2 (Finset.card_le_card hsub)
  -- the factor s.card * exp(-J/16) ≤ exp(-J/32)
  have hsle : (s.card : ℝ) ≤ Real.exp lam := by
    have h1 : s.card ≤ Fintype.card (DirichletCharacter ℂ L₂) := Finset.card_le_univ _
    have h2 : Fintype.card (DirichletCharacter ℂ L₂) = Nat.totient L₂ := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L₂
    have h3 : s.card ≤ L := h1.trans (h2 ▸ (Nat.totient_le _).trans hL₂L)
    have h4 : (L : ℝ) = Real.exp (Real.log L) := (Real.exp_log (by exact_mod_cast hLpos)).symm
    have h5 : Real.log L ≤ lam := by
      refine hlog.trans ?_
      have hℓ : (1 : ℝ) ≤ 4 * ℓ₀ := by
        have : (1 : ℝ) ≤ ℓ₀ := by exact_mod_cast hℓ₀
        linarith
      rw [div_le_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ lam := by positivity
      nlinarith
    calc (s.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast h3
      _ = Real.exp (Real.log L) := h4
      _ ≤ Real.exp lam := Real.exp_le_exp.2 h5
  have hJbig : (lam : ℝ) ≤ (J : ℝ) / 32 := by
    have h2 : (2 : ℝ) ≤ lam := by exact_mod_cast hl2
    have : (J : ℝ) = (lam : ℝ) ^ 10 := by rw [hJ]; push_cast; ring
    rw [this]
    have h9 : (2 : ℝ) ^ 9 ≤ (lam : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) h2 9
    nlinarith [h9]
  have hfac : (s.card : ℝ) * Real.exp (-(J : ℝ) / 16) ≤ Real.exp (-(J : ℝ) / 32) := by
    calc (s.card : ℝ) * Real.exp (-(J : ℝ) / 16) ≤ Real.exp lam * Real.exp (-(J : ℝ) / 16) :=
          mul_le_mul_of_nonneg_right hsle (Real.exp_pos _).le
      _ = Real.exp (lam + -(J : ℝ) / 16) := by rw [← Real.exp_add]
      _ ≤ Real.exp (-(J : ℝ) / 32) := Real.exp_le_exp.2 (by linarith)
  have htot : (0 : ℝ) ≤ ((C.powersetCard J).card : ℝ) := by positivity
  calc _ ≤ _ := hcardsub
    _ ≤ _ := hchoice
    _ = (s.card : ℝ) * Real.exp (-(J : ℝ) / 16) * ((C.powersetCard J).card : ℝ) := by rfl
    _ ≤ Real.exp (-(J : ℝ) / 32) * ((C.powersetCard J).card : ℝ) :=
        mul_le_mul_of_nonneg_right hfac htot
