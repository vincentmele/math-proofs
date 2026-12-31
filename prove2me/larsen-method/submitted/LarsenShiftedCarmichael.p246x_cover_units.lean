import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
The covering property in the language of units. Let `B` be the set of products of `n` distinct primes of `P`;
`T ↦ ∏_{p ∈ T} p` is injective on `n`-subsets of primes (a squarefree number determines its prime factors), so
`|B| = C(|P|, n)`. For a set `S` of units modulo `k`, the residues `S' = {w.val : w ∈ S}` form a set of `|S|` residues,
and `∏_{p ∈ T} u_p ∈ S` exactly when `(∏_{p ∈ T} p) mod k ∈ S'`. So if `k` is not badly covered (no set of at most
`k / R` residues holds `η |B|` elements of `B`), at most `η C(|P|, n)` of the `n`-subsets have their product in `S`.
-/

open LarsenShiftedCarmichael Finset

open Classical in
theorem solution (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k n : ℕ) (hk : 0 < k)
    (u : ℕ → (ZMod k)ˣ) (hu : ∀ p ∈ P, ((u p : (ZMod k)ˣ) : ZMod k) = (p : ZMod k)) (R η : ℝ)
    (hgood : ∀ S ⊆ Finset.range k, R * (S.card : ℝ) ≤ k →
      ((((P.powersetCard n).image fun T => ∏ p ∈ T, p).filter fun b => b % k ∈ S).card : ℝ) <
        η * (((P.powersetCard n).image fun T => ∏ p ∈ T, p).card : ℝ))
    (S : Finset (ZMod k)ˣ) (hS : R * (S.card : ℝ) ≤ k) :
    (((P.powersetCard n).filter fun T => (∏ p ∈ T, u p) ∈ S).card : ℝ) ≤ η * (P.card.choose n : ℝ) := by
  haveI : NeZero k := ⟨hk.ne'⟩
  set B := (P.powersetCard n).image fun T => ∏ p ∈ T, p with hBdef
  -- injectivity of the product on subsets of P
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (P.powersetCard n : Set (Finset ℕ)) := by
    intro T₁ h₁ T₂ h₂ h
    rw [Finset.mem_coe, mem_powersetCard] at h₁ h₂
    have e₁ := Nat.primeFactors_prod (s := T₁) (fun p hp => hP p (h₁.1 hp))
    have e₂ := Nat.primeFactors_prod (s := T₂) (fun p hp => hP p (h₂.1 hp))
    simp only at h
    rw [← e₁, ← e₂, h]
  have hBcard : B.card = P.card.choose n := by
    rw [hBdef, card_image_of_injOn hinj, card_powersetCard]
  -- the residues of S
  set S' := S.image fun w : (ZMod k)ˣ => ((w : ZMod k)).val with hS'
  have hS'inj : Set.InjOn (fun w : (ZMod k)ˣ => ((w : ZMod k)).val) (S : Set (ZMod k)ˣ) := by
    intro w₁ _ w₂ _ h
    simp only at h
    exact Units.ext (ZMod.val_injective k h)
  have hS'card : S'.card = S.card := card_image_of_injOn hS'inj
  have hS'sub : S' ⊆ Finset.range k := by
    intro a ha
    rw [hS', mem_image] at ha
    obtain ⟨w, _, rfl⟩ := ha
    exact mem_range.mpr (ZMod.val_lt _)
  have hRS' : R * (S'.card : ℝ) ≤ k := by rw [hS'card]; exact hS
  have hlt := hgood S' hS'sub hRS'
  -- the n-subsets with product in S map injectively into {b ∈ B : b % k ∈ S'}
  have hmaps : ∀ T ∈ (P.powersetCard n).filter (fun T => (∏ p ∈ T, u p) ∈ S),
      (∏ p ∈ T, p) ∈ B.filter (fun b => b % k ∈ S') := by
    intro T hT
    rw [mem_filter] at hT
    obtain ⟨hTP, hTS⟩ := hT
    rw [mem_filter]
    refine ⟨mem_image_of_mem _ hTP, ?_⟩
    have hcast : ((∏ p ∈ T, u p : (ZMod k)ˣ) : ZMod k) = ((∏ p ∈ T, p : ℕ) : ZMod k) := by
      rw [Units.coe_prod, Nat.cast_prod]
      apply prod_congr rfl
      intro p hp
      exact hu p ((mem_powersetCard.mp hTP).1 hp)
    rw [hS', mem_image]
    refine ⟨∏ p ∈ T, u p, hTS, ?_⟩
    rw [hcast, ZMod.val_natCast]
  have hinj2 : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
      ((P.powersetCard n).filter (fun T => (∏ p ∈ T, u p) ∈ S) : Set (Finset ℕ)) := by
    intro T₁ h₁ T₂ h₂ h
    exact hinj (by simp only [coe_filter, Set.mem_setOf_eq] at h₁; exact h₁.1)
      (by simp only [coe_filter, Set.mem_setOf_eq] at h₂; exact h₂.1) h
  have hle := card_le_card_of_injOn (fun T : Finset ℕ => ∏ p ∈ T, p) hmaps hinj2
  have hleR : (((P.powersetCard n).filter fun T => (∏ p ∈ T, u p) ∈ S).card : ℝ) ≤
      ((B.filter fun b => b % k ∈ S').card : ℝ) := by exact_mod_cast hle
  rw [hBcard] at hlt
  linarith
