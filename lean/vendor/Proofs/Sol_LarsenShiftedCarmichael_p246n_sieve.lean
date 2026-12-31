/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_sieve`, Prove2Me theorem 8f44d7d8-9845-53c7-b5f6-78bdd1c643e9
  https://prove2.me/theorems/8f44d7d8-9845-53c7-b5f6-78bdd1c643e9
Submission a92b522c-d4d1-4b87-8348-668ac2ccbe9f by vincentmele,
  submitted 2026-12-30 04:45 UTC, accepted 2026-12-30 04:46 UTC.
Statement by vincentmele, published 2026-12-30 04:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_sieve`;
  12 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246n_local_sum

/-! Proof of `LarsenShiftedCarmichael.p246n_sieve`: positivity (the large sieve) for families of local characters of
order dividing `s`. Enlarge `Z` to all families with squarefree conductor `q ≤ Q`; for each support `T` the sum over
the families of `|Σ_p Ψ(p)|²` factors over `ℓ ∈ T` into the local sums of `p246n_local_sum`. -/

namespace LarsenShiftedCarmichael.P246nSV

open Finset

open Classical in
/-- Non-trivial characters of order dividing `s` modulo `ℓ` (the filter of `p246n_local_sum`). -/
private noncomputable def A (s ℓ : ℕ) : Finset (DirichletCharacter ℂ ℓ) :=
  (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (fun χ => χ ≠ 1 ∧ χ ^ s = 1)

private lemma sv_mem_A {s ℓ : ℕ} {χ : DirichletCharacter ℂ ℓ} : χ ∈ A s ℓ ↔ χ ≠ 1 ∧ χ ^ s = 1 := by
  classical
  unfold A
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Extension by the trivial character. -/
private noncomputable def ext (T : Finset ℕ) (φ : ∀ ℓ ∈ T, DirichletCharacter ℂ ℓ) :
    (ℓ : ℕ) → DirichletCharacter ℂ ℓ :=
  fun ℓ => if h : ℓ ∈ T then φ ℓ h else 1

/-- The families with support exactly `T`. -/
private noncomputable def D (s : ℕ) (T : Finset ℕ) : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ) :=
  open Classical in (T.pi (A s)).image (ext T)

/-- The local factor `#{z : z^s = p p'^(s-1)} - 1`. -/
private noncomputable def rho (s ℓ p p' : ℕ) : ℝ :=
  (Nat.card {z : ZMod ℓ // z ^ s = ((p * p' ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) - 1

private lemma sv_ext_inj (T : Finset ℕ) : Function.Injective (ext T) := by
  intro φ φ' h
  funext ℓ hℓ
  have := congrFun h ℓ
  simp only [ext, dif_pos hℓ] at this
  exact this

private lemma sv_mem_D {s : ℕ} {T : Finset ℕ} {Ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ} :
    Ψ ∈ D s T ↔ (∀ ℓ ∈ T, Ψ ℓ ≠ 1 ∧ Ψ ℓ ^ s = 1) ∧ ∀ ℓ ∉ T, Ψ ℓ = 1 := by
  classical
  unfold D
  rw [Finset.mem_image]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    rw [Finset.mem_pi] at hφ
    refine ⟨fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
    · simp only [ext, dif_pos hℓ]
      exact sv_mem_A.mp (hφ ℓ hℓ)
    · simp only [ext, dif_neg hℓ]
  · rintro ⟨h1, h2⟩
    refine ⟨fun ℓ _ => Ψ ℓ, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro ℓ hℓ
      exact sv_mem_A.mpr (h1 ℓ hℓ)
    · funext ℓ
      by_cases hℓ : ℓ ∈ T
      · simp only [ext, dif_pos hℓ]
      · simp only [ext, dif_neg hℓ]
        exact (h2 ℓ hℓ).symm

private lemma sv_sum_D (s : ℕ) (T : Finset ℕ) (g : ∀ ℓ, DirichletCharacter ℂ ℓ → ℂ) :
    ∑ Ψ ∈ D s T, ∏ ℓ ∈ T, g ℓ (Ψ ℓ) = ∏ ℓ ∈ T, ∑ χ ∈ A s ℓ, g ℓ χ := by
  classical
  rw [Finset.prod_sum]
  unfold D
  rw [Finset.sum_image (fun φ _ φ' _ h => sv_ext_inj T h)]
  apply Finset.sum_congr rfl
  intro φ _
  rw [← Finset.prod_attach T]
  apply Finset.prod_congr rfl
  intro i _
  simp only [ext, dif_pos i.2]

private lemma sv_local (ℓ s : ℕ) (hℓ : ℓ.Prime) (hs : 0 < s) (a b : ℕ) :
    ∑ χ ∈ A s ℓ, χ (a : ZMod ℓ) * (starRingEnd ℂ) (χ (b : ZMod ℓ)) = (rho s ℓ a b : ℂ) := by
  have h := LarsenShiftedCarmichael.p246n_local_sum ℓ s hℓ hs a b
  have e : ((a * b ^ (s - 1) : ℕ) : ZMod ℓ) = (a : ZMod ℓ) * (b : ZMod ℓ) ^ (s - 1) := by
    push_cast
    ring
  unfold rho
  rw [e]
  push_cast
  exact h

private lemma sv_root_bounds (ℓ s p : ℕ) (hℓ : ℓ.Prime) (hs : 0 < s) :
    0 ≤ rho s ℓ p p ∧ rho s ℓ p p ≤ ((s - 1 : ℕ) : ℝ) := by
  have := Fact.mk hℓ
  have h1 : 1 ≤ Nat.card {z : ZMod ℓ // z ^ s = ((p * p ^ (s - 1) : ℕ) : ZMod ℓ)} := by
    apply Nat.one_le_iff_ne_zero.mpr
    apply Nat.card_ne_zero.mpr
    refine ⟨⟨⟨(p : ZMod ℓ), ?_⟩⟩, inferInstance⟩
    push_cast
    rw [← pow_succ']
    congr 1
    omega
  have h2 : Nat.card {z : ZMod ℓ // z ^ s = ((p * p ^ (s - 1) : ℕ) : ZMod ℓ)} ≤ s := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight
      (fun z => (Polynomial.mem_nthRootsFinset hs (((p * p ^ (s - 1) : ℕ) : ZMod ℓ)) (x := z)).symm)),
      Nat.card_eq_fintype_card, Fintype.card_coe, Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  unfold rho
  rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  have h1' : (1 : ℝ) ≤ Nat.card {z : ZMod ℓ // z ^ s = ((p * p ^ (s - 1) : ℕ) : ZMod ℓ)} := by
    exact_mod_cast h1
  have h2' : (Nat.card {z : ZMod ℓ // z ^ s = ((p * p ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) ≤ s := by
    exact_mod_cast h2
  constructor <;> linarith

private lemma sv_sqf (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) : Squarefree (∏ ℓ ∈ T, ℓ) := by
  have := Finset.squarefree_prod_of_pairwise_isCoprime (s := T) (f := id)
    (fun a ha b hb hab => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hT a ha) (hT b hb)).mpr hab))
    (fun i hi => (hT i hi).prime.squarefree)
  simpa using this

/-- The sum over the families with support `T` of `|Σ_p Ψ(p)|²`. -/
private lemma sv_family_sum (s : ℕ) (hs : 0 < s) (P : Finset ℕ) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) :
    ∑ Ψ ∈ D s T, ‖∑ p ∈ P, ∏ ℓ ∈ T, Ψ ℓ (p : ZMod ℓ)‖ ^ 2 =
      ∑ p ∈ P, ∑ p' ∈ P, ∏ ℓ ∈ T, rho s ℓ p p' := by
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ Ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ,
      ((‖∑ p ∈ P, ∏ ℓ ∈ T, Ψ ℓ (p : ZMod ℓ)‖ : ℝ) : ℂ) ^ 2 =
        ∑ p ∈ P, ∑ p' ∈ P, ∏ ℓ ∈ T, (Ψ ℓ (p : ZMod ℓ) * (starRingEnd ℂ) (Ψ ℓ (p' : ZMod ℓ))) := by
    intro Ψ
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro p' _
    rw [map_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p' _
  rw [sv_sum_D s T (fun ℓ χ => χ (p : ZMod ℓ) * (starRingEnd ℂ) (χ (p' : ZMod ℓ)))]
  apply Finset.prod_congr rfl
  intro ℓ hℓ
  exact sv_local ℓ s (hT ℓ hℓ) hs p p'

end LarsenShiftedCarmichael.P246nSV

open LarsenShiftedCarmichael.P246nSV in
open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_sieve (s : ℕ) (hs : 0 < s) (P : Finset ℕ) (Q : ℝ)
    (Z : Finset ((ℓ : ℕ) → DirichletCharacter ℂ ℓ))
    (hZ : ∀ Ψ ∈ Z, ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime ∧ Ψ ℓ ≠ 1 ∧ Ψ ℓ ^ s = 1) ∧ (∀ ℓ ∉ T, Ψ ℓ = 1) ∧
      ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) ≤ Q ∧ (P.card : ℝ) ≤ 2 * ‖∑ p ∈ P, ∏ ℓ ∈ T, Ψ ℓ (p : ZMod ℓ)‖) :
    (Z.card : ℝ) * (P.card : ℝ) ^ 2 ≤
      4 * ((P.card : ℝ) * ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree, ((s - 1 : ℕ) : ℝ) ^ q.primeFactors.card +
        ∑ p ∈ P, ∑ p' ∈ P.erase p, |∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (if Squarefree q then
          ∏ ℓ ∈ q.primeFactors, ((Nat.card {z : ZMod ℓ // z ^ s = ((p * p' ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) - 1)
          else 0)|) := by
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊Q⌋₊ := ⟨_, rfl⟩
  rw [← hN]
  -- canonical support and the summand
  let σ : ((ℓ : ℕ) → DirichletCharacter ℂ ℓ) → Finset ℕ :=
    fun Ψ => (Finset.range (N + 1)).filter (fun ℓ => Ψ ℓ ≠ 1)
  let G : ((ℓ : ℕ) → DirichletCharacter ℂ ℓ) → ℝ :=
    fun Ψ => ‖∑ p ∈ P, ∏ ℓ ∈ σ Ψ, Ψ ℓ (p : ZMod ℓ)‖ ^ 2
  have hσ : ∀ (T : Finset ℕ) (Ψ : (ℓ : ℕ) → DirichletCharacter ℂ ℓ), (∀ ℓ ∈ T, ℓ ≤ N ∧ Ψ ℓ ≠ 1) →
      (∀ ℓ ∉ T, Ψ ℓ = 1) → σ Ψ = T := by
    intro T Ψ h1 h2
    ext ℓ
    simp only [σ, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, hne⟩
      by_contra hℓ
      exact hne (h2 ℓ hℓ)
    · intro hℓ
      exact ⟨Nat.lt_succ_of_le (h1 ℓ hℓ).1, (h1 ℓ hℓ).2⟩
  have hG0 : ∀ Ψ, 0 ≤ G Ψ := fun Ψ => by positivity
  -- the bound on the elements of `Z`
  have hTle : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) → ((∏ ℓ ∈ T, ℓ : ℕ) : ℝ) ≤ Q →
      1 ≤ ∏ ℓ ∈ T, ℓ ∧ ∏ ℓ ∈ T, ℓ ≤ N ∧ ∀ ℓ ∈ T, ℓ ≤ N := by
    intro T hT hQ
    have hpos : 0 < ∏ ℓ ∈ T, ℓ := Finset.prod_pos fun ℓ hℓ => (hT ℓ hℓ).pos
    have hleN : ∏ ℓ ∈ T, ℓ ≤ N := by rw [hN]; exact Nat.le_floor hQ
    exact ⟨hpos, hleN, fun ℓ hℓ => (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem _ hℓ)).trans hleN⟩
  have hZG : (Z.card : ℝ) * (P.card : ℝ) ^ 2 ≤ 4 * ∑ Ψ ∈ Z, G Ψ := by
    rw [Finset.mul_sum]
    have hc : (Z.card : ℝ) * (P.card : ℝ) ^ 2 = ∑ Ψ ∈ Z, (P.card : ℝ) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hc]
    apply Finset.sum_le_sum
    intro Ψ hΨ
    obtain ⟨T, hT1, hT2, hT3, hT4⟩ := hZ Ψ hΨ
    obtain ⟨-, -, hTN⟩ := hTle T (fun ℓ hℓ => (hT1 ℓ hℓ).1) hT3
    have hs' : σ Ψ = T := hσ T Ψ (fun ℓ hℓ => ⟨hTN ℓ hℓ, (hT1 ℓ hℓ).2.1⟩) hT2
    simp only [G, hs']
    have h0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    nlinarith [pow_le_pow_left₀ h0 hT4 2]
  set 𝒬 := (Finset.Icc 1 N).filter Squarefree with h𝒬
  have hZsub : Z ⊆ 𝒬.biUnion (fun q => D s q.primeFactors) := by
    intro Ψ hΨ
    obtain ⟨T, hT1, hT2, hT3, -⟩ := hZ Ψ hΨ
    have hTp : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => (hT1 ℓ hℓ).1
    obtain ⟨h1, h2, -⟩ := hTle T hTp hT3
    rw [Finset.mem_biUnion]
    refine ⟨∏ ℓ ∈ T, ℓ, ?_, ?_⟩
    · rw [h𝒬, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨h1, h2⟩, sv_sqf T hTp⟩
    · rw [Nat.primeFactors_prod hTp, sv_mem_D]
      exact ⟨fun ℓ hℓ => (hT1 ℓ hℓ).2, hT2⟩
  have hdisj : Set.PairwiseDisjoint (𝒬 : Set ℕ) (fun q => D s q.primeFactors) := by
    intro q hq q' hq' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro Ψ h1 h2
    rw [sv_mem_D] at h1 h2
    apply hne
    have hpf : q.primeFactors = q'.primeFactors := by
      ext ℓ
      constructor
      · intro hℓ
        by_contra hℓ'
        exact (h1.1 ℓ hℓ).1 (h2.2 ℓ hℓ')
      · intro hℓ
        by_contra hℓ'
        exact (h2.1 ℓ hℓ).1 (h1.2 ℓ hℓ')
    have hsq : Squarefree q := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    have hsq' : Squarefree q' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2
    rw [← Nat.prod_primeFactors_of_squarefree hsq, ← Nat.prod_primeFactors_of_squarefree hsq', hpf]
  have hfam : ∀ q ∈ 𝒬, ∑ Ψ ∈ D s q.primeFactors, G Ψ =
      ∑ p ∈ P, ∑ p' ∈ P, ∏ ℓ ∈ q.primeFactors, rho s ℓ p p' := by
    intro q hq
    rw [← sv_family_sum s hs P q.primeFactors (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)]
    apply Finset.sum_congr rfl
    intro Ψ hΨ
    have hqN : q ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    rw [sv_mem_D] at hΨ
    have hs' : σ Ψ = q.primeFactors := hσ _ Ψ
      (fun ℓ hℓ => ⟨(Nat.le_of_mem_primeFactors hℓ).trans hqN, (hΨ.1 ℓ hℓ).1⟩) hΨ.2
    simp only [G, hs']
  -- the sum over all families
  have hall : ∑ Ψ ∈ Z, G Ψ ≤ ∑ p ∈ P, ∑ p' ∈ P, ∑ q ∈ 𝒬, ∏ ℓ ∈ q.primeFactors, rho s ℓ p p' := by
    calc ∑ Ψ ∈ Z, G Ψ ≤ ∑ Ψ ∈ 𝒬.biUnion (fun q => D s q.primeFactors), G Ψ :=
          Finset.sum_le_sum_of_subset_of_nonneg hZsub (fun _ _ _ => hG0 _)
      _ = ∑ q ∈ 𝒬, ∑ Ψ ∈ D s q.primeFactors, G Ψ := Finset.sum_biUnion hdisj
      _ = ∑ q ∈ 𝒬, ∑ p ∈ P, ∑ p' ∈ P, ∏ ℓ ∈ q.primeFactors, rho s ℓ p p' := Finset.sum_congr rfl hfam
      _ = ∑ p ∈ P, ∑ p' ∈ P, ∑ q ∈ 𝒬, ∏ ℓ ∈ q.primeFactors, rho s ℓ p p' := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_comm]
  -- the diagonal and the rest
  have hdiag : ∀ p ∈ P, ∑ q ∈ 𝒬, ∏ ℓ ∈ q.primeFactors, rho s ℓ p p ≤
      ∑ q ∈ 𝒬, ((s - 1 : ℕ) : ℝ) ^ q.primeFactors.card := by
    intro p _
    apply Finset.sum_le_sum
    intro q _
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro ℓ hℓ
      exact (sv_root_bounds ℓ s p (Nat.prime_of_mem_primeFactors hℓ) hs).1
    · intro ℓ hℓ
      exact (sv_root_bounds ℓ s p (Nat.prime_of_mem_primeFactors hℓ) hs).2
  have hoff : ∀ p p' : ℕ, ∑ q ∈ 𝒬, ∏ ℓ ∈ q.primeFactors, rho s ℓ p p' =
      ∑ q ∈ Finset.Icc 1 N, (if Squarefree q then
          ∏ ℓ ∈ q.primeFactors, ((Nat.card {z : ZMod ℓ // z ^ s = ((p * p' ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) - 1)
          else 0) := by
    intro p p'
    rw [h𝒬, Finset.sum_filter]
    rfl
  have hsplit : ∑ p ∈ P, ∑ p' ∈ P, ∑ q ∈ 𝒬, ∏ ℓ ∈ q.primeFactors, rho s ℓ p p' ≤
      (P.card : ℝ) * ∑ q ∈ 𝒬, ((s - 1 : ℕ) : ℝ) ^ q.primeFactors.card +
        ∑ p ∈ P, ∑ p' ∈ P.erase p, |∑ q ∈ Finset.Icc 1 N, (if Squarefree q then
          ∏ ℓ ∈ q.primeFactors, ((Nat.card {z : ZMod ℓ // z ^ s = ((p * p' ^ (s - 1) : ℕ) : ZMod ℓ)} : ℝ) - 1)
          else 0)| := by
    have hc : (P.card : ℝ) * ∑ q ∈ 𝒬, ((s - 1 : ℕ) : ℝ) ^ q.primeFactors.card =
        ∑ p ∈ P, ∑ q ∈ 𝒬, ((s - 1 : ℕ) : ℝ) ^ q.primeFactors.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hc, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    rw [← Finset.add_sum_erase P _ hp]
    apply add_le_add (hdiag p hp)
    apply Finset.sum_le_sum
    intro p' _
    rw [hoff p p']
    exact le_abs_self _
  linarith [hZG, hall, hsplit]
