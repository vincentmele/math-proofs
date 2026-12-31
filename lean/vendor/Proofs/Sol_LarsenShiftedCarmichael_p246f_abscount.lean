/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_abscount`, Prove2Me theorem 242c841e-d003-598e-bc1c-b1abb37e3adc
  https://prove2.me/theorems/242c841e-d003-598e-bc1c-b1abb37e3adc
Submission 7a89f39a-bda8-4d22-982b-2cfe51fcbcdc by vincentmele,
  submitted 2026-12-30 04:54 UTC, accepted 2026-12-30 04:56 UTC.
Statement by vincentmele, published 2026-12-30 04:46 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_abscount`;
  17 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246x_f12a
import Theorems.Thm_LarsenShiftedCarmichael_lemma_4_9_count
import Theorems.Thm_LarsenShiftedCarmichael_lemma_4_10_double
import Theorems.Thm_LarsenShiftedCarmichael_p246d_hoeff

/-! Proof of `p246f_abscount`.

* CRT idempotents `u₁, u₂, u₄` split `Γ` injectively as `Φ : Γ →* G₁ × G₂ × Unit × H` with
  `G₁ = {γ^n₁ = 1}`, `G₂ = {γ^n₂ = 1}`, `H = {γ^n₄ = 1}`, `Φ γ = (γ^u₁, γ^u₂, (), γ^u₄)`.
* `p246x_f12a` (genericity) for `Φ ∘ a` on `C`; the `J`-subsets of `C` meeting `A` number at most
  `|A| J / |C| · C(|C|, J)`, so the family restricted to `C \ A` keeps `1 - δ - |A|J/|C|`.
* `lemma_4_9_count` on `C \ A` (`G₃ = Unit` makes its `hF` vacuous; `hM2` from `hDav`), the
  two Hoeffding tails (`p246d_hoeff` and its complement), then `lemma_4_10_double`. -/

namespace P246fAbscount

section grp
variable {Γ : Type} [CommGroup Γ]

private lemma pow_congr_modEq {γ : Γ} {k a b : ℕ} (hγ : γ ^ k = 1) (h : a ≡ b [MOD k]) :
    γ ^ a = γ ^ b := by
  have h' : a % orderOf γ = b % orderOf γ := Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one hγ) h
  rw [← pow_mod_orderOf γ a, ← pow_mod_orderOf γ b, h']

private lemma powOne_of_dvd {γ : Γ} {k u : ℕ} (hγ : γ ^ k = 1) (h : k ∣ u) : γ ^ u = 1 := by
  obtain ⟨c, rfl⟩ := h
  rw [pow_mul, hγ, one_pow]

private lemma eq_one_of_coprime {γ : Γ} {a b : ℕ} (h : Nat.Coprime a b) (ha : γ ^ a = 1)
    (hb : γ ^ b = 1) : γ = 1 := by
  have h1 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  rw [Nat.Coprime.gcd_eq_one h, Nat.dvd_one] at h1
  exact orderOf_eq_one_iff.mp h1

private lemma exists_idem {n m : ℕ} (h : Nat.Coprime n m) : ∃ u, u ≡ 1 [MOD n] ∧ m ∣ u :=
  ⟨_, (Nat.chineseRemainder h 1 0).2.1,
    (Nat.modEq_zero_iff_dvd).mp (Nat.chineseRemainder h 1 0).2.2⟩

/-- The subgroup `{γ : γ ^ k = 1}`. -/
private def K (Γ : Type) [CommGroup Γ] (k : ℕ) : Subgroup Γ := (powMonoidHom k : Γ →* Γ).ker

private lemma mem_K {k : ℕ} {γ : Γ} : γ ∈ K Γ k ↔ γ ^ k = 1 := by
  unfold K
  rw [MonoidHom.mem_ker, powMonoidHom_apply]

/-- `γ ↦ γ ^ u`, as a homomorphism into `K Γ k`. -/
private def proj (k u : ℕ) (h : ∀ γ : Γ, (γ ^ u) ^ k = 1) : Γ →* K Γ k :=
  (powMonoidHom u : Γ →* Γ).codRestrict (K Γ k) (fun γ => mem_K.mpr (h γ))

private lemma card_K [Fintype Γ] (k : ℕ) [Fintype (K Γ k)] [DecidablePred fun γ : Γ => γ ^ k = 1] :
    Fintype.card (K Γ k) = (Finset.univ.filter fun γ : Γ => γ ^ k = 1).card := by
  classical
  rw [show Fintype.card (K Γ k) = Fintype.card {γ : Γ // γ ∈ K Γ k} from rfl,
    Fintype.card_subtype]
  exact congrArg Finset.card (Finset.filter_congr fun γ _ => mem_K)

private lemma coprime_card_K (k m : ℕ) [Fintype (K Γ k)] (h : Nat.Coprime k m) :
    Nat.Coprime (Fintype.card (K Γ k)) m := by
  apply Nat.coprime_of_dvd
  intro p hp hpc hpm
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hpc
  have hxk : x ^ k = 1 := Subtype.ext (mem_K.mp x.2)
  have hpk : p ∣ k := hx ▸ orderOf_dvd_of_pow_eq_one hxk
  have h2 := Nat.dvd_gcd hpk hpm
  rw [h.gcd_eq_one, Nat.dvd_one] at h2
  exact hp.one_lt.ne' h2

private lemma hm1_prod (n₁ n₂ n₄ m₁ : ℕ) (hm₁ : ∀ γ : Γ, γ ^ (n₁ * n₄) = 1 → γ ^ m₁ = 1)
    (x : K Γ n₁ × K Γ n₂ × Unit × K Γ n₄) (hx : x.2.1 = 1) : x ^ m₁ = 1 := by
  obtain ⟨x₁, x₂, x₃, x₄⟩ := x
  simp only at hx
  subst hx
  have h1 : x₁ ^ m₁ = 1 := Subtype.ext (by
    show (x₁ : Γ) ^ m₁ = 1
    exact hm₁ _ (powOne_of_dvd (mem_K.mp x₁.2) (dvd_mul_right n₁ n₄)))
  have h4 : x₄ ^ m₁ = 1 := Subtype.ext (by
    show (x₄ : Γ) ^ m₁ = 1
    exact hm₁ _ (powOne_of_dvd (mem_K.mp x₄.2) (dvd_mul_left n₄ n₁)))
  rw [Prod.pow_mk, Prod.pow_mk, Prod.pow_mk, h1, h4, one_pow]
  rfl

private lemma prod_pair_eq_one {ι : Type} {n₁ n₄ : ℕ} (h14 : Nat.Coprime n₁ n₄) (T : Finset ι)
    (b : ι → K Γ n₁ × K Γ n₄) :
    ∏ i ∈ T, ((b i).1 : Γ) * ((b i).2 : Γ) = 1 → ∏ i ∈ T, b i = 1 := by
  intro h
  rw [Finset.prod_mul_distrib, ← SubmonoidClass.coe_finsetProd,
    ← SubmonoidClass.coe_finsetProd] at h
  have hx : ((∏ i ∈ T, (b i).1 : K Γ n₁) : Γ) = 1 := by
    apply eq_one_of_coprime h14 (mem_K.mp (∏ i ∈ T, (b i).1).2)
    rw [eq_inv_of_mul_eq_one_left h, inv_pow, mem_K.mp (∏ i ∈ T, (b i).2).2, inv_one]
  have hy : ((∏ i ∈ T, (b i).2 : K Γ n₄) : Γ) = 1 := by
    rw [hx, one_mul] at h; exact h
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_prod]; exact Subtype.ext hx
  · rw [Prod.snd_prod]; exact Subtype.ext hy

private lemma decomp (n₁ n₂ n₄ : ℕ) (h12 : Nat.Coprime n₁ n₂) (h14 : Nat.Coprime n₁ n₄)
    (h24 : Nat.Coprime n₂ n₄) (hN : ∀ γ : Γ, γ ^ (n₁ * n₂ * n₄) = 1) :
    ∃ Φ : Γ →* K Γ n₁ × K Γ n₂ × Unit × K Γ n₄, Function.Injective Φ ∧ Function.Surjective Φ ∧
      (∀ γ : Γ, γ ^ n₂ = 1 → (Φ γ).1 = 1 ∧ (Φ γ).2.2.2 = 1) ∧
      (∀ γ : Γ, γ ^ (n₁ * n₄) = 1 → (Φ γ).2.1 = 1) ∧
      (∀ x : K Γ n₂, (Φ x).2.1 = x) ∧
      (∀ γ : Γ, ∃ h : Γ, h ^ (n₁ * n₄) = 1 ∧ γ = ((Φ γ).2.1 : Γ) * h) := by
  obtain ⟨u₁, hu₁, hd₁⟩ := exists_idem (Nat.Coprime.mul_right h12 h14)
  obtain ⟨u₂, hu₂, hd₂⟩ := exists_idem (Nat.Coprime.mul_right h12.symm h24)
  obtain ⟨u₄, hu₄, hd₄⟩ := exists_idem (Nat.Coprime.mul_right h14.symm h24.symm)
  have hk₁ : ∀ γ : Γ, (γ ^ u₁) ^ n₁ = 1 := fun γ => by
    obtain ⟨c, rfl⟩ := hd₁
    rw [← pow_mul]; exact powOne_of_dvd (hN γ) ⟨c, by ring⟩
  have hk₂ : ∀ γ : Γ, (γ ^ u₂) ^ n₂ = 1 := fun γ => by
    obtain ⟨c, rfl⟩ := hd₂
    rw [← pow_mul]; exact powOne_of_dvd (hN γ) ⟨c, by ring⟩
  have hk₄ : ∀ γ : Γ, (γ ^ u₄) ^ n₄ = 1 := fun γ => by
    obtain ⟨c, rfl⟩ := hd₄
    rw [← pow_mul]; exact powOne_of_dvd (hN γ) ⟨c, by ring⟩
  have hsum : ∀ γ : Γ, γ ^ u₁ * γ ^ u₂ * γ ^ u₄ = γ := by
    intro γ
    have hm1 : u₁ + u₂ + u₄ ≡ 1 [MOD n₁] := by
      have b : u₂ ≡ 0 [MOD n₁] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_trans (dvd_mul_right n₁ n₄) hd₂)
      have c : u₄ ≡ 0 [MOD n₁] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_trans (dvd_mul_right n₁ n₂) hd₄)
      have := (hu₁.add b).add c
      rwa [add_zero, add_zero] at this
    have hm2 : u₁ + u₂ + u₄ ≡ 1 [MOD n₂] := by
      have a : u₁ ≡ 0 [MOD n₂] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_trans (dvd_mul_right n₂ n₄) hd₁)
      have c : u₄ ≡ 0 [MOD n₂] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_trans (dvd_mul_left n₂ n₁) hd₄)
      have := (a.add hu₂).add c
      rwa [zero_add, add_zero] at this
    have hm4 : u₁ + u₂ + u₄ ≡ 1 [MOD n₄] := by
      have a : u₁ ≡ 0 [MOD n₄] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_trans (dvd_mul_left n₄ n₂) hd₁)
      have b : u₂ ≡ 0 [MOD n₄] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_trans (dvd_mul_left n₄ n₁) hd₂)
      have := (a.add b).add hu₄
      rwa [add_zero, zero_add] at this
    have hm : u₁ + u₂ + u₄ ≡ 1 [MOD n₁ * n₂ * n₄] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.mul_left h14 h24)).mp
        ⟨(Nat.modEq_and_modEq_iff_modEq_mul h12).mp ⟨hm1, hm2⟩, hm4⟩
    rw [← pow_add, ← pow_add, pow_congr_modEq (hN γ) hm, pow_one]
  refine ⟨(proj n₁ u₁ hk₁).prod ((proj n₂ u₂ hk₂).prod ((1 : Γ →* Unit).prod (proj n₄ u₄ hk₄))),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro γ hγ
    have e1 : γ ^ u₁ = 1 :=
      congrArg (fun x : K Γ n₁ × K Γ n₂ × Unit × K Γ n₄ => ((x.1 : K Γ n₁) : Γ)) hγ
    have e2 : γ ^ u₂ = 1 :=
      congrArg (fun x : K Γ n₁ × K Γ n₂ × Unit × K Γ n₄ => ((x.2.1 : K Γ n₂) : Γ)) hγ
    have e4 : γ ^ u₄ = 1 :=
      congrArg (fun x : K Γ n₁ × K Γ n₂ × Unit × K Γ n₄ => ((x.2.2.2 : K Γ n₄) : Γ)) hγ
    calc γ = γ ^ u₁ * γ ^ u₂ * γ ^ u₄ := (hsum γ).symm
      _ = 1 := by rw [e1, e2, e4]; simp
  · rintro ⟨x₁, x₂, x₃, x₄⟩
    refine ⟨(x₁ : Γ) * (x₂ : Γ) * (x₄ : Γ), ?_⟩
    have a1 : (x₁ : Γ) ^ u₁ = x₁ := (pow_congr_modEq (mem_K.mp x₁.2) hu₁).trans (pow_one _)
    have a2 : (x₂ : Γ) ^ u₂ = x₂ := (pow_congr_modEq (mem_K.mp x₂.2) hu₂).trans (pow_one _)
    have a4 : (x₄ : Γ) ^ u₄ = x₄ := (pow_congr_modEq (mem_K.mp x₄.2) hu₄).trans (pow_one _)
    have b21 : (x₂ : Γ) ^ u₁ = 1 :=
      powOne_of_dvd (mem_K.mp x₂.2) (dvd_trans (dvd_mul_right n₂ n₄) hd₁)
    have b41 : (x₄ : Γ) ^ u₁ = 1 :=
      powOne_of_dvd (mem_K.mp x₄.2) (dvd_trans (dvd_mul_left n₄ n₂) hd₁)
    have b12 : (x₁ : Γ) ^ u₂ = 1 :=
      powOne_of_dvd (mem_K.mp x₁.2) (dvd_trans (dvd_mul_right n₁ n₄) hd₂)
    have b42 : (x₄ : Γ) ^ u₂ = 1 :=
      powOne_of_dvd (mem_K.mp x₄.2) (dvd_trans (dvd_mul_left n₄ n₁) hd₂)
    have b14 : (x₁ : Γ) ^ u₄ = 1 :=
      powOne_of_dvd (mem_K.mp x₁.2) (dvd_trans (dvd_mul_right n₁ n₂) hd₄)
    have b24 : (x₂ : Γ) ^ u₄ = 1 :=
      powOne_of_dvd (mem_K.mp x₂.2) (dvd_trans (dvd_mul_left n₂ n₁) hd₄)
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_)
      (Prod.ext (Subsingleton.elim _ _) (Subtype.ext ?_)))
    · show ((x₁ : Γ) * x₂ * x₄) ^ u₁ = x₁
      rw [mul_pow, mul_pow, a1, b21, b41, mul_one, mul_one]
    · show ((x₁ : Γ) * x₂ * x₄) ^ u₂ = x₂
      rw [mul_pow, mul_pow, b12, a2, b42, one_mul, mul_one]
    · show ((x₁ : Γ) * x₂ * x₄) ^ u₄ = x₄
      rw [mul_pow, mul_pow, b14, b24, a4, one_mul, one_mul]
  · intro γ hγ
    exact ⟨Subtype.ext (powOne_of_dvd hγ (dvd_trans (dvd_mul_right n₂ n₄) hd₁)),
      Subtype.ext (powOne_of_dvd hγ (dvd_trans (dvd_mul_left n₂ n₁) hd₄))⟩
  · intro γ hγ
    exact Subtype.ext (powOne_of_dvd hγ hd₂)
  · intro x
    exact Subtype.ext ((pow_congr_modEq (mem_K.mp x.2) hu₂).trans (pow_one _))
  · intro γ
    refine ⟨γ ^ u₁ * γ ^ u₄, ?_, ?_⟩
    · rw [mul_pow, powOne_of_dvd (hk₁ γ) (dvd_mul_right n₁ n₄),
        powOne_of_dvd (hk₄ γ) (dvd_mul_left n₄ n₁), one_mul]
    · show γ = γ ^ u₂ * (γ ^ u₁ * γ ^ u₄)
      calc γ = γ ^ u₁ * γ ^ u₂ * γ ^ u₄ := (hsum γ).symm
        _ = γ ^ u₂ * (γ ^ u₁ * γ ^ u₄) := by rw [mul_comm (γ ^ u₁) (γ ^ u₂), mul_assoc]

end grp

/-! ### Counting -/

/-- `Finset.mem_filter` with the decidability instance found by unification. -/
private lemma mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := @Finset.mem_filter α p inst s a

private lemma good_of_bad {α : Type} (s : Finset α) (p q : α → Prop) {hp : DecidablePred p}
    {hq : DecidablePred q} (δ : ℝ) (hbad : ((s.filter p).card : ℝ) ≤ δ * (s.card : ℝ))
    (hpq : ∀ x ∈ s, ¬ p x → q x) : (1 - δ) * (s.card : ℝ) ≤ ((s.filter q).card : ℝ) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) p
  have h2 : (s.filter fun x => ¬ p x).card ≤ (s.filter q).card :=
    Finset.card_le_card (fun x hx => by
      rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hpq x hx.1 hx.2⟩)
  have h1' : ((s.filter p).card : ℝ) + ((s.filter fun x => ¬ p x).card : ℝ) = s.card := by
    exact_mod_cast h1
  have h2' : ((s.filter fun x => ¬ p x).card : ℝ) ≤ (s.filter q).card := by exact_mod_cast h2
  linarith

private lemma restrict_card (C A : Finset ℕ) (hAC : A ⊆ C) (J : ℕ) (hJ : 1 ≤ J) (hC : 1 ≤ C.card)
    (𝔊 : Finset (Finset ℕ)) (hsub : ∀ P₀ ∈ 𝔊, P₀ ⊆ C ∧ P₀.card = J) (δ : ℝ)
    (hcard : (1 - δ) * ((C.powersetCard J).card : ℝ) ≤ (𝔊.card : ℝ)) :
    (1 - (δ + (A.card : ℝ) * (J : ℝ) / C.card)) * (((C \ A).powersetCard J).card : ℝ) ≤
      ((𝔊.filter fun P₀ => P₀ ⊆ C \ A).card : ℝ) := by
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hC
  have h2 : ∀ x ∈ A, ((C.powersetCard J).filter fun P₀ => x ∈ P₀).card ≤
      (C.card - 1).choose (J - 1) := by
    intro x hx
    have hxC := hAC hx
    calc ((C.powersetCard J).filter fun P₀ => x ∈ P₀).card
          ≤ ((C.erase x).powersetCard (J - 1)).card := by
          apply Finset.card_le_card_of_injOn (fun P₀ => P₀.erase x)
          · intro P₀ hP₀
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hP₀ ⊢
            exact ⟨Finset.erase_subset_erase x hP₀.1.1,
              by rw [Finset.card_erase_of_mem hP₀.2, hP₀.1.2]⟩
          · intro P₀ hP₀ P₁ hP₁ h
            simp only [Finset.mem_coe, Finset.mem_filter] at hP₀ hP₁
            change P₀.erase x = P₁.erase x at h
            rw [← Finset.insert_erase hP₀.2, h, Finset.insert_erase hP₁.2]
      _ = (C.card - 1).choose (J - 1) := by
          rw [Finset.card_powersetCard, Finset.card_erase_of_mem hxC]
  have h1 : (𝔊.filter fun P₀ => ¬ P₀ ⊆ C \ A) ⊆
      A.biUnion (fun x => (C.powersetCard J).filter fun P₀ => x ∈ P₀) := by
    intro P₀ hP₀
    rw [Finset.mem_filter] at hP₀
    obtain ⟨hP₀C, hP₀J⟩ := hsub P₀ hP₀.1
    obtain ⟨x, hxP, hxCA⟩ := Finset.not_subset.mp hP₀.2
    have hxA : x ∈ A := by
      by_contra h
      exact hxCA (Finset.mem_sdiff.mpr ⟨hP₀C hxP, h⟩)
    exact Finset.mem_biUnion.mpr ⟨x, hxA,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hP₀C, hP₀J⟩, hxP⟩⟩
  have hbad : ((𝔊.filter fun P₀ => ¬ P₀ ⊆ C \ A).card : ℝ) ≤
      (A.card : ℝ) * (((C.card - 1).choose (J - 1) : ℕ) : ℝ) := by
    have := (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum h2))
    rw [Finset.sum_const, smul_eq_mul] at this
    exact_mod_cast this
  have hid : (((C.card - 1).choose (J - 1) : ℕ) : ℝ) * C.card = J * (C.card.choose J : ℝ) := by
    obtain ⟨c, hc⟩ : ∃ c, C.card = c + 1 := ⟨C.card - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
    rw [hc, Nat.add_sub_cancel, Nat.add_sub_cancel]
    have h' : c.choose j * (c + 1) = (j + 1) * (c + 1).choose (j + 1) := by
      rw [Nat.mul_comm (c.choose j) (c + 1), Nat.add_one_mul_choose_eq,
        Nat.mul_comm ((c + 1).choose (j + 1))]
    exact_mod_cast h'
  have hAY : (A.card : ℝ) * J / C.card * (C.card.choose J : ℝ) =
      A.card * (((C.card - 1).choose (J - 1) : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_iff hCpos.ne']
    linear_combination (-(A.card : ℝ)) * hid
  have hsplit := Finset.card_filter_add_card_filter_not (s := 𝔊) (fun P₀ => P₀ ⊆ C \ A)
  have hsplit' : ((𝔊.filter fun P₀ => P₀ ⊆ C \ A).card : ℝ) +
      ((𝔊.filter fun P₀ => ¬ P₀ ⊆ C \ A).card : ℝ) = 𝔊.card := by exact_mod_cast hsplit
  have hUJ : (((C \ A).powersetCard J).card : ℝ) ≤ (C.card.choose J : ℝ) := by
    rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_choose J (Finset.card_le_card Finset.sdiff_subset)
  rw [Finset.card_powersetCard] at hcard
  have h0 : (0 : ℝ) ≤ (((C \ A).powersetCard J).card : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt 0 (1 - (δ + (A.card : ℝ) * (J : ℝ) / C.card)) with hpos | hneg
  · have := mul_le_mul_of_nonneg_left hUJ hpos
    linarith
  · have := mul_le_mul_of_nonneg_right hneg.le h0
    rw [zero_mul] at this
    exact this.trans (Nat.cast_nonneg _)

open Classical in
private lemma split_count (Ps U : Finset ℕ) (hPsU : Ps ⊆ U) (J' : ℕ) (hPs : Ps.card = J') (γ : ℝ)
    (hγ : 0 ≤ γ) (Q : Finset ℕ → Prop) [DecidablePred Q] :
    (((Ps.powerset.filter Q).card : ℕ) : ℝ) ≤
      ((((U.powerset.filter fun T => (1 / 2 - γ) * (J' : ℝ) ≤ T.card ∧
          (T.card : ℝ) ≤ (1 / 2 + γ) * J' ∧ Q T).filter fun T => T ⊆ Ps).card : ℕ) : ℝ) +
        2 * ((2 : ℝ) ^ J' * Real.exp (-2 * γ ^ 2 * J')) := by
  subst hPs
  have hL := LarsenShiftedCarmichael.p246d_hoeff Ps γ hγ
  have hHi : (Ps.powerset.filter fun T => (1 / 2 + γ) * (Ps.card : ℝ) < T.card).card ≤
      (Ps.powerset.filter fun S => (S.card : ℝ) < (1 / 2 - γ) * Ps.card).card := by
    apply Finset.card_le_card_of_injOn (fun T => Ps \ T)
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hT.1, Nat.cast_sub (Finset.card_le_card hT.1)]
      linarith [hT.2]
    · intro T₁ hT₁ T₂ hT₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
      change Ps \ T₁ = Ps \ T₂ at h
      rw [← Finset.sdiff_sdiff_eq_self hT₁.1, h, Finset.sdiff_sdiff_eq_self hT₂.1]
  have hcover : Ps.powerset.filter Q ⊆
      (((U.powerset.filter fun T => (1 / 2 - γ) * (Ps.card : ℝ) ≤ T.card ∧
          (T.card : ℝ) ≤ (1 / 2 + γ) * Ps.card ∧ Q T).filter fun T => T ⊆ Ps) ∪
        (Ps.powerset.filter fun S => (S.card : ℝ) < (1 / 2 - γ) * Ps.card)) ∪
        (Ps.powerset.filter fun T => (1 / 2 + γ) * (Ps.card : ℝ) < T.card) := by
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
    by_cases h1 : (T.card : ℝ) < (1 / 2 - γ) * Ps.card
    · exact Or.inl (Or.inr ⟨hT.1, h1⟩)
    by_cases h2 : (1 / 2 + γ) * (Ps.card : ℝ) < T.card
    · exact Or.inr ⟨hT.1, h2⟩
    exact Or.inl (Or.inl ⟨⟨hT.1.trans hPsU, not_lt.mp h1, not_lt.mp h2, hT.2⟩, hT.1⟩)
  have h3 := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h3' := (Nat.cast_le (α := ℝ)).mpr h3
  push_cast at h3'
  have hHi' := (Nat.cast_le (α := ℝ)).mpr hHi
  linarith

open Classical in
private lemma count_step {G₁ G₂ G₃ H : Type} [CommGroup G₁] [CommGroup G₂] [CommGroup G₃] [CommGroup H]
    [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype H] (U : Finset ℕ)
    (a' : ℕ → G₁ × G₂ × G₃ × H) (lam : ℕ) (hlam : 2 ≤ lam) (J' : ℕ) (hJJ' : lam ^ 10 ≤ J')
    (g' : G₁ × G₂ × G₃ × H) (hg' : g'.1 = 1 ∧ g'.2.2.2 = 1) (hG₃ : ∀ x : G₃, x = 1)
    (𝔊 : Finset (Finset ℕ)) (hsub : ∀ P₀ ∈ 𝔊, P₀ ⊆ U ∧ P₀.card = lam ^ 10) (δ : ℝ)
    (hcard : (1 - δ) * ((U.powersetCard (lam ^ 10)).card : ℝ) ≤ (𝔊.card : ℝ))
    (hL15 : ∀ P₀ ∈ 𝔊, ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∃ x : G₂, χ (1, x, 1, 1) ≠ 1) →
      ∏ p ∈ P₀, ‖1 + χ (a' p)‖ / 2 ≤ Real.exp (-(lam : ℝ) ^ 5))
    (hM2 : ∀ (m : ℕ) (b : Fin m → G₁ × H), 2 * (lam : ℝ) ^ 2 ≤ (m : ℝ) →
      (2 : ℝ) ^ m / (m : ℝ) ^ ((lam : ℝ) ^ 2 + 1) ≤
        (((Finset.univ : Finset (Fin m)).powerset.filter fun T => ∏ i ∈ T, b i = 1).card : ℝ))
    (c : ℝ) (hc : c ≤ (Fintype.card G₂ : ℝ)⁻¹)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1 / 4)
    (hJ'U : (1 / 2 + γ) * (J' : ℝ) ≤ (U.card : ℝ) / 2)
    (hM : Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' +
        2 * Real.exp (-2 * γ ^ 2 * J') ≤ c * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1)) :
    (1 - δ) * ((U.card.choose ⌈(1 / 2 - γ) * (J' : ℝ)⌉₊ : ℕ) : ℝ) *
        (c * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) -
          (Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' +
            2 * Real.exp (-2 * γ ^ 2 * J'))) ≤
      (((U.powerset.filter fun T => (1 / 2 - γ) * (J' : ℝ) ≤ T.card ∧
          (T.card : ℝ) ≤ (1 / 2 + γ) * J' ∧ ∏ p ∈ T, a' p = g').card : ℕ) : ℝ) := by
  have hlamR : (2 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hJ'U' : J' ≤ U.card := by
    have h1 : (0 : ℝ) ≤ γ * J' := mul_nonneg hγ.le (Nat.cast_nonneg _)
    have h2 : (J' : ℝ) ≤ U.card := by linarith
    exact_mod_cast h2
  have hF : ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∀ x : G₂, χ (1, x, 1, 1) = 1) →
      (∃ x : G₃, χ (1, 1, x, 1) ≠ 1) →
      ∀ p ∈ U, ‖1 + χ (a' p)‖ / 2 ≤ Real.cos (1 / (2 * (lam : ℝ) ^ 2)) := by
    rintro χ - ⟨x, hx⟩
    rw [hG₃ x] at hx
    exact absurd (map_one χ) hx
  have hcard3 : Fintype.card G₃ = 1 := Fintype.card_eq_one_iff.mpr ⟨1, hG₃⟩
  have h49 := LarsenShiftedCarmichael.lemma_4_9_count U a' (lam : ℝ) hlamR (lam ^ 10) J'
    (Nat.cast_pow lam 10) hJJ' hJ'U' g' hg' 𝔊 hsub δ hcard hL15 hF hM2
  have hrp : (J' : ℝ) ^ ((lam : ℝ) ^ 2 + 1) = (J' : ℝ) ^ (lam ^ 2 + 1) := by
    rw [show ((lam : ℝ) ^ 2 + 1) = ((lam ^ 2 + 1 : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one], Real.rpow_natCast]
  have hdiv : (2 : ℝ) ^ J' / (J' : ℝ) ^ (lam ^ 2 + 1) = 2 ^ J' * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) := by
    rw [inv_pow, div_eq_mul_inv]
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = c * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) -
      (Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' +
        2 * Real.exp (-2 * γ ^ 2 * J')) := ⟨_, rfl⟩
  rw [← hBdef]
  have hB0 : 0 ≤ B := by rw [hBdef]; linarith
  have h2pos : (0 : ℝ) < 2 ^ J' := by positivity
  have hZsub : ∀ T ∈ (U.powerset.filter fun T => (1 / 2 - γ) * (J' : ℝ) ≤ T.card ∧
      (T.card : ℝ) ≤ (1 / 2 + γ) * J' ∧ ∏ p ∈ T, a' p = g'),
      T ⊆ U ∧ (1 / 2 - γ) * (J' : ℝ) ≤ (T.card : ℝ) ∧ (T.card : ℝ) ≤ (1 / 2 + γ) * (J' : ℝ) := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    exact ⟨hT.1, hT.2.1, hT.2.2.1⟩
  have h410 := LarsenShiftedCarmichael.lemma_4_10_double U J' γ hγ hγ' hJ'U _ hZsub
    ((2 : ℝ) ^ J' * B) δ (mul_nonneg h2pos.le hB0)
    (good_of_bad _ _ _ δ h49 (by
      intro Ps hPs hnot
      simp only [gt_iff_lt, not_lt] at hnot
      rw [hrp, Finset.card_univ, Finset.card_univ, hcard3, Nat.cast_one, mul_one,
        hdiv] at hnot
      obtain ⟨hPsU, hPsJ⟩ := Finset.mem_powersetCard.mp hPs
      have hsplit := split_count Ps U hPsU J' hPsJ γ hγ.le (fun T => ∏ p ∈ T, a' p = g')
      have hX : (0 : ℝ) ≤ 2 ^ J' * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) := by positivity
      have hcX := mul_le_mul_of_nonneg_right hc hX
      show (2 : ℝ) ^ J' * B ≤ _
      rw [hBdef]
      linarith))
  rw [mul_div_assoc, mul_div_cancel_left₀ _ h2pos.ne'] at h410
  exact h410

end P246fAbscount

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_abscount {Γ : Type} [CommGroup Γ] [Fintype Γ] (n₁ n₂ n₄ : ℕ)
    (h12 : Nat.Coprime n₁ n₂) (h14 : Nat.Coprime n₁ n₄) (h24 : Nat.Coprime n₂ n₄)
    (hN : ∀ γ : Γ, γ ^ (n₁ * n₂ * n₄) = 1)
    (a : ℕ → Γ) (C A : Finset ℕ) (hAC : A ⊆ C) (g : Γ) (hg : g ^ n₂ = 1)
    (lam m₁ : ℕ) (hlam : 2 ≤ lam)
    (hm₁ : ∀ γ : Γ, γ ^ (n₁ * n₄) = 1 → γ ^ m₁ = 1) (hcop : Nat.Coprime n₂ m₁)
    (hDav : ∀ (m : ℕ) (b : Fin m → Γ), (∀ i, b i ^ (n₁ * n₄) = 1) → 2 * lam ^ 2 ≤ m →
      (2 : ℝ) ^ m / (m : ℝ) ^ (lam ^ 2 + 1) ≤
        ((((Finset.univ : Finset (Fin m)).powerset.filter fun T => ∏ i ∈ T, b i = 1).card : ℕ) : ℝ))
    (n : ℕ) (D R η : ℝ) (hn : 1 ≤ n) (hnC : n ≤ C.card) (hD : 1 ≤ D) (hR : 1 ≤ R)
    (hnDη : (n : ℝ) / D + η ≤ 1) (hlamR : 4 * (n : ℝ) * m₁ * R ≤ (lam : ℝ) ^ 2)
    (hNC : ∀ ξ : Γ →* ℂ, (∀ γ : Γ, γ ^ (n₁ * n₄) = 1 → ξ γ = 1) → ξ ≠ 1 → ∀ s : ℕ, s.Prime →
      (s : ℝ) < R → ξ ^ s = 1 → (C.card : ℝ) ≤ D * ((C.filter fun p : ℕ => ξ (a p) ≠ 1).card : ℝ))
    (hCov : ∀ S : Finset Γ, (∀ γ ∈ S, γ ^ n₂ = 1) →
      R * (S.card : ℝ) ≤ ((Finset.univ.filter fun γ : Γ => γ ^ n₂ = 1).card : ℝ) →
      (((C.powersetCard n).filter fun T =>
          ∃ s ∈ S, ∃ h : Γ, h ^ (n₁ * n₄) = 1 ∧ ∏ p ∈ T, a p = s * h).card : ℝ) ≤
        η * (C.card.choose n : ℝ))
    (m : ℕ) (hmJ : m ≤ lam ^ 10)
    (hcosm : Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ m ≤ Real.exp (-(lam : ℝ) ^ 5))
    (δ : ℝ) (hδ : (Fintype.card Γ : ℝ) * ((lam ^ 10).choose m : ℝ) * (1 - 1 / D) ^ (lam ^ 10 - m) ≤ δ)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1 / 4) (J' : ℕ) (hJJ' : lam ^ 10 ≤ J')
    (hJ'U : (1 / 2 + γ) * (J' : ℝ) ≤ ((C \ A).card : ℝ) / 2)
    (hM : Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' +
        2 * Real.exp (-2 * γ ^ 2 * J') ≤ (Fintype.card Γ : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1)) :
    (1 - (δ + (A.card : ℝ) * ((lam ^ 10 : ℕ) : ℝ) / C.card)) *
        (((C \ A).card.choose ⌈(1 / 2 - γ) * (J' : ℝ)⌉₊ : ℕ) : ℝ) *
        ((Fintype.card Γ : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) -
          (Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' +
            2 * Real.exp (-2 * γ ^ 2 * J'))) ≤
      ((((C \ A).powerset.filter fun T => (1 / 2 - γ) * (J' : ℝ) ≤ T.card ∧
          (T.card : ℝ) ≤ (1 / 2 + γ) * J' ∧ ∏ p ∈ T, a p = g).card : ℕ) : ℝ) := by
  obtain ⟨Φ, hinj, hsurj, hΦg, hΦ14, hΦ2, hΦdec⟩ := P246fAbscount.decomp n₁ n₂ n₄ h12 h14 h24 hN
  have hlam1 : 1 ≤ lam ^ 10 := pow_pos (show 0 < lam by omega) 10
  have hC1 : 1 ≤ C.card := le_trans hn hnC
  have hm1' := P246fAbscount.hm1_prod (Γ := Γ) n₁ n₂ n₄ m₁ hm₁
  have hcop' : Nat.Coprime (Fintype.card (P246fAbscount.K Γ n₂)) m₁ :=
    P246fAbscount.coprime_card_K n₂ m₁ hcop
  have hNC' : ∀ ξ : P246fAbscount.K Γ n₂ →* ℂ, ξ ≠ 1 → ∀ s : ℕ, s.Prime → (s : ℝ) < R →
      ξ ^ s = 1 → (C.card : ℝ) ≤ D * ((C.filter fun p => ξ (Φ (a p)).2.1 ≠ 1).card : ℝ) := by
    intro ξ hξ s hs hsR hξs
    have key := hNC (ξ.comp ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp Φ)))
      (fun γ hγ => by
        show ξ (Φ γ).2.1 = 1
        rw [hΦ14 γ hγ, map_one])
      (fun h => hξ (by
        ext x
        have := DFunLike.congr_fun h (x : Γ)
        change ξ (Φ (x : Γ)).2.1 = 1 at this
        rw [hΦ2 x] at this
        simpa using this))
      s hs hsR
      (by
        ext γ
        rw [MonoidHom.pow_apply, MonoidHom.one_apply]
        change (ξ (Φ γ).2.1) ^ s = 1
        rw [← MonoidHom.pow_apply, hξs, MonoidHom.one_apply])
    exact key
  have hδ' : (Fintype.card (P246fAbscount.K Γ n₁ × P246fAbscount.K Γ n₂ × Unit ×
      P246fAbscount.K Γ n₄) : ℝ) * ((lam ^ 10).choose m : ℝ) * (1 - 1 / D) ^ (lam ^ 10 - m) ≤ δ := by
    refine le_trans ?_ hδ
    have h0 : (0 : ℝ) ≤ 1 - 1 / D := by
      have : 1 / D ≤ 1 := by rw [div_le_one (by linarith)]; exact hD
      linarith
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 _)
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Fintype.card_le_of_surjective Φ hsurj
  obtain ⟨𝔊, h𝔊sub, h𝔊card, hL15⟩ := LarsenShiftedCarmichael.p246x_f12a C (fun p => Φ (a p))
    (lam : ℝ) (lam ^ 10) m₁ n m D R η δ hm1' hcop' hn hnC hD hR hnDη hlamR hNC' (by
        intro S hS
        have hS1 : ∀ γ ∈ S.map (Function.Embedding.subtype _), γ ^ n₂ = 1 := by
          intro γ hγ
          obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hγ
          exact P246fAbscount.mem_K.mp x.2
        have hS2 : R * ((S.map (Function.Embedding.subtype _)).card : ℝ) ≤
            ((Finset.univ.filter fun γ : Γ => γ ^ n₂ = 1).card : ℝ) := by
          rw [Finset.card_map, ← P246fAbscount.card_K]; exact hS
        refine le_trans ?_ (hCov _ hS1 hS2)
        exact_mod_cast Finset.card_le_card (fun T hT => by
          rw [P246fAbscount.mem_filter'] at hT ⊢
          refine ⟨hT.1, ?_⟩
          obtain ⟨h, hh, hx⟩ := hΦdec (∏ p ∈ T, a p)
          refine ⟨((Φ (∏ p ∈ T, a p)).2.1 : Γ),
            Finset.mem_map.mpr ⟨(Φ (∏ p ∈ T, a p)).2.1, ?_, rfl⟩, h, hh, hx⟩
          rw [map_prod, Prod.snd_prod, Prod.fst_prod]
          exact hT.2)) hmJ hcosm hδ'
  have hcard' := P246fAbscount.restrict_card C A hAC (lam ^ 10) hlam1 hC1 𝔊 h𝔊sub δ h𝔊card
  have hcardK2 : 0 < Fintype.card (P246fAbscount.K Γ n₂) := Fintype.card_pos
  have hcardK2le : Fintype.card (P246fAbscount.K Γ n₂) ≤ Fintype.card Γ :=
    Fintype.card_le_of_injective (fun x : P246fAbscount.K Γ n₂ => (x : Γ)) Subtype.val_injective
  have hc : (Fintype.card Γ : ℝ)⁻¹ ≤ (Fintype.card (P246fAbscount.K Γ n₂) : ℝ)⁻¹ :=
    inv_anti₀ (by exact_mod_cast hcardK2) (by exact_mod_cast hcardK2le)
  have hres := P246fAbscount.count_step (C \ A) (fun p => Φ (a p)) lam hlam J' hJJ' (Φ g)
    (hΦg g hg) (fun _ => Subsingleton.elim _ _) (𝔊.filter fun P₀ => P₀ ⊆ C \ A)
    (fun P₀ hP₀ => ⟨(Finset.mem_filter.mp hP₀).2, (h𝔊sub P₀ (Finset.mem_filter.mp hP₀).1).2⟩)
    _ hcard' (fun P₀ hP₀ => hL15 P₀ (Finset.mem_filter.mp hP₀).1) (by
        intro k b hk
        have hk' : 2 * lam ^ 2 ≤ k := by exact_mod_cast hk
        have h := hDav k (fun i => ((b i).1 : Γ) * ((b i).2 : Γ)) (fun i => by
          rw [mul_pow, P246fAbscount.powOne_of_dvd (P246fAbscount.mem_K.mp (b i).1.2)
              (dvd_mul_right n₁ n₄),
            P246fAbscount.powOne_of_dvd (P246fAbscount.mem_K.mp (b i).2.2) (dvd_mul_left n₄ n₁),
            one_mul]) hk'
        rw [show ((lam : ℝ) ^ 2 + 1) = ((lam ^ 2 + 1 : ℕ) : ℝ) by
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one], Real.rpow_natCast]
        refine h.trans ?_
        exact_mod_cast Finset.card_le_card (fun T hT => by
          rw [P246fAbscount.mem_filter'] at hT ⊢
          exact ⟨hT.1, P246fAbscount.prod_pair_eq_one h14 T b hT.2⟩)) _ hc γ hγ hγ' hJ'U hM
  refine hres.trans ?_
  exact_mod_cast Finset.card_le_card (fun T hT => by
    rw [P246fAbscount.mem_filter'] at hT ⊢
    refine ⟨hT.1, hT.2.1, hT.2.2.1, ?_⟩
    have h := hT.2.2.2
    change ∏ p ∈ T, Φ (a p) = Φ g at h
    rw [← map_prod Φ a T] at h
    exact hinj h)
