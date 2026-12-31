/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_assemble`, Prove2Me theorem 8924baf0-98d1-54dd-a506-7830051c0072
  https://prove2.me/theorems/8924baf0-98d1-54dd-a506-7830051c0072
Submission 79bf2870-5de0-4fbc-85a7-0968146ea311 by vincentmele,
  submitted 2026-12-30 04:47 UTC, accepted 2026-12-30 04:48 UTC.
Statement by vincentmele, published 2026-12-30 04:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_assemble`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
/-! Assembly of seeds. For `T₁ ∈ Z₁`, `T₂ ∈ Z₂` put `S := A₁ ∪ A₂ ∪ T₁ ∪ T₂` (a disjoint union of primes) and
`N := ∏_{p ∈ S} p`. Then `N` is squarefree with `primeFactors N = S`, `N ≤ X`, `N` is prime to `2|b|mq₀` (every
prime of `S` exceeds `2, |b|, m, q₀`), `|S| ≡ 2 + 0 + 0 + 0 (mod ℓ₀)`, and for `p ∈ C_j`, `p − a = d k_j ∣ k_j L_j`
while `N ≡ τ (mod k_j)` (the primes of `C_j` are `≡ a (mod k_j)`, and an even number of them when `a = −1`) and
`N ≡ τ (mod L_j)`, so `N ≡ τ (mod k_j L_j)` and `mN ≡ mτ ≡ b (mod k_j L_j)`. The map `(T₁, T₂) ↦ N` is injective on
`Z₁ × Z₂` (`T₁ = (S ∩ C₁) \ A₁`, `T₂ = (S ∩ C₂) \ A₂`), so `|Z₁||Z₂|` is at most the number of seeds. -/

namespace P246fAssemble

/-- A product of primes `p = d k + a` (`a = ±1`) is `≡ 1 (mod k)`, when there is an even number of them if
`a = −1`. -/
private lemma prod_modEq_one {k L : ℕ} {a : ℤ} (ha : a = 1 ∨ a = -1) {C s : Finset ℕ} (hs : s ⊆ C)
    (hC : ∀ p ∈ C, ∃ d : ℕ, d ∣ L ∧ (p : ℤ) = d * k + a) (hev : a = -1 → Even s.card) :
    (∏ p ∈ s, p) ≡ 1 [MOD k] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, Nat.cast_prod]
  have hp : ∀ p ∈ s, ((p : ℕ) : ZMod k) = ((a : ℤ) : ZMod k) := by
    intro p hp
    obtain ⟨d, -, hd⟩ := hC p (hs hp)
    have h1 : (((p : ℕ) : ℤ) : ZMod k) = ((a : ℤ) : ZMod k) := by
      rw [hd]
      simp
    rw [← h1, Int.cast_natCast]
  rw [Finset.prod_congr rfl hp, Finset.prod_const]
  rcases ha with rfl | rfl
  · simp
  · rw [Int.cast_neg, Int.cast_one]
    exact (hev rfl).neg_one_pow

private lemma even_of_modEq {n c ℓ : ℕ} (h : n ≡ c [MOD ℓ]) (hℓ : Even ℓ) (hc : Even c) : Even n := by
  have h2 : n ≡ c [MOD 2] := Nat.ModEq.of_dvd (even_iff_two_dvd.1 hℓ) h
  rw [Nat.even_iff] at hc ⊢
  unfold Nat.ModEq at h2
  omega

private lemma dvd_of_modEq {a b : ℤ} {m k L τ N p : ℕ} (hN : N ≡ τ [MOD k * L])
    (hτ : (m : ℤ) * τ ≡ b [ZMOD ((k * L : ℕ) : ℤ)]) (hp : ∃ d : ℕ, d ∣ L ∧ (p : ℤ) = d * k + a) :
    ((p : ℤ) - a) ∣ ((m : ℤ) * N - b) := by
  obtain ⟨d, hdL, hd⟩ := hp
  have h1 : (m : ℤ) * N ≡ b [ZMOD ((k * L : ℕ) : ℤ)] :=
    ((Int.natCast_modEq_iff.2 hN).mul_left (m : ℤ)).trans hτ
  have h2 : ((k * L : ℕ) : ℤ) ∣ (m : ℤ) * N - b := h1.symm.dvd
  have h3 : ((p : ℤ) - a) = ((d * k : ℕ) : ℤ) := by
    rw [hd]
    push_cast
    ring
  rw [h3]
  refine dvd_trans ?_ h2
  refine Int.natCast_dvd_natCast.2 ?_
  rw [mul_comm k L]
  exact mul_dvd_mul_right hdL k

private lemma recover1 {A₁ A₂ T₁ T₂ C₁ C₂ : Finset ℕ} (hC : Disjoint C₁ C₂) (hA₂ : A₂ ⊆ C₂)
    (hT₁ : T₁ ⊆ C₁ \ A₁) (hT₂ : T₂ ⊆ C₂ \ A₂) : ((A₁ ∪ A₂ ∪ T₁ ∪ T₂) ∩ C₁) \ A₁ = T₁ := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨⟨((h | h) | h) | h, hx1⟩, hxA⟩
    · exact absurd h hxA
    · exact absurd (hA₂ h) (Finset.disjoint_left.1 hC hx1)
    · exact h
    · exact absurd (Finset.mem_sdiff.1 (hT₂ h)).1 (Finset.disjoint_left.1 hC hx1)
  · intro h
    have h' := Finset.mem_sdiff.1 (hT₁ h)
    exact ⟨⟨Or.inl (Or.inr h), h'.1⟩, h'.2⟩

private lemma recover2 {A₁ A₂ T₁ T₂ C₁ C₂ : Finset ℕ} (hC : Disjoint C₁ C₂) (hA₁ : A₁ ⊆ C₁)
    (hT₁ : T₁ ⊆ C₁ \ A₁) (hT₂ : T₂ ⊆ C₂ \ A₂) : ((A₁ ∪ A₂ ∪ T₁ ∪ T₂) ∩ C₂) \ A₂ = T₂ := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨⟨((h | h) | h) | h, hx2⟩, hxA⟩
    · exact absurd (hA₁ h) (Finset.disjoint_right.1 hC hx2)
    · exact absurd h hxA
    · exact absurd (Finset.mem_sdiff.1 (hT₁ h)).1 (Finset.disjoint_right.1 hC hx2)
    · exact h
  · intro h
    have h' := Finset.mem_sdiff.1 (hT₂ h)
    exact ⟨⟨Or.inr h, h'.1⟩, h'.2⟩

end P246fAssemble

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_assemble (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0) (m q₀ : ℕ) (hm : 0 < m) (hq₀ : 0 < q₀)
    (a₀ : ℤ) (ℓ₀ : ℕ) (hpar : a = -1 → Even ℓ₀)
    (L₁ L₂ k₁ k₂ τ : ℕ) (hk₁ : Nat.Coprime k₁ L₁) (hk₂ : Nat.Coprime k₂ L₂)
    (hτ₁ : (m : ℤ) * τ ≡ b [ZMOD ((k₁ * L₁ : ℕ) : ℤ)]) (hτ₂ : (m : ℤ) * τ ≡ b [ZMOD ((k₂ * L₂ : ℕ) : ℤ)])
    (C₁ C₂ : Finset ℕ) (hC : Disjoint C₁ C₂)
    (hC₁ : ∀ p ∈ C₁, p.Prime ∧ b.natAbs < p ∧ m < p ∧ q₀ < p ∧ 2 < p ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
      ∃ d : ℕ, d ∣ L₁ ∧ (p : ℤ) = d * k₁ + a)
    (hC₂ : ∀ p ∈ C₂, p.Prime ∧ b.natAbs < p ∧ m < p ∧ q₀ < p ∧ 2 < p ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
      ∃ d : ℕ, d ∣ L₂ ∧ (p : ℤ) = d * k₂ + a)
    (A₁ A₂ : Finset ℕ) (hA₁ : A₁ ⊆ C₁) (hA₂ : A₂ ⊆ C₂)
    (hA₁L : (∏ p ∈ A₁, p) ≡ 1 [MOD L₁] ∧ (∏ p ∈ A₁, p) ≡ τ [MOD L₂] ∧ A₁.card ≡ 2 [MOD ℓ₀])
    (hA₂L : (∏ p ∈ A₂, p) ≡ τ [MOD L₁] ∧ (∏ p ∈ A₂, p) ≡ 1 [MOD L₂] ∧ A₂.card ≡ 0 [MOD ℓ₀])
    (Z₁ Z₂ : Finset (Finset ℕ))
    (hZ₁ : ∀ T ∈ Z₁, T ⊆ C₁ \ A₁ ∧ (∏ p ∈ T, p) ≡ 1 [MOD L₁ * L₂] ∧
      (∏ p ∈ A₁, p) * (∏ p ∈ T, p) ≡ τ [MOD k₂] ∧ T.card ≡ 0 [MOD ℓ₀])
    (hZ₂ : ∀ T ∈ Z₂, T ⊆ C₂ \ A₂ ∧ (∏ p ∈ T, p) ≡ 1 [MOD L₁ * L₂] ∧
      (∏ p ∈ A₂, p) * (∏ p ∈ T, p) ≡ τ [MOD k₁] ∧ T.card ≡ 0 [MOD ℓ₀])
    (X : ℝ) (hX : ∀ T₁ ∈ Z₁, ∀ T₂ ∈ Z₂, ((∏ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂, p : ℕ) : ℝ) ≤ X) :
    ((Z₁.card * Z₂.card : ℕ) : ℝ) ≤ (LarsenShiftedCarmichael.seedCount a b m q₀ a₀ ℓ₀ X : ℝ) := by
  -- every element of `S` lies in `C₁` or `C₂`
  have hSC : ∀ T₁ ∈ Z₁, ∀ T₂ ∈ Z₂, ∀ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂, p ∈ C₁ ∨ p ∈ C₂ := by
    intro T₁ hT₁ T₂ hT₂ p hp
    simp only [Finset.mem_union] at hp
    rcases hp with ((h | h) | h) | h
    · exact Or.inl (hA₁ h)
    · exact Or.inr (hA₂ h)
    · exact Or.inl (Finset.mem_sdiff.1 ((hZ₁ T₁ hT₁).1 h)).1
    · exact Or.inr (Finset.mem_sdiff.1 ((hZ₂ T₂ hT₂).1 h)).1
  have hSP : ∀ T₁ ∈ Z₁, ∀ T₂ ∈ Z₂, ∀ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂,
      p.Prime ∧ b.natAbs < p ∧ m < p ∧ q₀ < p ∧ 2 < p ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] := by
    intro T₁ hT₁ T₂ hT₂ p hp
    rcases hSC T₁ hT₁ T₂ hT₂ p hp with h | h
    · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hC₁ p h
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hC₂ p h
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hpf : ∀ T₁ ∈ Z₁, ∀ T₂ ∈ Z₂,
      (∏ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂, p).primeFactors = A₁ ∪ A₂ ∪ T₁ ∪ T₂ := by
    intro T₁ hT₁ T₂ hT₂
    exact Nat.primeFactors_prod (fun p hp => (hSP T₁ hT₁ T₂ hT₂ p hp).1)
  -- each `N` is a seed
  have hmem : ∀ T₁ ∈ Z₁, ∀ T₂ ∈ Z₂,
      (∏ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂, p) ∈ {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ X ∧
        Nat.Coprime N (2 * b.natAbs * m * q₀) ∧ N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
        ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - a) ∣ ((m : ℤ) * N - b)} := by
    intro T₁ hT₁ T₂ hT₂
    obtain ⟨hT₁s, hT₁L, hT₁k, hT₁c⟩ := hZ₁ T₁ hT₁
    obtain ⟨hT₂s, hT₂L, hT₂k, hT₂c⟩ := hZ₂ T₂ hT₂
    have hT₁C : T₁ ⊆ C₁ := hT₁s.trans Finset.sdiff_subset
    have hT₂C : T₂ ⊆ C₂ := hT₂s.trans Finset.sdiff_subset
    have d12 : Disjoint A₁ A₂ := hC.mono hA₁ hA₂
    have d3 : Disjoint (A₁ ∪ A₂) T₁ := Finset.disjoint_union_left.2
      ⟨Finset.disjoint_sdiff.mono_right hT₁s, hC.symm.mono hA₂ hT₁C⟩
    have d4 : Disjoint (A₁ ∪ A₂ ∪ T₁) T₂ := Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨hC.mono hA₁ hT₂C, Finset.disjoint_sdiff.mono_right hT₂s⟩,
        hC.mono hT₁C hT₂C⟩
    have hprod : (∏ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂, p) =
        (∏ p ∈ A₁, p) * (∏ p ∈ A₂, p) * (∏ p ∈ T₁, p) * (∏ p ∈ T₂, p) := by
      rw [Finset.prod_union d4, Finset.prod_union d3, Finset.prod_union d12]
    have hev : a = -1 → Even A₁.card ∧ Even T₁.card ∧ Even A₂.card ∧ Even T₂.card := by
      intro h
      have hℓ := hpar h
      exact ⟨P246fAssemble.even_of_modEq hA₁L.2.2 hℓ ⟨1, rfl⟩, P246fAssemble.even_of_modEq hT₁c hℓ ⟨0, rfl⟩,
        P246fAssemble.even_of_modEq hA₂L.2.2 hℓ ⟨0, rfl⟩, P246fAssemble.even_of_modEq hT₂c hℓ ⟨0, rfl⟩⟩
    have hre : (∏ p ∈ A₁, p) * (∏ p ∈ A₂, p) * (∏ p ∈ T₁, p) * (∏ p ∈ T₂, p) =
        (∏ p ∈ A₁, p) * (∏ p ∈ T₁, p) * ((∏ p ∈ A₂, p) * (∏ p ∈ T₂, p)) := by ring
    have hC₁d : ∀ p ∈ C₁, ∃ d : ℕ, d ∣ L₁ ∧ (p : ℤ) = d * k₁ + a :=
      fun p hp => (hC₁ p hp).2.2.2.2.2.2
    have hC₂d : ∀ p ∈ C₂, ∃ d : ℕ, d ∣ L₂ ∧ (p : ℤ) = d * k₂ + a :=
      fun p hp => (hC₂ p hp).2.2.2.2.2.2
    -- the four congruences
    have hNk₁ : (∏ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂, p) ≡ τ [MOD k₁] := by
      have e1 := P246fAssemble.prod_modEq_one (k := k₁) (L := L₁) ha hA₁ hC₁d (fun h => (hev h).1)
      have e3 := P246fAssemble.prod_modEq_one (k := k₁) (L := L₁) ha hT₁C hC₁d (fun h => (hev h).2.1)
      have := (e1.mul e3).mul hT₂k
      rw [hprod, hre]
      simp only [one_mul] at this
      exact this
    have hNk₂ : (∏ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂, p) ≡ τ [MOD k₂] := by
      have e2 := P246fAssemble.prod_modEq_one (k := k₂) (L := L₂) ha hA₂ hC₂d (fun h => (hev h).2.2.1)
      have e4 := P246fAssemble.prod_modEq_one (k := k₂) (L := L₂) ha hT₂C hC₂d (fun h => (hev h).2.2.2)
      have := hT₁k.mul (e2.mul e4)
      rw [hprod, hre]
      simp only [mul_one] at this
      exact this
    have hNL₁ : (∏ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂, p) ≡ τ [MOD L₁] := by
      have := ((hA₁L.1.mul hA₂L.1).mul (hT₁L.of_mul_right L₂)).mul (hT₂L.of_mul_right L₂)
      rw [hprod]
      simp only [one_mul, mul_one] at this
      exact this
    have hNL₂ : (∏ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂, p) ≡ τ [MOD L₂] := by
      have := ((hA₁L.2.1.mul hA₂L.2.1).mul (hT₁L.of_mul_left L₁)).mul (hT₂L.of_mul_left L₁)
      rw [hprod]
      simp only [mul_one] at this
      exact this
    have hN₁ := (Nat.modEq_and_modEq_iff_modEq_mul hk₁).1 ⟨hNk₁, hNL₁⟩
    have hN₂ := (Nat.modEq_and_modEq_iff_modEq_mul hk₂).1 ⟨hNk₂, hNL₂⟩
    refine ⟨?_, hX T₁ hT₁ T₂ hT₂, ?_, ?_, ?_⟩
    · -- squarefree
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro p hp q hq hpq
        exact Nat.coprime_iff_isRelPrime.1
          ((Nat.coprime_primes (hSP T₁ hT₁ T₂ hT₂ p hp).1 (hSP T₁ hT₁ T₂ hT₂ q hq).1).2 hpq)
      · intro p hp
        exact (hSP T₁ hT₁ T₂ hT₂ p hp).1.prime.squarefree
    · -- coprime to `2 |b| m q₀`
      apply Nat.Coprime.prod_left
      intro p hp
      obtain ⟨hp1, hp2, hp3, hp4, hp5, -⟩ := hSP T₁ hT₁ T₂ hT₂ p hp
      have hb' : b.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hb
      refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_
      · exact Nat.coprime_of_lt_prime (by norm_num) hp5 hp1
      · exact Nat.coprime_of_lt_prime hb' hp2 hp1
      · exact Nat.coprime_of_lt_prime hm.ne' hp3 hp1
      · exact Nat.coprime_of_lt_prime hq₀.ne' hp4 hp1
    · -- the number of prime factors
      rw [hpf T₁ hT₁ T₂ hT₂, Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
        Finset.card_union_of_disjoint d12]
      have := ((hA₁L.2.2.add hA₂L.2.2).add hT₁c).add hT₂c
      simp only [add_zero] at this
      exact this
    · -- the prime conditions
      rw [hpf T₁ hT₁ T₂ hT₂]
      intro p hp
      refine ⟨(hSP T₁ hT₁ T₂ hT₂ p hp).2.2.2.2.2, ?_⟩
      rcases hSC T₁ hT₁ T₂ hT₂ p hp with h | h
      · exact P246fAssemble.dvd_of_modEq hN₁ hτ₁ (hC₁d p h)
      · exact P246fAssemble.dvd_of_modEq hN₂ hτ₂ (hC₂d p h)
  -- injectivity
  have hinj : Set.InjOn (fun x : Finset ℕ × Finset ℕ => ∏ p ∈ A₁ ∪ A₂ ∪ x.1 ∪ x.2, p)
      ↑(Z₁ ×ˢ Z₂) := by
    rintro ⟨T₁, T₂⟩ hT ⟨T₁', T₂'⟩ hT' heq
    rw [Finset.mem_coe, Finset.mem_product] at hT hT'
    change (∏ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂, p) = ∏ p ∈ A₁ ∪ A₂ ∪ T₁' ∪ T₂', p at heq
    have hS : A₁ ∪ A₂ ∪ T₁ ∪ T₂ = A₁ ∪ A₂ ∪ T₁' ∪ T₂' := by
      rw [← hpf T₁ hT.1 T₂ hT.2, ← hpf T₁' hT'.1 T₂' hT'.2, heq]
    have e1 := P246fAssemble.recover1 hC hA₂ (hZ₁ T₁ hT.1).1 (hZ₂ T₂ hT.2).1
    have e1' := P246fAssemble.recover1 hC hA₂ (hZ₁ T₁' hT'.1).1 (hZ₂ T₂' hT'.2).1
    have e2 := P246fAssemble.recover2 hC hA₁ (hZ₁ T₁ hT.1).1 (hZ₂ T₂ hT.2).1
    have e2' := P246fAssemble.recover2 hC hA₁ (hZ₁ T₁' hT'.1).1 (hZ₂ T₂' hT'.2).1
    rw [hS] at e1 e2
    rw [Prod.mk.injEq]
    exact ⟨e1.symm.trans e1', e2.symm.trans e2'⟩
  -- counting
  have hcard : Z₁.card * Z₂.card ≤ LarsenShiftedCarmichael.seedCount a b m q₀ a₀ ℓ₀ X := by
    unfold LarsenShiftedCarmichael.seedCount
    rw [← Finset.card_product, ← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ ?_
    · intro N hN
      rw [Finset.mem_coe, Finset.mem_image] at hN
      obtain ⟨⟨T₁, T₂⟩, hT, rfl⟩ := hN
      rw [Finset.mem_product] at hT
      exact hmem T₁ hT.1 T₂ hT.2
    · refine (Set.finite_Iic ⌈X⌉₊).subset ?_
      intro N hN
      have h1 : (N : ℝ) ≤ X := hN.2.1
      have h2 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
      exact Set.mem_Iic.2 (by exact_mod_cast h1.trans h2)
  exact Nat.cast_le.2 hcard
