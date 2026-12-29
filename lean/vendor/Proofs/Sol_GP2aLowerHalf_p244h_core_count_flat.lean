/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244h_core_count_flat`, Prove2Me theorem 18903327-074a-5d8d-ba43-cb98db5e8631
  https://prove2.me/theorems/18903327-074a-5d8d-ba43-cb98db5e8631
Submission 25850996-a51b-4769-9faf-4b6f55d57fdc by vincentmele,
  submitted 2026-12-27 13:19 UTC, accepted 2026-12-27 13:23 UTC.
Statement by vincentmele, published 2026-12-27 13:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:23 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244h_core_count_flat`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_admissible_consequences
import Theorems.Thm_GP2aLowerHalf_p244d_cheb
import Theorems.Thm_GP2aLowerHalf_p244d_engine
import Theorems.Thm_GP2aLowerHalf_p244d_combin
import Theorems.Thm_GP2aLowerHalf_p244d_numk
import Theorems.Thm_GP2aLowerHalf_p244d_numt
import Theorems.Thm_GP2aLowerHalf_p244d_numf
import Theorems.Thm_ABCarmichaelOmega_p212e_count

open ABCarmichael ABCarmichaelOmega

namespace GP2aLowerHalf

/-- A product of `R ≥ 2` distinct primes `p` with `p − 1 ∣ n − 1` is a Carmichael number in Korselt's form. -/
private theorem p244h_ab_of_factors (n R : ℕ) (hR : 2 ≤ R) (hsq : Squarefree n) (hcard : n.primeFactors.card = R)
    (hdvd : ∀ p ∈ n.primeFactors, ((p : ℤ) - 1) ∣ ((n : ℤ) - 1)) : IsABCarmichael 1 1 n := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at hcard
    omega
  refine ⟨Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨hn0, hn1⟩, ?_, hsq, ?_, hdvd⟩
  · intro h
    rw [h.primeFactors] at hcard
    simp at hcard
    omega
  · exact_mod_cast hn1

/-- The pairs `(B, I)` with product `≡ g (mod L')` and `|B| + |I| = R` inject into the Carmichael numbers
with `R` prime factors, at most `Y^R`, and `λ(n) ∣ L'` (so `λ(n) ≤ D` when `L' ≤ D`). -/
private theorem p244h_pairs_flat (Y D : ℝ) (R : ℕ) (hR : 2 ≤ R) (P' : Finset ℕ) {k : ℕ}
    (qs : Fin k → ℕ) (hqs : Function.Injective qs) (L' : ℕ) (hL1 : 1 ≤ L') (hLD : (L' : ℝ) ≤ D) (g : ℤ)
    (hg : (L' : ℤ) ∣ g - 1)
    (hP' : ∀ p ∈ P', p.Prime) (hq : ∀ j, (qs j).Prime) (hdisj : ∀ j, qs j ∉ P')
    (hr : ∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) → (r : ℝ) ≤ Y ∧ (r - 1) ∣ L') :
    ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L') = (g : ZMod L') ∧
          BK.1.card + BK.2.card = R)).card : ℕ) : ℝ) ≤
      ({n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧
        (carmLambda n : ℝ) ≤ D}.ncard : ℝ) := by
  classical
  set S := (P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L') = (g : ZMod L') ∧
          BK.1.card + BK.2.card = R) with hSdef
  have hS : ∀ BK ∈ S, BK.1 ⊆ P' ∧
       ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L') = (g : ZMod L') ∧
       BK.1.card + BK.2.card = R := by
    intro BK hBK
    rw [hSdef, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hBK
    exact ⟨hBK.1.1, hBK.2⟩
  have hfin : {n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧
        (carmLambda n : ℝ) ≤ D}.Finite :=
    (Set.finite_Iic ⌊Y ^ R⌋₊).subset fun n hn => Set.mem_Iic.2 (Nat.le_floor hn.2.2.1)
  let ψ : Finset ℕ × Finset (Fin k) → ℕ := fun BK => (∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j
  have hprodq : ∀ K : Finset (Fin k), ∏ j ∈ K, qs j = ∏ r ∈ K.image qs, r := fun K =>
    (Finset.prod_image (f := fun r : ℕ => r) (fun i _ j _ h => hqs h)).symm
  have hdisjB : ∀ BK ∈ S, Disjoint BK.1 (BK.2.image qs) := by
    intro BK hBK
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hr2
    exact hdisj j ((hS BK hBK).1 hr1)
  have hψ : ∀ BK ∈ S, ψ BK = ∏ r ∈ BK.1 ∪ BK.2.image qs, r := by
    intro BK hBK
    simp only [ψ]
    rw [Finset.prod_union (hdisjB BK hBK), hprodq]
  have hRprime : ∀ BK ∈ S, ∀ r ∈ BK.1 ∪ BK.2.image qs, r.Prime := by
    intro BK hBK r hr'
    rcases Finset.mem_union.1 hr' with h | h
    · exact hP' r ((hS BK hBK).1 h)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h
      exact hq j
  have hpf : ∀ BK ∈ S, (ψ BK).primeFactors = BK.1 ∪ BK.2.image qs := by
    intro BK hBK
    rw [hψ BK hBK]
    exact Nat.primeFactors_prod (hRprime BK hBK)
  have hmaps : ∀ BK ∈ (S : Set (Finset ℕ × Finset (Fin k))), ψ BK ∈
      {n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧ (carmLambda n : ℝ) ≤ D} := by
    intro BK hBK
    have hBK' : BK ∈ S := hBK
    obtain ⟨hsub, hmod, hcardR⟩ := hS BK hBK'
    have hcardn : (ψ BK).primeFactors.card = R := by
      rw [hpf BK hBK', Finset.card_union_of_disjoint (hdisjB BK hBK'),
        Finset.card_image_of_injective _ hqs]
      exact hcardR
    have hsq : Squarefree (ψ BK) := by
      rw [hψ BK hBK']
      refine Finset.squarefree_prod_of_pairwise_isCoprime (f := fun r : ℕ => r) ?_ ?_
      · intro i hi j hj hij
        have hip := hRprime BK hBK' i hi
        have hjp := hRprime BK hBK' j hj
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes hip hjp).2 hij)
      · intro i hi
        exact (hRprime BK hBK' i hi).squarefree
    have hmem : ∀ p ∈ (ψ BK).primeFactors, (p : ℝ) ≤ Y ∧ (p - 1) ∣ L' := by
      intro p hp
      rw [hpf BK hBK'] at hp
      have hpr : p ∈ P' ∨ ∃ j, qs j = p := by
        rcases Finset.mem_union.1 hp with h | h
        · exact Or.inl (hsub h)
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h
          exact Or.inr ⟨j, hj⟩
      exact hr p hpr
    have hLn : (L' : ℤ) ∣ ((ψ BK : ℕ) : ℤ) - 1 := by
      have h1 : (L' : ℤ) ∣ g - ((ψ BK : ℕ) : ℤ) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub ((ψ BK : ℕ) : ℤ) g L').1 (by
          rw [Int.cast_natCast]; exact hmod)
      have e : ((ψ BK : ℕ) : ℤ) - 1 = (g - 1) - (g - ((ψ BK : ℕ) : ℤ)) := by ring
      rw [e]
      exact dvd_sub hg h1
    have hdvd : ∀ p ∈ (ψ BK).primeFactors, ((p : ℤ) - 1) ∣ (((ψ BK : ℕ) : ℤ) - 1) := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have h1 : (((p - 1 : ℕ)) : ℤ) ∣ (L' : ℤ) := Int.natCast_dvd_natCast.2 (hmem p hp).2
      have h2 : (((p - 1 : ℕ)) : ℤ) = (p : ℤ) - 1 := by
        rw [Nat.cast_sub hpp.one_lt.le]; simp
      rw [← h2]
      exact h1.trans hLn
    refine ⟨p244h_ab_of_factors _ R hR hsq hcardn hdvd, hcardn, ?_, ?_⟩
    · have hprod : ((ψ BK : ℕ) : ℝ) = ∏ p ∈ (ψ BK).primeFactors, (p : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        push_cast; rfl
      rw [hprod]
      calc ∏ p ∈ (ψ BK).primeFactors, (p : ℝ) ≤ ∏ _p ∈ (ψ BK).primeFactors, Y :=
            Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) (fun p hpm => (hmem p hpm).1)
        _ = Y ^ R := by rw [Finset.prod_const, hcardn]
    · have hdvdL : carmLambda (ψ BK) ∣ L' := by
        unfold carmLambda
        exact Finset.lcm_dvd (fun p hp => (hmem p hp).2)
      have hle : carmLambda (ψ BK) ≤ L' := Nat.le_of_dvd hL1 hdvdL
      have hle' : (carmLambda (ψ BK) : ℝ) ≤ L' := by exact_mod_cast hle
      linarith
  have hinj : Set.InjOn ψ (S : Set (Finset ℕ × Finset (Fin k))) := by
    intro BK hBK BK' hBK' heq
    have hBK1 : BK ∈ S := hBK
    have hBK2 : BK' ∈ S := hBK'
    have hU : BK.1 ∪ BK.2.image qs = BK'.1 ∪ BK'.2.image qs := by
      rw [← hpf BK hBK1, ← hpf BK' hBK2, heq]
    have hrecB : ∀ BK ∈ S, BK.1 = (BK.1 ∪ BK.2.image qs).filter (fun r => r ∈ P') := by
      intro BK hBK
      ext r
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro hr1; exact ⟨Or.inl hr1, (hS BK hBK).1 hr1⟩
      · rintro ⟨hr1 | hr1, hrP⟩
        · exact hr1
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hr1
          exact absurd hrP (hdisj j)
    have hrecK : ∀ BK ∈ S, BK.2 = Finset.univ.filter (fun j => qs j ∈ BK.1 ∪ BK.2.image qs) := by
      intro BK hBK
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hj; exact Or.inr (Finset.mem_image_of_mem _ hj)
      · rintro (h | h)
        · exact absurd ((hS BK hBK).1 h) (hdisj j)
        · obtain ⟨j', hj', hjj⟩ := Finset.mem_image.1 h
          have := hqs hjj
          rw [← this]; exact hj'
    refine Prod.ext ?_ ?_
    · rw [hrecB BK hBK1, hrecB BK' hBK2, hU]
    · rw [hrecK BK hBK1, hrecK BK' hBK2, hU]
  have hle : (S : Set (Finset ℕ × Finset (Fin k))).ncard ≤
      {n : ℕ | IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧
        (carmLambda n : ℝ) ≤ D}.ncard :=
    Set.ncard_le_ncard_of_injOn ψ hmaps hinj hfin
  rw [Set.ncard_coe_finset] at hle
  exact_mod_cast hle

end GP2aLowerHalf

open GP2aLowerHalf

set_option maxHeartbeats 1000000 in
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244h_core_count_flat (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ B τ ε Y : ℝ, 2 < B → 0 < τ → 0 < ε → ε < 1 / 2 →
      Admissible C₁ X₀ B τ ε Y → ∀ R : ℕ, Rminus B τ Y ≤ (R : ℝ) → (R : ℝ) ≤ Rplus τ Y →
        Y ^ ((1 - 1 / B - ε) * R) ≤
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ Y ^ R ∧
            (carmLambda n : ℝ) ≤ Dmod B Y}.ncard : ℝ) := by
  obtain ⟨C₁, X₀, hC₁, Heng⟩ := p244d_engine hGRH
  refine ⟨C₁, X₀, hC₁, ?_⟩
  intro B τ ε Y hB hτ hε hε2 hadm R hR1 hR2
  obtain ⟨Cπ, hCπ, hCheb⟩ := p244d_cheb
  obtain ⟨⟨hA1, hA2⟩, ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩, ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩, hd, he⟩ :=
    admissible_consequences C₁ X₀ B τ ε Y hB hτ hε hε2 Cπ hCπ hCheb hadm
  obtain ⟨⟨hX, hγ, hy2, hysq⟩, ⟨hN1, hκη⟩, ⟨hU3a, hU3b⟩, ⟨hU4a, hU4b, hU4c, hU4d⟩, hU5,
    ⟨hU6a, hU6b, hU6c⟩⟩ := hadm
  have hY16 : 16 ≤ Y := le_trans (le_max_right _ _) hX
  have hY1 : 1 < Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hsq : Real.sqrt Y ≤ Y / 4 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  -- the data of the scale
  set P : Finset ℕ := pool B Y with hPdef
  set N : ℕ := Npool B Y with hNdef
  set κ : ℕ := kappa B Y with hκdef
  set η : ℝ := etaY B Y with hηdef
  set D : ℝ := Dmod B Y with hDdef
  set n' : ℕ := nPrime B Y with hn'def
  have hPcard : P.card = N := rfl
  have hκ35 : 35 ≤ κ := hb1
  have hb1R : (35 : ℝ) ≤ κ := by exact_mod_cast hb1
  have h3κN : 3 * κ ≤ N := by
    have : (3 * κ : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hn'eq : n' + 3 * κ = N := by
    have : n' = N - 3 * κ := rfl
    omega
  have hn'R : (n' : ℝ) = N - 3 * κ := by
    have : (n' : ℝ) + 3 * κ = N := by exact_mod_cast hn'eq
    linarith
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn'pos : (0 : ℝ) < n' := by linarith
  have hn'1 : 1 ≤ n' := by
    have : 0 < n' := by exact_mod_cast hn'pos
    omega
  have hκR : (2 * κ : ℝ) ≤ R := le_trans hU4a hR1
  have hκle : κ ≤ R := by
    have : (κ : ℝ) ≤ R := by linarith
    exact_mod_cast this
  -- m, ρ
  set m : ℕ := R - κ / 2 with hmdef
  have hmR : m ≤ R := Nat.sub_le _ _
  have hRe : m + κ / 2 = R := by omega
  have hk2 : ((κ / 2 : ℕ) : ℝ) * 2 ≤ κ := by exact_mod_cast (by omega : κ / 2 * 2 ≤ κ)
  have hmreal : (m : ℝ) = R - ((κ / 2 : ℕ) : ℝ) := by
    have : (m : ℝ) + ((κ / 2 : ℕ) : ℝ) = R := by exact_mod_cast hRe
    linarith
  have hm34 : 3 / 4 * (R : ℝ) ≤ m := by rw [hmreal]; linarith only [hk2, hκR]
  have hmRr : (m : ℝ) ≤ R := by exact_mod_cast hmR
  have hRm : 3 / 4 * Rminus B τ Y ≤ (m : ℝ) := by linarith only [hm34, hR1]
  have hmRp : (m : ℝ) ≤ Rplus τ Y := le_trans hmRr hR2
  have hm1R : (1 : ℝ) ≤ m := by linarith only [hm34, hκR, hb1R]
  have hm1 : 1 ≤ m := by exact_mod_cast hm1R
  have hm0 : (0 : ℝ) < m := by linarith only [hm1R]
  have hmη : (m : ℝ) ≤ η * n' := le_trans hmRp hU4b
  have hη4 : η ≤ 1 / 4 := hb2
  have hη0 : 0 < η := hc4
  have hmn' : (m : ℝ) < n' := by
    have := mul_le_mul_of_nonneg_right hη4 hn'pos.le
    linarith only [this, hmη, hn'pos]
  have hmn : m < n' := by exact_mod_cast hmn'
  have hn'P : n' ≤ P.card := by omega
  have hρη : (m : ℝ) / n' ≤ η := by rw [div_le_iff₀ hn'pos]; exact hmη
  have hρ4 : (m : ℝ) / n' ≤ 1 / 4 := le_trans hρη hη4
  have h4m : 4 * m ≤ n' := by
    have : (4 * m : ℝ) ≤ n' := by
      have := (div_le_iff₀ hn'pos).1 hρ4
      linarith only [this]
    exact_mod_cast this
  have hsum : η * P.card + ((P.card - n' : ℕ) : ℝ) ≤ 3 * η * n' := by
    have hsub : P.card - n' = 3 * κ := by omega
    rw [hsub]
    have hPN : (P.card : ℝ) = N := by exact_mod_cast hPcard
    rw [hPN, hn'R]
    push_cast
    have h1 : η * κ ≤ κ / 3 := by
      have := mul_le_mul_of_nonneg_right hc5 (Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)
      linarith only [this]
    push_cast at hn'R ⊢
    nlinarith only [h1, hκη, hn'R, hc5, hη0]
  -- T1 and T2
  have hKnn : 0 ≤ Kexc B Y := by
    unfold Kexc
    exact div_nonneg (by linarith) (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (Real.log_nonneg hY1.le))
  have hT1 := p244d_numk κ N n' m (Kexc B Y) (by omega) hm1 hn'eq h4m
    (by
      have : 12 * (κ : ℝ) * m ≤ 12 * κ * Rplus τ Y := by gcongr
      linarith)
    hKnn hd
  have hT2 := p244d_numt κ m n' η D hη0 hη4 hn'1
    (by
      have := pow_le_pow_left₀ hm0.le hmRp 2
      linarith)
    (by linarith only [hc3, hY0]) (he m hRm hmRp)
  have hPprime : ∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y := fun p hp =>
    ⟨(hc1 p hp).1.1, (hc1 p hp).2.1, (hc1 p hp).2.2⟩
  have hhyp : 10 ^ 4 * C₁ * (Real.sqrt Y * Real.log Y ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * P.card := by
    simpa [hPcard] using hc6
  obtain ⟨qs, hinj, hqprops, Hprob⟩ := Heng Y hc2 P hPprime D η hc3 hη0 hc5 hhyp κ (by omega) hU3b
    n' m hm1 hmn hn'P hρη hρ4 hsum hT1 hT2
  -- the correction primes and the modulus
  have hLm1 : 1 ≤ Lpool B Y := by
    rw [Nat.one_le_iff_ne_zero, Lpool, Ne, Finset.lcm_eq_zero_iff]
    simp only [Set.mem_image, Finset.mem_coe, not_exists, not_and]
    intro p hp h0
    have := (hPprime p hp).1.two_le
    omega
  have hLmd : ∀ p ∈ P, (p - 1) ∣ Lpool B Y := fun p hp => Finset.dvd_lcm hp
  have hLmc : ∀ r : ℕ, r.Prime → Real.sqrt Y < r → ¬ r ∣ Lpool B Y := by
    intro r hr hrY hdvd
    have hmem : r ∈ (Lpool B Y).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hr, hdvd, by omega⟩
    have h1 := hA2 r hmem
    have h2 := hA1 r hr hrY
    linarith
  have hqprime : ∀ j, (qs j).Prime := fun j => (hqprops j).1
  have hq : ∀ j, 0.55 * Y < (qs j : ℝ) ∧ (qs j : ℝ) < 0.95 * Y := fun j =>
    ⟨(hqprops j).2.1, (hqprops j).2.2⟩
  obtain ⟨P', L', hP'sub, hP'card, hqP', hL'1, hL'D, hdP, hdQ, hcopP, hcopQ⟩ :=
    p244d_combin Y hY16 P hPprime (Lpool B Y) hLm1 hLmd hLmc κ qs hqprime hq n' (by omega)
  have hprob := Hprob L' hL'1 hL'D P' hP'sub hP'card hqP' hcopP hcopQ 1 isCoprime_one_left
  -- the count of pairs
  have hρ0 : (0 : ℝ) < (m : ℝ) / n' := div_pos hm0 hn'pos
  have hρ1 : (m : ℝ) / n' ≤ 1 := by linarith
  have hcount := ABCarmichaelOmega.p212e_count P' qs ((m : ℝ) / n') hρ0 hρ1 L' 1 (m + κ / 2) (by omega) _ hprob
  rw [hRe] at hcount
  have hr : ∀ r : ℕ, (r ∈ P' ∨ ∃ j, qs j = r) → (r : ℝ) ≤ Y ∧ (r - 1) ∣ L' := by
    intro r hrr
    rcases hrr with h | ⟨j, hj⟩
    · have hrP := hP'sub h
      exact ⟨(hPprime r hrP).2.2, hdP r hrP⟩
    · subst hj
      exact ⟨by linarith only [(hq j).2, hY0], hdQ j⟩
  have hR2' : 2 ≤ R := by
    have : (2 : ℝ) ≤ R := by linarith only [hκR, hb1R]
    exact_mod_cast this
  have hpairs := p244h_pairs_flat Y D R hR2' P' qs hinj L' hL'1 hL'D 1 (by simp)
    (fun p hp => (hPprime p (hP'sub hp)).1) hqprime hqP' hr
  -- the final arithmetic
  have hφ : (0 : ℝ) < (Nat.totient L' : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hL'1
  have hφD : (Nat.totient L' : ℝ) ≤ D := by
    have : (Nat.totient L' : ℝ) ≤ L' := by exact_mod_cast Nat.totient_le L'
    have hL'D' : (L' : ℝ) ≤ D := hL'D
    linarith only [this, hL'D']
  have hnum := p244d_numf Y B ε hY1 hB hε hε2 κ R m n' D _ hφ hφD hκle hm1 hmR
    (by
      have := mul_le_mul_of_nonneg_right hR2 (Real.rpow_nonneg hY0.le (1 - 1 / B - ε / 2))
      linarith only [this, hU6a])
    (by
      have := mul_le_mul_of_nonneg_left hR1 hε.le
      linarith only [this, hU6b])
    (by
      have hD0 : 0 < D := by linarith only [hc3, hY0]
      have hR1' : (1 : ℝ) ≤ R := by linarith only [hm1R, hmRr]
      have hpos : 0 < 10 * D * ((κ : ℝ) + 1) * Real.sqrt R := by
        have : 0 < Real.sqrt R := Real.sqrt_pos.mpr (by linarith only [hR1'])
        positivity
      have h1 : Real.log (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) ≤
          Real.log (10 * D * ((κ : ℝ) + 1) * Real.sqrt (Rplus τ Y)) :=
        Real.log_le_log hpos
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR2) (by positivity))
      have hlam : 0 ≤ Real.log Y := Real.log_nonneg hY1.le
      have h2 : ε / 8 * Rminus B τ Y * Real.log Y ≤ ε / 8 * R * Real.log Y := by gcongr
      linarith only [h1, h2, hU6c])
  refine le_trans hnum (le_trans hcount ?_)
  exact hpairs
