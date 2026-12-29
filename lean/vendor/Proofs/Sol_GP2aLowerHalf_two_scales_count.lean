/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.two_scales_count`, Prove2Me theorem 4d935b73-827b-56d4-a84c-bc484b7de45d
  https://prove2.me/theorems/4d935b73-827b-56d4-a84c-bc484b7de45d
Submission e9c8b6db-2f02-4603-b470-269686b84f3a by vincentmele,
  submitted 2026-12-27 13:48 UTC, accepted 2026-12-27 13:54 UTC.
Statement by vincentmele, published 2026-12-27 02:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_two_scales_count`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_controllers_prescribed_class
import Theorems.Thm_GP2aLowerHalf_p244f_comb
import Theorems.Thm_GP2aLowerHalf_p244f_kappa

open GP2aLowerHalf

/-- A prime above `Y` that does not divide `M` is prime to `L' = lcm(M, q_j - 1)`. -/
private theorem p244f_two_cop (Y : ℝ) (M : ℕ) (hM : 1 ≤ M) {κ : ℕ} (qs : Fin κ → ℕ)
    (hqp : ∀ j, (qs j).Prime) (hq : ∀ j, (qs j : ℝ) < 0.95 * Y) (hY : 0 < Y) (p : ℕ) (hp : p.Prime)
    (hpY : Y < (p : ℝ)) (hpM : ¬ p ∣ M) : Nat.Coprime p (ctrlLprime M qs) := by
  classical
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hdiv
  have hQdvd : (Finset.univ : Finset (Fin κ)).lcm (fun j => qs j - 1) ∣ ∏ j : Fin κ, (qs j - 1) :=
    Finset.lcm_dvd_prod _ _
  have hL'dvd : ctrlLprime M qs ∣ M * ∏ j : Fin κ, (qs j - 1) :=
    (Nat.lcm_dvd_mul M _).trans (mul_dvd_mul_left M hQdvd)
  have h1 := hdiv.trans hL'dvd
  rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
  · exact hpM h
  · obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    have hq2 := (hqp j).two_le
    have hle : p ≤ qs j - 1 := Nat.le_of_dvd (by omega) hj
    have : ((qs j - 1 : ℕ) : ℝ) ≤ qs j := by exact_mod_cast Nat.sub_le _ _
    have hle' : (p : ℝ) ≤ ((qs j - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    linarith [hq j]

private theorem p244f_two_pos (M : ℕ) (hM : 1 ≤ M) {κ : ℕ} (qs : Fin κ → ℕ) (hqp : ∀ j, (qs j).Prime) :
    1 ≤ ctrlLprime M qs := by
  classical
  have hQne : (Finset.univ : Finset (Fin κ)).lcm (fun j => qs j - 1) ≠ 0 := by
    rw [Ne, Finset.lcm_eq_zero_iff]
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and, not_exists]
    intro j hj
    have := (hqp j).two_le
    omega
  exact Nat.lcm_pos (by omega) (Nat.pos_of_ne_zero hQne)

theorem _root_.P2MRelease.sol_GP2aLowerHalf_two_scales_count (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ (Y η : ℝ) (P : Finset ℕ) (M R : ℕ), CtrlHyp C₁ X₀ Y η P M R →
      ∀ (P₁ : Finset ℕ) (m₁ : ℕ), (∀ p ∈ P₁, p.Prime ∧ Y < p ∧ (p - 1) ∣ M ∧ ¬ p ∣ M) →
        1 ≤ m₁ → m₁ ≤ P₁.card →
        ∃ S : Finset ℕ, ∃ L' : ℕ, 1 ≤ L' ∧ (L' : ℝ) ≤ ctrlD Y η P.card M ∧
          (P₁.card.choose m₁ : ℝ) * ctrlBound Y η P.card M R ≤ (S.card : ℝ) ∧
          ∀ n ∈ S, ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = m₁ + R ∧
            (n.primeFactors ∩ P₁).card = m₁ ∧ (∀ p : ℕ, p ∈ n.primeFactors → p ∉ P₁ → (p : ℝ) ≤ Y) ∧
            (n : ℝ) ≤ ((P₁.sup id : ℕ) : ℝ) ^ m₁ * Y ^ R ∧ carmLambda n ∣ L' := by
  classical
  obtain ⟨C₁, X₀, hC₁, H81⟩ := controllers_prescribed_class hGRH
  refine ⟨C₁, X₀, hC₁, ?_⟩
  intro Y η P M R hyp P₁ m₁ hP₁ hm₁ hm₁c
  have hkap := (p244f_kappa Y η P.card).1
  set κ : ℕ := ctrlKappa Y η P.card with hκdef
  obtain ⟨qs, hinj, hq, P', hP'sub, hqP', hP'card, hLD, hcopP, hcopQ, hcount⟩ := H81 Y η P M R hyp
  obtain ⟨⟨hY, hη0, hη4, hP, hN1, hM1, hMd⟩, -, -, ⟨hC3a, -, -, -⟩, -⟩ := hyp
  have hY16 : 16 ≤ Y := le_trans (le_max_right _ _) hY
  have hY0 : 0 < Y := by linarith
  have hqp : ∀ j, (qs j).Prime := fun j => (hq j).1
  have hqY : ∀ j, (qs j : ℝ) ≤ Y := fun j => by linarith [(hq j).2.2.1]
  have hq95 : ∀ j, (qs j : ℝ) < 0.95 * Y := fun j => (hq j).2.2.1
  have hL'1 := p244f_two_pos M hM1 qs hqp
  set L' : ℕ := ctrlLprime M qs with hL'def
  -- the passengers are prime to L'
  have hcopB₁ : ∀ p ∈ P₁, Nat.Coprime p L' := fun p hp =>
    p244f_two_cop Y M hM1 qs hqp hq95 hY0 p (hP₁ p hp).1 (hP₁ p hp).2.1 (hP₁ p hp).2.2.2
  have hPprime' : ∀ p ∈ P', p.Prime ∧ (p : ℝ) ≤ Y := fun p hp =>
    ⟨(hP p (hP'sub hp)).1, (hP p (hP'sub hp)).2.2⟩
  have hP₁prime' : ∀ p ∈ P₁, p.Prime ∧ Y < (p : ℝ) := fun p hp => ⟨(hP₁ p hp).1, (hP₁ p hp).2.1⟩
  -- the classes
  set T : Finset (Finset ℕ) := P₁.powersetCard m₁ with hT
  have hTmem : ∀ B₁ ∈ T, B₁ ⊆ P₁ ∧ B₁.card = m₁ := fun B₁ h => Finset.mem_powersetCard.1 h
  have hex : ∀ B₁ : Finset ℕ, ∃ g : ℤ, B₁ ∈ T →
      IsCoprime g (L' : ℤ) ∧ (((g * ((∏ p ∈ B₁, p : ℕ) : ℤ) : ℤ) : ZMod L') = 1) := by
    intro B₁
    by_cases hB : B₁ ∈ T
    · have hcop : Nat.Coprime (∏ p ∈ B₁, p) L' :=
        Nat.Coprime.prod_left fun p hp => hcopB₁ p ((hTmem B₁ hB).1 hp)
      have hc : IsCoprime ((∏ p ∈ B₁, p : ℕ) : ℤ) (L' : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
      obtain ⟨a, b, hab⟩ := hc
      refine ⟨a, fun _ => ⟨⟨(∏ p ∈ B₁, p : ℕ), b, by linarith⟩, ?_⟩⟩
      have h1 := congrArg (Int.cast : ℤ → ZMod L') hab
      push_cast at h1 ⊢
      rw [ZMod.natCast_self] at h1
      simpa [mul_comm] using h1
    · exact ⟨0, fun h => absurd h hB⟩
  choose g hg using hex
  -- the pairs, for each choice of passengers
  set Tg : Finset ℕ → Finset (Finset ℕ × Finset (Fin κ)) := fun B₁ =>
    (P'.powerset ×ˢ (Finset.univ : Finset (Fin κ)).powerset).filter fun BI =>
      BI.1.card + BI.2.card = R ∧
        ((((∏ p ∈ BI.1, p) * ∏ j ∈ BI.2, qs j : ℕ)) : ZMod L') = ((g B₁ : ℤ) : ZMod L') with hTg
  have hTgcard : ∀ B₁, (Tg B₁).card = ctrlPairCount P' qs L' (g B₁) R := fun B₁ => rfl
  obtain ⟨SG, hSG⟩ : ∃ SG : Finset (Σ _ : Finset ℕ, Finset ℕ × Finset (Fin κ)), SG = T.sigma Tg := ⟨_, rfl⟩
  let Φ : (Σ _ : Finset ℕ, Finset ℕ × Finset (Fin κ)) → ℕ := fun x =>
    (∏ p ∈ x.1, p) * ((∏ p ∈ x.2.1, p) * ∏ j ∈ x.2.2, qs j)
  have hmemS : ∀ x ∈ SG, x.1 ⊆ P₁ ∧ x.1.card = m₁ ∧ x.2.1 ⊆ P' ∧
      x.2.1.card + x.2.2.card = R ∧
      ((((∏ p ∈ x.2.1, p) * ∏ j ∈ x.2.2, qs j : ℕ)) : ZMod L') = ((g x.1 : ℤ) : ZMod L') := by
    rintro ⟨B₁, B, I⟩ hx
    rw [hSG] at hx
    simp only [Finset.mem_sigma, hTg, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx
    obtain ⟨hB₁, ⟨⟨hB, -⟩, hc, he⟩⟩ := hx
    exact ⟨(hTmem B₁ hB₁).1, (hTmem B₁ hB₁).2, hB, hc, he⟩
  have hcombS : ∀ x ∈ SG,
      (Φ x).primeFactors = x.1 ∪ x.2.1 ∪ x.2.2.image qs ∧ Squarefree (Φ x) ∧
      (Φ x).primeFactors.card = x.1.card + x.2.1.card + x.2.2.card ∧
      (Φ x).primeFactors ∩ P₁ = x.1 ∧ (Φ x).primeFactors ∩ P' = x.2.1 ∧
      (Φ x).primeFactors.filter (fun p => p ∉ P₁ ∧ p ∉ P') = x.2.2.image qs ∧
      ∀ p ∈ (Φ x).primeFactors, p ∉ P₁ → (p : ℝ) ≤ Y := by
    intro x hx
    obtain ⟨h1, -, h3, -, -⟩ := hmemS x hx
    exact p244f_comb Y qs hinj hqp hqY P' P₁ hPprime' hP₁prime' hqP' x.1 x.2.1 x.2.2 h1 h3
  have hinjΦ : Set.InjOn Φ (SG : Set (Σ _ : Finset ℕ, Finset ℕ × Finset (Fin κ))) := by
    rintro ⟨B₁, B, I⟩ hx ⟨B₁', B', I'⟩ hy hxy
    have hx' := hcombS _ (Finset.mem_coe.1 hx)
    have hy' := hcombS _ (Finset.mem_coe.1 hy)
    have hpf : (Φ ⟨B₁, B, I⟩).primeFactors = (Φ ⟨B₁', B', I'⟩).primeFactors := by rw [hxy]
    simp only at hx' hy'
    have e1 : B₁ = B₁' := by
      calc B₁ = (Φ ⟨B₁, B, I⟩).primeFactors ∩ P₁ := hx'.2.2.2.1.symm
        _ = (Φ ⟨B₁', B', I'⟩).primeFactors ∩ P₁ := by rw [hpf]
        _ = B₁' := hy'.2.2.2.1
    have e2 : B = B' := by
      calc B = (Φ ⟨B₁, B, I⟩).primeFactors ∩ P' := hx'.2.2.2.2.1.symm
        _ = (Φ ⟨B₁', B', I'⟩).primeFactors ∩ P' := by rw [hpf]
        _ = B' := hy'.2.2.2.2.1
    have e3 : I.image qs = I'.image qs := by
      calc I.image qs = (Φ ⟨B₁, B, I⟩).primeFactors.filter (fun p => p ∉ P₁ ∧ p ∉ P') :=
            hx'.2.2.2.2.2.1.symm
        _ = (Φ ⟨B₁', B', I'⟩).primeFactors.filter (fun p => p ∉ P₁ ∧ p ∉ P') := by rw [hpf]
        _ = I'.image qs := hy'.2.2.2.2.2.1
    have e4 : I = I' := Finset.image_injective hinj e3
    subst e1 e2 e4
    rfl
  -- the count
  have hScard : (SG.image Φ).card = ∑ B₁ ∈ T, (Tg B₁).card := by
    rw [Finset.card_image_of_injOn hinjΦ, hSG, Finset.card_sigma]
  have hbound : (P₁.card.choose m₁ : ℝ) * ctrlBound Y η P.card M R ≤
      ((SG.image Φ).card : ℝ) := by
    rw [hScard]
    have hTc : T.card = P₁.card.choose m₁ := Finset.card_powersetCard _ _
    calc (P₁.card.choose m₁ : ℝ) * ctrlBound Y η P.card M R
        = ∑ _B₁ ∈ T, ctrlBound Y η P.card M R := by
          rw [Finset.sum_const, nsmul_eq_mul, hTc]
      _ ≤ ∑ B₁ ∈ T, ((Tg B₁).card : ℝ) := by
          refine Finset.sum_le_sum fun B₁ hB₁ => ?_
          rw [hTgcard]
          exact hcount (g B₁) (hg B₁ hB₁).1
      _ = ((∑ B₁ ∈ T, (Tg B₁).card : ℕ) : ℝ) := by push_cast; rfl
  refine ⟨SG.image Φ, L', hL'1, hLD, hbound, ?_⟩
  -- the properties of the numbers
  intro n hn
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := hmemS x hx
  obtain ⟨hpf, hsq, hcard, hP₁cap, hP'cap, hfil, hle⟩ := hcombS x hx
  obtain ⟨B₁, B, I⟩ := x
  simp only at hx1 hx2 hx3 hx4 hx5 hpf hsq hcard hP₁cap hP'cap hfil hle
  have hcard' : (Φ ⟨B₁, B, I⟩).primeFactors.card = m₁ + R := by
    rw [hcard]; omega
  -- every prime factor `p` has `p - 1 ∣ L'`
  have hdvd : ∀ p ∈ (Φ ⟨B₁, B, I⟩).primeFactors, (p - 1) ∣ L' := by
    intro p hp
    rw [hpf] at hp
    rcases Finset.mem_union.1 hp with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact (hP₁ p (hx1 h)).2.2.1.trans (Nat.dvd_lcm_left _ _)
      · exact (hcopP p (hx3 h)).2
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact (hcopQ j).2
  -- the congruence
  have hcong : (((Φ ⟨B₁, B, I⟩ : ℕ) : ZMod L')) = 1 := by
    have h1 := (hg B₁ (Finset.mem_sigma.1 (hSG ▸ hx)).1).2
    have h2 : (((Φ ⟨B₁, B, I⟩ : ℕ) : ZMod L')) =
        ((∏ p ∈ B₁, p : ℕ) : ZMod L') * ((((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ)) : ZMod L') := by
      simp only [Φ]
      push_cast
      ring
    rw [h2, hx5]
    push_cast at h1 ⊢
    rw [mul_comm]
    exact h1
  have hLn : (L' : ℤ) ∣ ((Φ ⟨B₁, B, I⟩ : ℕ) : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcong]; ring
  have hne0 : Φ ⟨B₁, B, I⟩ ≠ 0 := hsq.ne_zero
  have hpos : 0 < (Φ ⟨B₁, B, I⟩).primeFactors.card := by
    rw [hcard']; omega
  refine ⟨⟨?_, ?_, hsq, ?_, ?_⟩, hcard', ?_, hle, ?_, ?_⟩
  · have : (Φ ⟨B₁, B, I⟩) ≠ 1 := by
      intro h1
      rw [h1, Nat.primeFactors_one] at hpos
      simp at hpos
    omega
  · intro hpr
    rw [Nat.Prime.primeFactors hpr] at hcard'
    simp at hcard'
    omega
  · intro h1
    have : Φ ⟨B₁, B, I⟩ = 1 := by exact_mod_cast h1
    rw [this, Nat.primeFactors_one] at hpos
    simp at hpos
  · intro p hp
    have h1 := hdvd p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have h2 : (((p - 1 : ℕ) : ℤ)) ∣ (L' : ℤ) := Int.natCast_dvd_natCast.2 h1
    have h3 : (((p - 1 : ℕ) : ℤ)) = (p : ℤ) - 1 := by push_cast [Nat.cast_sub hp1]; ring
    rw [← h3]
    exact h2.trans hLn
  · -- the prime factors in `P₁`
    rw [hP₁cap]; exact hx2
  · -- the size
    have hS1 : ∀ p ∈ B₁, (p : ℝ) ≤ ((P₁.sup id : ℕ) : ℝ) := fun p hp => by
      have : p ≤ P₁.sup id := Finset.le_sup (f := id) (hx1 hp)
      exact_mod_cast this
    have hB1' : (∏ p ∈ B₁, (p : ℝ)) ≤ ((P₁.sup id : ℕ) : ℝ) ^ m₁ := by
      calc ∏ p ∈ B₁, (p : ℝ) ≤ ∏ _p ∈ B₁, ((P₁.sup id : ℕ) : ℝ) :=
            Finset.prod_le_prod (fun p _ => Nat.cast_nonneg _) hS1
        _ = ((P₁.sup id : ℕ) : ℝ) ^ m₁ := by rw [Finset.prod_const, hx2]
    have hB2' : (∏ p ∈ B, (p : ℝ)) ≤ Y ^ B.card := by
      calc ∏ p ∈ B, (p : ℝ) ≤ ∏ _p ∈ B, Y :=
            Finset.prod_le_prod (fun p _ => Nat.cast_nonneg _) fun p hp => (hPprime' p (hx3 hp)).2
        _ = Y ^ B.card := by rw [Finset.prod_const]
    have hB3' : (∏ j ∈ I, (qs j : ℝ)) ≤ Y ^ I.card := by
      calc ∏ j ∈ I, (qs j : ℝ) ≤ ∏ _j ∈ I, Y :=
            Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _) fun j _ => hqY j
        _ = Y ^ I.card := by rw [Finset.prod_const]
    simp only [Φ]
    push_cast
    calc (∏ p ∈ B₁, (p : ℝ)) * ((∏ p ∈ B, (p : ℝ)) * ∏ j ∈ I, (qs j : ℝ))
        ≤ ((P₁.sup id : ℕ) : ℝ) ^ m₁ * (Y ^ B.card * Y ^ I.card) := by
          have h0 : 0 ≤ ∏ p ∈ B, (p : ℝ) := Finset.prod_nonneg fun p _ => Nat.cast_nonneg _
          have h0' : 0 ≤ ∏ j ∈ I, (qs j : ℝ) := Finset.prod_nonneg fun p _ => Nat.cast_nonneg _
          exact mul_le_mul hB1' (mul_le_mul hB2' hB3' h0' (by positivity)) (by positivity) (by positivity)
      _ = ((P₁.sup id : ℕ) : ℝ) ^ m₁ * Y ^ R := by rw [← pow_add, hx4]
  · -- `λ(n) ∣ L'`
    exact Finset.lcm_dvd fun p hp => hdvd p hp
