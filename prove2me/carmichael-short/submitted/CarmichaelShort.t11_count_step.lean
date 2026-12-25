import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Definitions.Def_CarmichaelShortT11
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



-- (definitions imported from Definitions.Def_CarmichaelShortT11)


namespace CarmichaelShort.T11

theorem cnt_sqfree_prod (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : Squarefree (∏ p ∈ T, p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have hpa : a.Prime := hT a (Finset.mem_insert_self _ _)
    have hcop : Nat.Coprime a (∏ p ∈ T, p) :=
      Nat.Coprime.prod_right (fun i hi =>
        (Nat.coprime_primes hpa (hT i (Finset.mem_insert_of_mem hi))).2 (fun h => ha (h ▸ hi)))
    exact (Nat.squarefree_mul hcop).2
      ⟨Irreducible.squarefree hpa, ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))⟩

theorem cnt_prod_eq {k : ℕ} (qs : Fin k → ℕ) (hqinj : Function.Injective qs) (P' : Finset ℕ)
    (hdisj : ∀ p ∈ P', ∀ j, p ≠ qs j) (B : Finset ℕ) (hB : B ⊆ P') (I : Finset (Fin k)) :
    (∏ p ∈ B, p) * ∏ j ∈ I, qs j = ∏ x ∈ B ∪ I.image qs, x := by
  classical
  have hd : Disjoint B (I.image qs) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx'
    exact hdisj _ (hB hx) j rfl
  rw [Finset.prod_union hd, Finset.prod_image (fun a _ b _ h => hqinj h)]

theorem cnt_Tprime {k : ℕ} (qs : Fin k → ℕ) (P' : Finset ℕ)
    (hP : ∀ p ∈ P', p.Prime) (hq : ∀ j, (qs j).Prime) (B : Finset ℕ) (hB : B ⊆ P')
    (I : Finset (Fin k)) : ∀ x ∈ B ∪ I.image qs, x.Prime := by
  classical
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · exact hP x (hB h)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact hq j

theorem cnt_inj {k : ℕ} (qs : Fin k → ℕ) (hqinj : Function.Injective qs) (P' : Finset ℕ)
    (hP : ∀ p ∈ P', p.Prime) (hq : ∀ j, (qs j).Prime) (hdisj : ∀ p ∈ P', ∀ j, p ≠ qs j)
    (B B' : Finset ℕ) (hB : B ⊆ P') (hB' : B' ⊆ P') (I I' : Finset (Fin k))
    (heq : (∏ p ∈ B, p) * ∏ j ∈ I, qs j = (∏ p ∈ B', p) * ∏ j ∈ I', qs j) :
    B = B' ∧ I = I' := by
  classical
  rw [cnt_prod_eq qs hqinj P' hdisj B hB I, cnt_prod_eq qs hqinj P' hdisj B' hB' I'] at heq
  have h1 := Nat.primeFactors_prod (cnt_Tprime qs P' hP hq B hB I)
  have h2 := Nat.primeFactors_prod (cnt_Tprime qs P' hP hq B' hB' I')
  rw [heq, h2] at h1
  -- h1 : B' ∪ I'.image qs = B ∪ I.image qs
  have memB : ∀ (C : Finset ℕ) (J : Finset (Fin k)), C ⊆ P' → ∀ x, x ∈ C ↔ x ∈ C ∪ J.image qs ∧ x ∈ P' := by
    intro C J hC x
    constructor
    · intro hx; exact ⟨Finset.mem_union_left _ hx, hC hx⟩
    · rintro ⟨hx, hxP⟩
      rcases Finset.mem_union.1 hx with h | h
      · exact h
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
        exact absurd rfl (hdisj _ hxP j)
  have memI : ∀ (C : Finset ℕ) (J : Finset (Fin k)), C ⊆ P' → ∀ j, j ∈ J ↔ qs j ∈ C ∪ J.image qs := by
    intro C J hC j
    constructor
    · intro hj; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
    · intro hx
      rcases Finset.mem_union.1 hx with h | h
      · exact absurd rfl (hdisj _ (hC h) j)
      · obtain ⟨j', hj', hjj⟩ := Finset.mem_image.1 h
        rw [← hqinj hjj]; exact hj'
  constructor
  · ext x
    rw [memB B I hB x, memB B' I' hB' x, ← h1]
  · ext j
    rw [memI B I hB j, memI B' I' hB' j, ← h1]

theorem carm_BI (hK : KorseltStatement) (L' : ℕ) (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (hqinj : Function.Injective qs)
    (hP : ∀ p ∈ P', p.Prime ∧ p - 1 ∣ L') (hq : ∀ j, (qs j).Prime ∧ qs j - 1 ∣ L')
    (hdisj : ∀ p ∈ P', ∀ j, p ≠ qs j)
    (B : Finset ℕ) (hB : B ⊆ P') (I : Finset (Fin k)) (hB2 : 2 ≤ B.card)
    (hmod : ((((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ)) : ZMod L') = 1) :
    IsCarmichael ((∏ p ∈ B, p) * ∏ j ∈ I, qs j) := by
  classical
  have hprod := cnt_prod_eq qs hqinj P' hdisj B hB I
  have hTprime := cnt_Tprime qs P' (fun p hp => (hP p hp).1) (fun j => (hq j).1) B hB I
  have hTdiv : ∀ x ∈ B ∪ I.image qs, x - 1 ∣ L' := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact (hP x (hB h)).2
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact (hq j).2
  rw [hprod] at hmod ⊢
  have hcardT : 2 ≤ (B ∪ I.image qs).card :=
    le_trans hB2 (Finset.card_le_card Finset.subset_union_left)
  have hpf := Nat.primeFactors_prod hTprime
  have hnz : ∏ x ∈ B ∪ I.image qs, x ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun x hx => (hTprime x hx).ne_zero)
  have hn1 : 1 < ∏ x ∈ B ∪ I.image qs, x := by
    rcases Nat.lt_or_ge 1 (∏ x ∈ B ∪ I.image qs, x) with h | h
    · exact h
    · exfalso
      have h1 : ∏ x ∈ B ∪ I.image qs, x = 1 := by omega
      rw [h1, Nat.primeFactors_one] at hpf
      rw [← hpf] at hcardT
      simp at hcardT
  have hL' : L' ∣ (∏ x ∈ B ∪ I.image qs, x) - 1 := by
    have h1 : ((∏ x ∈ B ∪ I.image qs, x : ℕ) : ZMod L') = ((1 : ℕ) : ZMod L') := by
      simpa using hmod
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).1 h1
    exact (Nat.modEq_iff_dvd' (by omega)).1 h2.symm
  refine hK _ (cnt_sqfree_prod _ hTprime) hn1 ?_ ?_
  · intro hpr
    have h1 := Nat.Prime.primeFactors hpr
    rw [hpf] at h1
    have h2 : (B ∪ I.image qs).card = 1 := by rw [h1, Finset.card_singleton]
    omega
  · intro p hp
    rw [hpf] at hp
    exact (hTdiv p hp).trans hL'

theorem cnt_prod_le (X : ℝ) (hX : 1 ≤ X) {k : ℕ} (qs : Fin k → ℕ) (P' : Finset ℕ)
    (hXp : ∀ p ∈ P', (p : ℝ) ≤ X) (hXq : ∀ j, (qs j : ℝ) ≤ X)
    (B : Finset ℕ) (hB : B ⊆ P') (I : Finset (Fin k)) :
    (((∏ p ∈ B, p) * ∏ j ∈ I, qs j : ℕ) : ℝ) ≤ X ^ (B.card + k) := by
  push_cast
  have h1 : ∏ p ∈ B, (p : ℝ) ≤ X ^ B.card := by
    calc ∏ p ∈ B, (p : ℝ) ≤ ∏ _p ∈ B, X :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun p hp => hXp p (hB hp))
      _ = X ^ B.card := by simp
  have h2 : ∏ j ∈ I, (qs j : ℝ) ≤ X ^ I.card := by
    calc ∏ j ∈ I, (qs j : ℝ) ≤ ∏ _j ∈ I, X :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => hXq j)
      _ = X ^ I.card := by simp
  have h3 : X ^ I.card ≤ X ^ k := by
    apply pow_le_pow_right₀ hX
    calc I.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ I
      _ = k := by simp
  have h4 : 0 ≤ ∏ j ∈ I, (qs j : ℝ) := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have h5 : 0 ≤ ∏ p ∈ B, (p : ℝ) := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  rw [pow_add]
  exact mul_le_mul h1 (h2.trans h3) h4 (by positivity)

theorem count_step (hK : KorseltStatement) (L' : ℕ) (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (hqinj : Function.Injective qs)
    (hP : ∀ p ∈ P', p.Prime ∧ p - 1 ∣ L') (hq : ∀ j, (qs j).Prime ∧ qs j - 1 ∣ L')
    (hdisj : ∀ p ∈ P', ∀ j, p ≠ qs j)
    (X ℓ h ρ b0 : ℝ) (Ψ : ℝ → ℝ) (hΨ0 : ∀ v, 0 ≤ Ψ v) (hΨ1 : ∀ v, Ψ v ≤ 1)
    (hΨs : ∀ v, v ∉ Set.Ioo 0 h → Ψ v = 0)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hXp : ∀ p ∈ P', (p : ℝ) ≤ X) (hXq : ∀ j, (qs j : ℝ) ≤ X)
    (hX1 : 1 < X) (hb0 : 2 ≤ b0) (hb0def : b0 = ℓ / Real.log X - k) :
    Sexp L' P' qs ρ ℓ Ψ ≤
      ({n : ℕ | IsCarmichael n ∧ Real.exp ℓ < n ∧ (n : ℝ) < Real.exp (ℓ + h)}.ncard : ℝ) *
        ρ ^ b0 := by
  classical
  have hΛ : 0 < Real.log X := Real.log_pos hX1
  let nn : Finset ℕ × Finset (Fin k) → ℕ := fun BI => (∏ p ∈ BI.1, p) * ∏ j ∈ BI.2, qs j
  let g : Finset ℕ × Finset (Fin k) → ℝ := fun BI =>
    ρ ^ BI.1.card * (1 - ρ) ^ (P'.card - BI.1.card) * (1 / 2 : ℝ) ^ k *
      (if ((nn BI : ℕ) : ZMod L') = 1 then Ψ (Real.log (nn BI : ℝ) - ℓ) else 0)
  let S : Finset (Finset ℕ × Finset (Fin k)) :=
    P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset
  have hSexp : Sexp L' P' qs ρ ℓ Ψ = ∑ BI ∈ S, g BI := by
    unfold Sexp
    rw [Finset.sum_product]
  let G : Finset (Finset ℕ × Finset (Fin k)) :=
    S.filter (fun BI => ((nn BI : ℕ) : ZMod L') = 1 ∧ Real.exp ℓ < (nn BI : ℝ) ∧
      (nn BI : ℝ) < Real.exp (ℓ + h))
  have hnnpos : ∀ BI ∈ S, 0 < nn BI := by
    intro BI hBI
    have hB : BI.1 ⊆ P' := Finset.mem_powerset.1 (Finset.mem_product.1 hBI).1
    rw [show nn BI = ∏ x ∈ BI.1 ∪ BI.2.image qs, x from cnt_prod_eq qs hqinj P' hdisj BI.1 hB BI.2]
    exact Finset.prod_pos (fun x hx =>
      (cnt_Tprime qs P' (fun p hp => (hP p hp).1) (fun j => (hq j).1) BI.1 hB BI.2 x hx).pos)
  have hsum1 : ∑ BI ∈ G, g BI = ∑ BI ∈ S, g BI := by
    apply Finset.sum_filter_of_ne
    intro BI hBI hne
    have hpos : (0 : ℝ) < (nn BI : ℝ) := by exact_mod_cast hnnpos BI hBI
    by_cases hmod : ((nn BI : ℕ) : ZMod L') = 1
    · have hΨne : Ψ (Real.log (nn BI : ℝ) - ℓ) ≠ 0 := by
        intro h0
        apply hne
        simp [g, hmod, h0]
      have hmem : Real.log (nn BI : ℝ) - ℓ ∈ Set.Ioo 0 h := by
        by_contra hn; exact hΨne (hΨs _ hn)
      obtain ⟨hm1, hm2⟩ := hmem
      refine ⟨hmod, ?_, ?_⟩
      · exact (Real.lt_log_iff_exp_lt hpos).1 (by linarith)
      · exact (Real.log_lt_iff_lt_exp hpos).1 (by linarith)
    · exfalso; apply hne; simp [g, hmod]
  have hbound : ∀ BI ∈ G, g BI ≤ ρ ^ b0 := by
    intro BI hBI
    have hBI' := Finset.mem_filter.1 hBI
    have hS := hBI'.1
    obtain ⟨hmod, hlo, hhi⟩ := hBI'.2
    have hB : BI.1 ⊆ P' := Finset.mem_powerset.1 (Finset.mem_product.1 hS).1
    have hle := cnt_prod_le X hX1.le qs P' hXp hXq BI.1 hB BI.2
    have hlt : Real.exp ℓ < X ^ (BI.1.card + k) := lt_of_lt_of_le hlo hle
    have hlog : ℓ < ((BI.1.card + k : ℕ) : ℝ) * Real.log X := by
      have := Real.log_lt_log (Real.exp_pos ℓ) hlt
      rwa [Real.log_exp, Real.log_pow] at this
    have hcard : b0 < (BI.1.card : ℝ) := by
      rw [hb0def]
      have : ℓ / Real.log X < (BI.1.card : ℝ) + k := by
        rw [div_lt_iff₀ hΛ]; push_cast at hlog; linarith
      linarith
    have hw : ρ ^ BI.1.card * (1 - ρ) ^ (P'.card - BI.1.card) * (1 / 2 : ℝ) ^ k *
        (if ((nn BI : ℕ) : ZMod L') = 1 then Ψ (Real.log (nn BI : ℝ) - ℓ) else 0) ≤
        ρ ^ BI.1.card := by
      rw [if_pos hmod]
      have a1 : 0 ≤ ρ ^ BI.1.card := by positivity
      have a2 : (1 - ρ) ^ (P'.card - BI.1.card) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have a3 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have a2' : 0 ≤ (1 - ρ) ^ (P'.card - BI.1.card) := pow_nonneg (by linarith) _
      have a3' : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
      calc ρ ^ BI.1.card * (1 - ρ) ^ (P'.card - BI.1.card) * (1 / 2 : ℝ) ^ k *
            Ψ (Real.log (nn BI : ℝ) - ℓ)
          ≤ ρ ^ BI.1.card * (1 - ρ) ^ (P'.card - BI.1.card) * (1 / 2 : ℝ) ^ k :=
            mul_le_of_le_one_right (by positivity) (hΨ1 _)
        _ ≤ ρ ^ BI.1.card * (1 - ρ) ^ (P'.card - BI.1.card) :=
            mul_le_of_le_one_right (by positivity) a3
        _ ≤ ρ ^ BI.1.card := mul_le_of_le_one_right a1 a2
    refine hw.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hcard.le
  have hsum2 : ∑ BI ∈ G, g BI ≤ (G.card : ℝ) * ρ ^ b0 := by
    calc ∑ BI ∈ G, g BI ≤ ∑ _BI ∈ G, ρ ^ b0 := Finset.sum_le_sum hbound
      _ = (G.card : ℝ) * ρ ^ b0 := by rw [Finset.sum_const, nsmul_eq_mul]
  -- G injects into the Carmichael numbers
  have hGmap : ∀ BI ∈ G, nn BI ∈ {n : ℕ | IsCarmichael n ∧ Real.exp ℓ < n ∧ (n : ℝ) < Real.exp (ℓ + h)} := by
    intro BI hBI
    have hBI' := Finset.mem_filter.1 hBI
    have hS := hBI'.1
    obtain ⟨hmod, hlo, hhi⟩ := hBI'.2
    have hB : BI.1 ⊆ P' := Finset.mem_powerset.1 (Finset.mem_product.1 hS).1
    have hle := cnt_prod_le X hX1.le qs P' hXp hXq BI.1 hB BI.2
    have hlt : Real.exp ℓ < X ^ (BI.1.card + k) := lt_of_lt_of_le hlo hle
    have hlog : ℓ < ((BI.1.card + k : ℕ) : ℝ) * Real.log X := by
      have := Real.log_lt_log (Real.exp_pos ℓ) hlt
      rwa [Real.log_exp, Real.log_pow] at this
    have hcard : b0 < (BI.1.card : ℝ) := by
      rw [hb0def]
      have : ℓ / Real.log X < (BI.1.card : ℝ) + k := by
        rw [div_lt_iff₀ hΛ]; push_cast at hlog; linarith
      linarith
    have hc2 : 2 ≤ BI.1.card := by
      have : (2 : ℝ) < BI.1.card := by linarith
      exact_mod_cast this.le
    exact ⟨carm_BI hK L' P' qs hqinj hP hq hdisj BI.1 hB BI.2 hc2 hmod, hlo, hhi⟩
  have hinj : Set.InjOn nn (G : Set (Finset ℕ × Finset (Fin k))) := by
    intro BI hBI BI' hBI' heq
    have hS := (Finset.mem_filter.1 (Finset.mem_coe.1 hBI)).1
    have hS' := (Finset.mem_filter.1 (Finset.mem_coe.1 hBI')).1
    have hB : BI.1 ⊆ P' := Finset.mem_powerset.1 (Finset.mem_product.1 hS).1
    have hB' : BI'.1 ⊆ P' := Finset.mem_powerset.1 (Finset.mem_product.1 hS').1
    obtain ⟨e1, e2⟩ := cnt_inj qs hqinj P' (fun p hp => (hP p hp).1) (fun j => (hq j).1) hdisj
      BI.1 BI'.1 hB hB' BI.2 BI'.2 heq
    exact Prod.ext e1 e2
  have hfin : {n : ℕ | IsCarmichael n ∧ Real.exp ℓ < n ∧ (n : ℝ) < Real.exp (ℓ + h)}.Finite := by
    apply (Set.finite_le_nat ⌈Real.exp (ℓ + h)⌉₊).subset
    intro n hn
    have h1 : (n : ℝ) < Real.exp (ℓ + h) := hn.2.2
    have h2 : (n : ℝ) < ⌈Real.exp (ℓ + h)⌉₊ := lt_of_lt_of_le h1 (Nat.le_ceil _)
    have h3 : n < ⌈Real.exp (ℓ + h)⌉₊ := by exact_mod_cast h2
    exact h3.le
  have hcardle : G.card ≤ {n : ℕ | IsCarmichael n ∧ Real.exp ℓ < n ∧ (n : ℝ) < Real.exp (ℓ + h)}.ncard := by
    have h1 : (G.image nn).card = G.card := Finset.card_image_of_injOn hinj
    rw [← h1, ← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ hfin
    intro n hn
    obtain ⟨BI, hBI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hn)
    exact hGmap BI hBI
  have hrpos : 0 ≤ ρ ^ b0 := Real.rpow_nonneg hρ0.le _
  rw [hSexp, ← hsum1]
  refine hsum2.trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardle) hrpos

end CarmichaelShort.T11

theorem solution (hK : T11.KorseltStatement) (L' : ℕ) (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (hqinj : Function.Injective qs)
    (hP : ∀ p ∈ P', p.Prime ∧ p - 1 ∣ L') (hq : ∀ j, (qs j).Prime ∧ qs j - 1 ∣ L')
    (hdisj : ∀ p ∈ P', ∀ j, p ≠ qs j)
    (X ℓ h ρ b0 : ℝ) (Ψ : ℝ → ℝ) (hΨ0 : ∀ v, 0 ≤ Ψ v) (hΨ1 : ∀ v, Ψ v ≤ 1)
    (hΨs : ∀ v, v ∉ Set.Ioo 0 h → Ψ v = 0)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hXp : ∀ p ∈ P', (p : ℝ) ≤ X) (hXq : ∀ j, (qs j : ℝ) ≤ X)
    (hX1 : 1 < X) (hb0 : 2 ≤ b0) (hb0def : b0 = ℓ / Real.log X - k) :
    T11.Sexp L' P' qs ρ ℓ Ψ ≤
      ({n : ℕ | IsCarmichael n ∧ Real.exp ℓ < n ∧ (n : ℝ) < Real.exp (ℓ + h)}.ncard : ℝ) *
        ρ ^ b0 :=
  T11.count_step hK L' P' qs hqinj hP hq hdisj X ℓ h ρ b0 Ψ hΨ0 hΨ1 hΨs hρ0 hρ1 hXp hXq hX1 hb0 hb0def
