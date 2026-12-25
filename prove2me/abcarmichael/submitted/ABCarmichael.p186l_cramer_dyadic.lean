import Mathlib
import Definitions.Def_HughesCSP_Cof2Defs
import Theorems.Thm_OAI_Erdos970_ErdosPrimeInputs_AffinePrimeSieve_affine_sieve_error
import Theorems.Thm_ArtinPrimitiveRoots_mertens_prime_reciprocals
open Real Filter
open scoped Topology

lemma p186l_window (α β : ℝ) (hα : 0 < α) (hαβ : α < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c ≤ ∑ p ∈ (Finset.range (⌊x ^ β⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ^ α < p),
        (1 : ℝ) / p := by
  have h := ArtinPrimitiveRoots.mertens_prime_reciprocals α β hα hαβ
  have hpos : 0 < Real.log (β / α) := Real.log_pos ((one_lt_div hα).2 hαβ)
  refine ⟨Real.log (β / α) / 2, by positivity, ?_⟩
  exact h.eventually_const_le (by linarith)

lemma p186l_family (θ ε : ℝ) (hθ : 0 < θ) (hε : 0 < ε) (j : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∃ S : Finset ℕ,
      (∀ M ∈ S, x ^ ((j:ℝ) * θ + ε * ((j:ℝ) * ((j:ℝ) - 1) / 2)) ≤ (M:ℝ) ∧
          (M:ℝ) ≤ x ^ ((j:ℝ) * θ + ε * ((j:ℝ) * ((j:ℝ) + 1) / 2)) ∧
          ∀ q ∈ M.primeFactors, x ^ θ < (q:ℝ) ∧ (q:ℝ) ≤ x ^ (θ + (j:ℝ) * ε)) ∧
      c ≤ ∑ M ∈ S, (1:ℝ) / M := by
  induction j with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    refine ⟨{1}, ?_, by simp⟩
    intro M hM
    rw [Finset.mem_singleton] at hM
    subst hM
    simp
  | succ j ih =>
    obtain ⟨c, hc, hev⟩ := ih
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    obtain ⟨d, hd, hwin⟩ := p186l_window (θ + j * ε) (θ + ((j:ℝ) + 1) * ε)
      (by positivity) (by nlinarith)
    refine ⟨c * d, mul_pos hc hd, ?_⟩
    filter_upwards [hev, hwin, eventually_gt_atTop (1:ℝ)] with x hxS hxW hx1
    obtain ⟨S, hS, hSsum⟩ := hxS
    have hx0 : (0:ℝ) < x := by linarith
    set W := (Finset.range (⌊x ^ (θ + ((j:ℝ) + 1) * ε)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ x ^ (θ + (j:ℝ) * ε) < p) with hW
    have hWmem : ∀ p ∈ W, p.Prime ∧ x ^ (θ + (j:ℝ) * ε) < (p:ℝ) ∧
        (p:ℝ) ≤ x ^ (θ + ((j:ℝ) + 1) * ε) := by
      intro p hp
      rw [hW, Finset.mem_filter, Finset.mem_range] at hp
      refine ⟨hp.2.1, hp.2.2, ?_⟩
      have h1 : p ≤ ⌊x ^ (θ + ((j:ℝ) + 1) * ε)⌋₊ := by omega
      exact (Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))
    have hSpos : ∀ M ∈ S, 0 < M := by
      intro M hM
      have h1 := (hS M hM).1
      have h2 : (0:ℝ) < x ^ ((j:ℝ) * θ + ε * ((j:ℝ) * ((j:ℝ) - 1) / 2)) := by positivity
      have : (0:ℝ) < M := lt_of_lt_of_le h2 h1
      exact_mod_cast this
    refine ⟨(S ×ˢ W).image (fun pr => pr.1 * pr.2), ?_, ?_⟩
    · intro N hN
      rw [Finset.mem_image] at hN
      obtain ⟨⟨M, p⟩, hMp, rfl⟩ := hN
      rw [Finset.mem_product] at hMp
      obtain ⟨hM, hp⟩ := hMp
      obtain ⟨hpp, hp1, hp2⟩ := hWmem p hp
      obtain ⟨hS1, hS2, hS3⟩ := hS M hM
      have hMpos := hSpos M hM
      have hppos : 0 < p := hpp.pos
      simp only
      refine ⟨?_, ?_, ?_⟩
      · have e : ((j+1:ℕ):ℝ) * θ + ε * (((j+1:ℕ):ℝ) * (((j+1:ℕ):ℝ) - 1) / 2) =
            ((j:ℝ) * θ + ε * ((j:ℝ) * ((j:ℝ) - 1) / 2)) + (θ + (j:ℝ) * ε) := by
          push_cast; ring
        rw [e, Real.rpow_add hx0]
        push_cast
        have h3 : x ^ (θ + (j:ℝ) * ε) ≤ (p:ℝ) := hp1.le
        exact mul_le_mul hS1 h3 (by positivity) (by positivity)
      · have e : ((j+1:ℕ):ℝ) * θ + ε * (((j+1:ℕ):ℝ) * (((j+1:ℕ):ℝ) + 1) / 2) =
            ((j:ℝ) * θ + ε * ((j:ℝ) * ((j:ℝ) + 1) / 2)) + (θ + ((j:ℝ) + 1) * ε) := by
          push_cast; ring
        rw [e, Real.rpow_add hx0]
        push_cast
        exact mul_le_mul hS2 hp2 (by positivity) (by positivity)
      · intro q hq
        rw [Nat.primeFactors_mul hMpos.ne' hppos.ne', Finset.mem_union] at hq
        have hmono : x ^ (θ + (j:ℝ) * ε) ≤ x ^ (θ + ((j:ℝ) + 1) * ε) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by nlinarith)
        have hmono2 : x ^ θ ≤ x ^ (θ + (j:ℝ) * ε) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by nlinarith)
        rcases hq with hq | hq
        · obtain ⟨a1, a2⟩ := hS3 q hq
          refine ⟨a1, ?_⟩
          push_cast
          exact a2.trans hmono
        · rw [hpp.primeFactors, Finset.mem_singleton] at hq
          subst hq
          push_cast
          exact ⟨lt_of_le_of_lt hmono2 hp1, hp2⟩
    · rw [Finset.sum_image]
      · rw [Finset.sum_product]
        have hrw : ∀ M ∈ S, ∑ p ∈ W, (1:ℝ) / ((M * p : ℕ) : ℝ) =
            (1 / (M:ℝ)) * ∑ p ∈ W, (1:ℝ) / p := by
          intro M _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          push_cast
          rw [one_div, one_div, one_div, mul_inv]
        rw [Finset.sum_congr rfl hrw, ← Finset.sum_mul]
        have hd' : d ≤ ∑ p ∈ W, (1:ℝ) / p := hxW
        exact mul_le_mul hSsum hd' hd.le
          (Finset.sum_nonneg (fun M _ => by positivity))
      · rintro ⟨M, p⟩ hMp ⟨M', p'⟩ hMp' heq
        rw [Finset.mem_coe, Finset.mem_product] at hMp hMp'
        simp only at heq hMp hMp'
        obtain ⟨hM, hp⟩ := hMp
        obtain ⟨hM', hp'⟩ := hMp'
        obtain ⟨hpp, hp1, hp2⟩ := hWmem p hp
        obtain ⟨hpp', hp1', hp2'⟩ := hWmem p' hp'
        have hdvd : p ∣ M' * p' := ⟨M, by rw [← heq]; ring⟩
        rcases (Nat.Prime.dvd_mul hpp).1 hdvd with h | h
        · exfalso
          have hq : p ∈ M'.primeFactors :=
            Nat.mem_primeFactors.2 ⟨hpp, h, (hSpos M' hM').ne'⟩
          have := ((hS M' hM').2.2 p hq).2
          linarith
        · have hpeq : p = p' := (Nat.prime_dvd_prime_iff_eq hpp hpp').1 h
          subst hpeq
          have : M = M' := Nat.eq_of_mul_eq_mul_right hpp.pos heq
          subst this
          rfl

lemma p186l_params (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1/2) :
    ∃ (j : ℕ) (θ ε β : ℝ), 0 < β ∧ β < θ ∧ 0 < ε ∧ θ + (j:ℝ) * ε ≤ t ∧
      1 - β ≤ (j:ℝ) * θ + ε * ((j:ℝ) * ((j:ℝ) - 1) / 2) ∧
      (j:ℝ) * θ + ε * ((j:ℝ) * ((j:ℝ) + 1) / 2) ≤ 1 - β / 2 := by
  set j : ℕ := ⌈2 / t⌉₊ with hj
  have hj1 : 2 / t ≤ (j:ℝ) := Nat.le_ceil _
  have hj2 : (j:ℝ) < 2 / t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hjt1 : 2 ≤ (j:ℝ) * t := by
    have := mul_le_mul_of_nonneg_right hj1 ht0.le
    rwa [div_mul_cancel₀ _ ht0.ne'] at this
  have hjt2 : (j:ℝ) * t < 2 + t := by
    have := mul_lt_mul_of_pos_right hj2 ht0
    rw [add_mul, div_mul_cancel₀ _ ht0.ne'] at this
    linarith
  have hjpos : (0:ℝ) < j := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  set β := t / 8 with hβ
  set ε := β / (2 * j) with hε
  set θ := (1 - β) / j - ε * ((j:ℝ) - 1) / 2 with hθ
  have hεpos : 0 < ε := by positivity
  have hβpos : 0 < β := by positivity
  have hεj : ε * j = β / 2 := by rw [hε]; field_simp
  have hlo : (j:ℝ) * θ + ε * ((j:ℝ) * ((j:ℝ) - 1) / 2) = 1 - β := by
    rw [hθ]; field_simp; ring
  refine ⟨j, θ, ε, β, hβpos, ?_, hεpos, ?_, hlo.ge, ?_⟩
  · -- β < θ
    have h1 : (j:ℝ) * θ = (1 - β) - ε * ((j:ℝ) * ((j:ℝ) - 1) / 2) := by linarith
    -- j * θ > j * β
    have h2 : ε * ((j:ℝ) * ((j:ℝ) - 1) / 2) ≤ t / 32 * (j:ℝ) * 0 + t / 32 * ((j:ℝ) - 1) := by
      have : ε * ((j:ℝ) * ((j:ℝ) - 1) / 2) = (t / 32) * ((j:ℝ) - 1) := by
        rw [hε, hβ]; field_simp; ring
      rw [this]; ring_nf; linarith
    have h3 : (j:ℝ) * β < (j:ℝ) * θ := by
      rw [h1, hβ]
      nlinarith
    exact lt_of_mul_lt_mul_left h3 hjpos.le
  · -- θ + j ε ≤ t
    have : (j:ℝ) * (θ + j * ε) ≤ (j:ℝ) * t := by
      have e1 : (j:ℝ) * θ = (1 - β) - ε * ((j:ℝ) * ((j:ℝ) - 1) / 2) := by linarith
      have e2 : ε * ((j:ℝ) * ((j:ℝ) - 1) / 2) ≥ 0 := by
        apply mul_nonneg hεpos.le
        have : (1:ℝ) ≤ j := by nlinarith
        nlinarith
      have e3 : (j:ℝ) * (j * ε) = j * (β/2) := by rw [← hεj]; ring
      nlinarith
    exact le_of_mul_le_mul_left this hjpos
  · have : (j:ℝ) * θ + ε * ((j:ℝ) * ((j:ℝ) + 1) / 2) = (1 - β) + ε * j := by
      have : ε * ((j:ℝ) * ((j:ℝ) + 1) / 2) = ε * ((j:ℝ) * ((j:ℝ) - 1) / 2) + ε * j := by ring
      rw [this]; linarith
    rw [this, hεj]; linarith

lemma p186l_prod_telescope (N : ℕ) (hN : 1 ≤ N) :
    ∏ k ∈ Finset.Icc 2 N, ((k:ℝ) / ((k:ℝ) - 1)) = N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    push_cast
    have : (N:ℝ) ≠ 0 := by positivity
    have h : ((N:ℝ) + 1) - 1 = N := by ring
    rw [h]
    field_simp

lemma p186l_cZ_pos (w : ℝ) : 0 < HughesCSP.Rough.cZ w := by
  unfold HughesCSP.Rough.cZ
  apply Finset.prod_pos
  intro p hp
  have hp2 : 2 ≤ p := (Finset.mem_filter.1 hp).2.two_le
  have : (2:ℝ) ≤ p := by exact_mod_cast hp2
  apply div_pos <;> linarith

lemma p186l_cZ_le (w : ℝ) (hw : 1 ≤ w) : HughesCSP.Rough.cZ w ≤ w := by
  unfold HughesCSP.Rough.cZ
  have hN : 1 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have hsub : (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime ⊆ Finset.Icc 2 ⌊w⌋₊ := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.2.two_le, hp.1.2⟩
  calc ∏ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime, (p:ℝ) / ((p:ℝ) - 1)
      ≤ ∏ k ∈ Finset.Icc 2 ⌊w⌋₊, ((k:ℝ) / ((k:ℝ) - 1)) := by
        apply Finset.prod_le_prod_of_subset_of_one_le hsub
        · intro p hp
          have hp2 : 2 ≤ p := (Finset.mem_filter.1 hp).2.two_le
          have : (2:ℝ) ≤ p := by exact_mod_cast hp2
          apply div_nonneg <;> linarith
        · intro k hk _
          rw [Finset.mem_Icc] at hk
          have : (2:ℝ) ≤ k := by exact_mod_cast hk.1
          rw [le_div_iff₀ (by linarith)]
          linarith
    _ = ⌊w⌋₊ := p186l_prod_telescope _ hN
    _ ≤ w := Nat.floor_le (by linarith)

lemma p186l_euler_cZ (w : ℝ) :
    OAI.Erdos970.ErdosPrimeInputs.SubsetPrimeSieve.euler
        ((Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime) * HughesCSP.Rough.cZ w = 1 := by
  unfold OAI.Erdos970.ErdosPrimeInputs.SubsetPrimeSieve.euler HughesCSP.Rough.cZ
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro p hp
  have hp2 : 2 ≤ p := (Finset.mem_filter.1 hp).2.two_le
  have : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have h1 : (p:ℝ) ≠ 0 := by positivity
  have h2 : (p:ℝ) - 1 ≠ 0 := by linarith
  field_simp


lemma p186l_fiber (b : ℤ) (M : ℕ) (J w : ℝ) (hw : 2 ≤ w) (hJ0 : 0 ≤ J)
    (hcop : ∀ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime, M.Coprime p) :
    J / 2 - 2 * w * w ^ (480024:ℝ) ≤
      HughesCSP.Rough.cZ w *
        (OAI.Erdos970.ErdosPrimeInputs.AffinePrimeSieve.survivors ⌊J⌋₊
          b M ((Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime)).card := by
  set P := (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime with hP
  have hNJ : |((⌊J⌋₊ : ℕ) : ℝ) - J| ≤ 1 := by
    have h1 := Nat.floor_le hJ0
    have h2 := Nat.lt_floor_add_one J
    rw [abs_le]; constructor <;> linarith
  have hsieve := OAI.Erdos970.ErdosPrimeInputs.AffinePrimeSieve.affine_sieve_error
    ⌊J⌋₊ b M w 480024 J P hw (by norm_num) hJ0 hNJ
    (fun p hp => (Finset.mem_filter.1 hp).2)
    (fun p hp => by
      have := (Finset.mem_filter.1 hp).1
      rw [Finset.mem_Icc] at this
      exact (Nat.cast_le.2 this.2).trans (Nat.floor_le (by linarith)))
    hcop
  set card := ((OAI.Erdos970.ErdosPrimeInputs.AffinePrimeSieve.survivors ⌊J⌋₊ b M P).card : ℝ)
    with hcard
  set E := OAI.Erdos970.ErdosPrimeInputs.SubsetPrimeSieve.euler P with hE
  have hEc := p186l_euler_cZ w
  have hcZ := p186l_cZ_pos w
  have hcZle := p186l_cZ_le w (by linarith)
  have hexp : Real.exp (-(480024:ℝ) / 96) ≤ 1 / 2 := by
    have h1 : (2:ℝ) ≤ Real.exp ((480024:ℝ) / 96) := by
      have := Real.add_one_le_exp ((480024:ℝ) / 96)
      linarith
    rw [show -(480024:ℝ) / 96 = -((480024:ℝ) / 96) by ring, Real.exp_neg]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hE0 : 0 ≤ E := by
    rw [hE]
    unfold OAI.Erdos970.ErdosPrimeInputs.SubsetPrimeSieve.euler
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.1 hp).2.two_le
    have : (2:ℝ) ≤ p := by exact_mod_cast hp2
    have : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hw0 : 0 ≤ w ^ (480024:ℝ) := Real.rpow_nonneg (by linarith) _
  have h3 : card ≥ J * E - (J * E * Real.exp (-(480024:ℝ) / 96) + 2 * w ^ (480024:ℝ)) := by
    have := (abs_le.1 hsieve).1
    linarith
  have h4 : J * E * Real.exp (-(480024:ℝ) / 96) ≤ J * E * (1/2) := by
    apply mul_le_mul_of_nonneg_left hexp (mul_nonneg hJ0 hE0)
  have h5 : card ≥ J * E / 2 - 2 * w ^ (480024:ℝ) := by linarith
  have h6 : HughesCSP.Rough.cZ w * card ≥
      HughesCSP.Rough.cZ w * (J * E / 2 - 2 * w ^ (480024:ℝ)) :=
    mul_le_mul_of_nonneg_left h5 hcZ.le
  have h7 : HughesCSP.Rough.cZ w * (J * E / 2 - 2 * w ^ (480024:ℝ)) =
      J / 2 - 2 * HughesCSP.Rough.cZ w * w ^ (480024:ℝ) := by
    have : HughesCSP.Rough.cZ w * (J * E) = J := by
      rw [show HughesCSP.Rough.cZ w * (J * E) = J * (E * HughesCSP.Rough.cZ w) by ring, hEc]; ring
    nlinarith [this]
  have h8 : 2 * HughesCSP.Rough.cZ w * w ^ (480024:ℝ) ≤ 2 * w * w ^ (480024:ℝ) := by
    have := mul_le_mul_of_nonneg_right hcZle hw0
    linarith
  linarith

lemma p186l_main (a : ℤ) (α B β θ c x : ℝ) (S : Finset ℕ)
    (hβ0 : 0 < β) (hβθ : β < θ) (hθα : θ ≤ α)
    (hx1 : 1 < x) (hxa : 2 * |(a:ℝ)| ≤ x) (hx3 : 3 * x ^ β < x ^ θ)
    (hx4 : |(a:ℝ)| + 1 ≤ x ^ (1 - β))
    (hw2 : 2 ≤ Real.log x ^ B) (hwθ : Real.log x ^ B < x ^ θ)
    (hS1 : ∀ M ∈ S, x ^ (1 - β) ≤ (M:ℝ))
    (hS2 : ∀ M ∈ S, (M:ℝ) ≤ x ^ (1 - β / 2))
    (hS3 : ∀ M ∈ S, ∀ q ∈ M.primeFactors, x ^ θ < (q:ℝ) ∧ (q:ℝ) ≤ x ^ α)
    (hc : 0 ≤ c) (hsum : c ≤ ∑ M ∈ S, (1:ℝ) / M)
    (herr : 2 * Real.log x ^ B * (Real.log x ^ B) ^ (480024:ℝ) * x ^ (1 - β / 2) ≤ c / 8 * x) :
    c / 8 * x ≤ ∑ n ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n : ℕ => x < (n : ℝ)),
        HughesCSP.Cof2.Lw (Real.log x ^ B) n *
          (if a < (n : ℤ) ∧ ∀ q ∈ ((n : ℤ) - a).toNat.primeFactors, (q : ℝ) ≤ x ^ α
            then (1 : ℝ) else 0) := by
  classical
  have hx0 : (0:ℝ) < x := by linarith
  set w := Real.log x ^ B with hw
  set A : ℝ := (a:ℝ) with hA
  have hA1 : -(x/2) ≤ A := by have := neg_abs_le A; linarith
  have hA2 : A ≤ x / 2 := by have := le_abs_self A; linarith
  set P := (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime with hP
  set K : ℕ → ℕ := fun M => ⌊(x - A) / M⌋₊ with hK
  set surv : ℕ → Finset ℕ := fun M =>
    OAI.Erdos970.ErdosPrimeInputs.AffinePrimeSieve.survivors ⌊x / M⌋₊
      (a + (M:ℤ) * ((K M : ℤ) + 1)) M P with hsurv
  set mm : ℕ → ℕ → ℕ := fun M i => K M + 1 + i with hmm
  have hMpos : ∀ M ∈ S, (0:ℝ) < M := by
    intro M hM
    have := hS1 M hM
    have h2 : (0:ℝ) < x ^ (1 - β) := by positivity
    linarith
  have hrange : ∀ M ∈ S, (2 * x - A) / M ≤ 3 * x ^ β := by
    intro M hM
    have h1 := hS1 M hM
    have h2 : (0:ℝ) < x ^ (1 - β) := by positivity
    have h3 : x / x ^ (1 - β) = x ^ β := by
      rw [div_eq_iff h2.ne', ← Real.rpow_add hx0]
      have : β + (1 - β) = 1 := by ring
      rw [this, Real.rpow_one]
    calc (2 * x - A) / M ≤ (3 * x) / x ^ (1 - β) := by
          apply div_le_div₀ (by linarith) (by linarith) h2 h1
      _ = 3 * x ^ β := by rw [mul_div_assoc, h3]
  -- the two-sided bound for the cofactor
  have hmmb : ∀ M ∈ S, ∀ i ∈ surv M,
      (x - A) / M < (mm M i : ℝ) ∧ (mm M i : ℝ) ≤ (2 * x - A) / M := by
    intro M hM i hi
    have hMp := hMpos M hM
    have hi' : i < ⌊x / M⌋₊ := by
      have := hi
      simp only [hsurv, OAI.Erdos970.ErdosPrimeInputs.AffinePrimeSieve.survivors,
        Finset.mem_filter, Finset.mem_range] at this
      exact this.1
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ x / M := by
      have : i + 1 ≤ ⌊x / M⌋₊ := hi'
      calc ((i + 1 : ℕ) : ℝ) ≤ ((⌊x / M⌋₊ : ℕ) : ℝ) := Nat.cast_le.2 this
        _ ≤ _ := Nat.floor_le (div_nonneg hx0.le hMp.le)
    push_cast at h1
    have hK1 : ((K M : ℕ) : ℝ) ≤ (x - A) / M := Nat.floor_le (div_nonneg (by linarith) hMp.le)
    have hK2 : (x - A) / M < ((K M : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmmv : (mm M i : ℝ) = ((K M : ℕ) : ℝ) + 1 + i := by simp [hmm]
    have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have hsplit : (2 * x - A) / M = (x - A) / M + x / M := by
      field_simp; ring
    rw [hmmv]
    constructor
    · linarith
    · rw [hsplit]; linarith
  have hsmall : ∀ M ∈ S, ∀ i ∈ surv M, (mm M i : ℝ) < x ^ θ := by
    intro M hM i hi
    have := (hmmb M hM i hi).2
    linarith [hrange M hM]
  have hcop : ∀ M ∈ S, ∀ p ∈ P, M.Coprime p := by
    intro M hM p hp
    rw [hP, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp1, hp2⟩, hpp⟩ := hp
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
    intro hd
    have hMne : M ≠ 0 := by
      have := hMpos M hM
      exact_mod_cast this.ne'
    have hq : p ∈ M.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hd, hMne⟩
    have h1 := (hS3 M hM p hq).1
    have h2 : (p:ℝ) ≤ w := (Nat.cast_le.2 hp2).trans (Nat.floor_le (by linarith))
    linarith
  -- the map g
  set g : (Σ _ : ℕ, ℕ) → ℕ := fun p => (a + (p.1:ℤ) * ((mm p.1 p.2 : ℕ) : ℤ)).toNat with hg
  set 𝒮 : Finset (Σ _ : ℕ, ℕ) := S.sigma surv with h𝒮
  have hmem : ∀ p ∈ 𝒮, p.1 ∈ S ∧ p.2 ∈ surv p.1 := by
    intro p hp
    rw [h𝒮, Finset.mem_sigma] at hp
    exact hp
  have hval : ∀ p ∈ 𝒮, ((g p : ℕ) : ℤ) = a + (p.1:ℤ) * ((mm p.1 p.2 : ℕ) : ℤ) ∧
      ((g p : ℕ) : ℝ) = A + (p.1:ℝ) * ((mm p.1 p.2 : ℕ) : ℝ) ∧
      x - A < (p.1 : ℝ) * ((mm p.1 p.2 : ℕ) : ℝ) ∧
      (p.1 : ℝ) * ((mm p.1 p.2 : ℕ) : ℝ) ≤ 2 * x - A := by
    intro p hp
    obtain ⟨hM, hi⟩ := hmem p hp
    have hMp := hMpos p.1 hM
    obtain ⟨hb1, hb2⟩ := hmmb p.1 hM p.2 hi
    have h3 : x - A < (p.1 : ℝ) * ((mm p.1 p.2 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hMp] at hb1; linarith
    have h3' : (p.1 : ℝ) * ((mm p.1 p.2 : ℕ) : ℝ) ≤ 2 * x - A := by
      rw [le_div_iff₀ hMp] at hb2; linarith
    have h5 : (0:ℤ) ≤ a + (p.1:ℤ) * ((mm p.1 p.2 : ℕ) : ℤ) := by
      have h6 : (0:ℝ) ≤ (a:ℝ) + (p.1:ℝ) * ((mm p.1 p.2 : ℕ) : ℝ) := by
        rw [← hA]; linarith
      exact_mod_cast h6
    have h1 : ((g p : ℕ) : ℤ) = a + (p.1:ℤ) * ((mm p.1 p.2 : ℕ) : ℤ) := by
      simp only [hg]
      exact Int.toNat_of_nonneg h5
    refine ⟨h1, ?_, h3, h3'⟩
    have : (((g p : ℕ) : ℤ) : ℝ) = ((a + (p.1:ℤ) * ((mm p.1 p.2 : ℕ) : ℤ) : ℤ) : ℝ) := by rw [h1]
    push_cast at this
    simpa [hA] using this
  have hgn : ∀ p ∈ 𝒮, g p ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n : ℕ => x < (n : ℝ)) := by
    intro p hp
    obtain ⟨_, hge, h3, h3'⟩ := hval p hp
    have hgt : x < ((g p : ℕ) : ℝ) := by rw [hge]; linarith
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hgt⟩
    · have : (1:ℝ) ≤ ((g p : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    · apply Nat.le_floor
      rw [hge]; linarith
  have hcopS : ∀ r ∈ S, ∀ M' ∈ S, ∀ i ∈ surv M', Nat.Coprime r (mm M' i) := by
    intro r hr M' hM' i hi
    apply Nat.coprime_of_dvd
    intro k hk hkr hki
    have hrne : r ≠ 0 := by
      have := hMpos r hr
      exact_mod_cast this.ne'
    have h1 := (hS3 r hr k (Nat.mem_primeFactors.2 ⟨hk, hkr, hrne⟩)).1
    have h2 : k ≤ mm M' i := Nat.le_of_dvd (by simp [hmm]) hki
    have h3 := hsmall M' hM' i hi
    have : (k:ℝ) ≤ (mm M' i : ℝ) := by exact_mod_cast h2
    linarith
  have hinj : ∀ p ∈ 𝒮, ∀ q ∈ 𝒮, g p = g q → p = q := by
    intro p hp q hq hpq
    obtain ⟨hMp, hip⟩ := hmem p hp
    obtain ⟨hMq, hiq⟩ := hmem q hq
    have hvp := (hval p hp).1
    have hvq := (hval q hq).1
    have heq : (p.1:ℤ) * ((mm p.1 p.2 : ℕ) : ℤ) = (q.1:ℤ) * ((mm q.1 q.2 : ℕ) : ℤ) := by
      have h := hvp
      rw [hpq, hvq] at h
      linarith
    have heqN : p.1 * mm p.1 p.2 = q.1 * mm q.1 q.2 := by exact_mod_cast heq
    have hd1 : p.1 ∣ q.1 := by
      have h : p.1 ∣ q.1 * mm q.1 q.2 := ⟨mm p.1 p.2, heqN.symm⟩
      exact (hcopS p.1 hMp q.1 hMq q.2 hiq).dvd_of_dvd_mul_right h
    have hd2 : q.1 ∣ p.1 := by
      have h : q.1 ∣ p.1 * mm p.1 p.2 := ⟨mm q.1 q.2, heqN⟩
      exact (hcopS q.1 hMq p.1 hMp p.2 hip).dvd_of_dvd_mul_right h
    have hMeq : p.1 = q.1 := Nat.dvd_antisymm hd1 hd2
    have hpos : 0 < p.1 := by
      have := hMpos p.1 hMp
      exact_mod_cast this
    have hi : mm p.1 p.2 = mm q.1 q.2 := by
      rw [← hMeq] at heqN ⊢
      exact Nat.eq_of_mul_eq_mul_left hpos heqN
    obtain ⟨M1, i1⟩ := p
    obtain ⟨M2, i2⟩ := q
    simp only at hMeq hi
    subst hMeq
    have : i1 = i2 := by simp only [hmm] at hi; omega
    subst this
    rfl
  have hterm : ∀ p ∈ 𝒮, HughesCSP.Cof2.Lw w (g p) *
      (if a < ((g p : ℕ) : ℤ) ∧ ∀ q ∈ (((g p : ℕ) : ℤ) - a).toNat.primeFactors, (q : ℝ) ≤ x ^ α
        then (1 : ℝ) else 0) = HughesCSP.Rough.cZ w := by
    intro p hp
    obtain ⟨hM, hi⟩ := hmem p hp
    obtain ⟨h1, _, h3, _⟩ := hval p hp
    have hMne : p.1 ≠ 0 := by
      have := hMpos p.1 hM
      exact_mod_cast this.ne'
    have hmmne : mm p.1 p.2 ≠ 0 := by simp [hmm]
    have hdiff : (((g p : ℕ) : ℤ) - a).toNat = p.1 * mm p.1 p.2 := by
      rw [h1]
      have : a + (p.1:ℤ) * ((mm p.1 p.2 : ℕ) : ℤ) - a = ((p.1 * mm p.1 p.2 : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
    have hcond : a < ((g p : ℕ) : ℤ) ∧
        ∀ q ∈ (((g p : ℕ) : ℤ) - a).toNat.primeFactors, (q : ℝ) ≤ x ^ α := by
      constructor
      · rw [h1]
        have : (0:ℤ) < (p.1:ℤ) * ((mm p.1 p.2 : ℕ) : ℤ) := by
          have hpos1 : 0 < p.1 := Nat.pos_of_ne_zero hMne
          have hpos2 : 0 < mm p.1 p.2 := Nat.pos_of_ne_zero hmmne
          positivity
        linarith
      · rw [hdiff]
        intro q hq
        rw [Nat.primeFactors_mul hMne hmmne, Finset.mem_union] at hq
        rcases hq with hq | hq
        · exact (hS3 p.1 hM q hq).2
        · have h5 : q ≤ mm p.1 p.2 := Nat.le_of_mem_primeFactors hq
          have h6 := hsmall p.1 hM p.2 hi
          have h7 : (q:ℝ) ≤ (mm p.1 p.2 : ℝ) := by exact_mod_cast h5
          have h8 : x ^ θ ≤ x ^ α := Real.rpow_le_rpow_of_exponent_le hx1.le hθα
          linarith
    have hvalue : OAI.Erdos970.ErdosPrimeInputs.AffinePrimeSieve.value
        (a + (p.1:ℤ) * ((K p.1 : ℤ) + 1)) p.1 p.2 =
        a + (p.1:ℤ) * ((mm p.1 p.2 : ℕ) : ℤ) := by
      unfold OAI.Erdos970.ErdosPrimeInputs.AffinePrimeSieve.value
      simp only [hmm]
      push_cast
      ring
    have hRZ : HughesCSP.ArcsMS.RZ w (g p) = 1 := by
      unfold HughesCSP.ArcsMS.RZ
      rw [if_pos]
      intro q hq
      by_contra hle
      rw [not_lt] at hle
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ g p := Nat.dvd_of_mem_primeFactors hq
      have hqP : q ∈ P := by
        rw [hP, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hqp.one_le, Nat.le_floor hle⟩, hqp⟩
      have hi' := hi
      simp only [hsurv, OAI.Erdos970.ErdosPrimeInputs.AffinePrimeSieve.survivors,
        Finset.mem_filter, Finset.mem_range] at hi'
      have hnot := hi'.2 q hqP
      apply hnot
      rw [hvalue, ← h1]
      exact Int.modEq_zero_iff_dvd.2 (Int.natCast_dvd_natCast.2 hqd)
    rw [if_pos hcond]
    unfold HughesCSP.Cof2.Lw
    rw [hRZ]
    ring
  have hcZ := p186l_cZ_pos w
  have hnn : ∀ n ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n : ℕ => x < (n : ℝ)),
      0 ≤ HughesCSP.Cof2.Lw w n *
      (if a < (n : ℤ) ∧ ∀ q ∈ ((n : ℤ) - a).toNat.primeFactors, (q : ℝ) ≤ x ^ α
        then (1 : ℝ) else 0) := by
    intro n _
    apply mul_nonneg
    · unfold HughesCSP.Cof2.Lw HughesCSP.ArcsMS.RZ
      apply mul_nonneg hcZ.le
      split_ifs <;> norm_num
    · split_ifs <;> norm_num
  have hsub : 𝒮.image g ⊆ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n : ℕ => x < (n : ℝ)) := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨p, hp, rfl⟩ := hn
    exact hgn p hp
  have hstep1 : ∑ n ∈ 𝒮.image g, HughesCSP.Cof2.Lw w n *
      (if a < (n : ℤ) ∧ ∀ q ∈ ((n : ℤ) - a).toNat.primeFactors, (q : ℝ) ≤ x ^ α
        then (1 : ℝ) else 0) = (𝒮.card : ℝ) * HughesCSP.Rough.cZ w := by
    rw [Finset.sum_image hinj, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hstep2 : (𝒮.card : ℝ) * HughesCSP.Rough.cZ w =
      ∑ M ∈ S, HughesCSP.Rough.cZ w * ((surv M).card : ℝ) := by
    rw [h𝒮, Finset.card_sigma, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun M _ => by ring)
  have hstep3 : ∑ M ∈ S, ((x / M) / 2 - 2 * w * w ^ (480024:ℝ)) ≤
      ∑ M ∈ S, HughesCSP.Rough.cZ w * ((surv M).card : ℝ) := by
    apply Finset.sum_le_sum
    intro M hM
    exact p186l_fiber _ M (x / M) w hw2 (div_nonneg hx0.le (hMpos M hM).le) (hcop M hM)
  have hstep4 : ∑ M ∈ S, ((x / M) / 2 - 2 * w * w ^ (480024:ℝ)) =
      x / 2 * ∑ M ∈ S, (1:ℝ) / M - (S.card : ℝ) * (2 * w * w ^ (480024:ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun M _ => by ring)
  have hcard : (S.card : ℝ) ≤ x ^ (1 - β / 2) := by
    have h1 : S ⊆ Finset.Icc 1 ⌊x ^ (1 - β / 2)⌋₊ := by
      intro M hM
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.le_floor (hS2 M hM)⟩
      have := hMpos M hM
      exact_mod_cast this
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc] at h2
    have h3 : (S.card : ℝ) ≤ ((⌊x ^ (1 - β / 2)⌋₊ : ℕ) : ℝ) := by
      have : S.card ≤ ⌊x ^ (1 - β / 2)⌋₊ := by omega
      exact_mod_cast this
    exact h3.trans (Nat.floor_le (by positivity))
  have hmain1 : x / 4 * c ≤ x / 2 * ∑ M ∈ S, (1:ℝ) / M := by
    have h1 : x / 4 ≤ x / 2 := by linarith
    exact mul_le_mul h1 hsum hc (by linarith)
  have hmain2 : (S.card : ℝ) * (2 * w * w ^ (480024:ℝ)) ≤ c / 8 * x := by
    have hw0 : 0 ≤ 2 * w * w ^ (480024:ℝ) := by
      have : 0 ≤ w ^ (480024:ℝ) := Real.rpow_nonneg (by linarith) _
      positivity
    calc (S.card : ℝ) * (2 * w * w ^ (480024:ℝ)) ≤ x ^ (1 - β / 2) * (2 * w * w ^ (480024:ℝ)) :=
          mul_le_mul_of_nonneg_right hcard hw0
      _ = 2 * w * w ^ (480024:ℝ) * x ^ (1 - β / 2) := by ring
      _ ≤ c / 8 * x := herr
  calc c / 8 * x ≤ x / 2 * ∑ M ∈ S, (1:ℝ) / M - (S.card : ℝ) * (2 * w * w ^ (480024:ℝ)) := by
        linarith
    _ = ∑ M ∈ S, ((x / M) / 2 - 2 * w * w ^ (480024:ℝ)) := hstep4.symm
    _ ≤ _ := hstep3
    _ = _ := hstep2.symm
    _ = _ := hstep1.symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hnn n hn)

theorem solution (a : ℤ) (α : ℝ) (hα : 0 < α) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c x₀ : ℝ, 0 < c ∧ ∀ x : ℝ, x₀ ≤ x →
      c * x ≤ ∑ n ∈ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n : ℕ => x < (n : ℝ)),
        HughesCSP.Cof2.Lw (Real.log x ^ B) n *
          (if a < (n : ℤ) ∧ ∀ q ∈ ((n : ℤ) - a).toNat.primeFactors, (q : ℝ) ≤ x ^ α
            then (1 : ℝ) else 0) := by
  obtain ⟨j, θ, ε, β, hβ0, hβθ, hε0, hθj, hlo, hhi⟩ :=
    p186l_params (min α (1/2)) (lt_min hα (by norm_num)) (min_le_right _ _)
  have hθ0 : 0 < θ := by linarith
  have hjε : 0 ≤ (j:ℝ) * ε := by positivity
  have hθα : θ + (j:ℝ) * ε ≤ α := hθj.trans (min_le_left _ _)
  have hθα' : θ ≤ α := by linarith
  have hθ12 : θ + (j:ℝ) * ε ≤ 1 / 2 := hθj.trans (min_le_right _ _)
  have hβ1 : β < 1 / 2 := by linarith
  obtain ⟨c, hc, hfam⟩ := p186l_family θ ε hθ0 hε0 j
  have e1 : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
  have e2 : ∀ᶠ x : ℝ in atTop, 2 * |(a:ℝ)| ≤ x := eventually_ge_atTop _
  have e3 : ∀ᶠ x : ℝ in atTop, 3 * x ^ β < x ^ θ := by
    have h := (tendsto_rpow_atTop (sub_pos.2 hβθ)).eventually_gt_atTop 3
    filter_upwards [h, eventually_gt_atTop (0:ℝ)] with x hx hx0
    have h1 : x ^ θ = x ^ β * x ^ (θ - β) := by
      rw [← Real.rpow_add hx0]; ring_nf
    rw [h1]
    have : 0 < x ^ β := by positivity
    nlinarith
  have e4 : ∀ᶠ x : ℝ in atTop, |(a:ℝ)| + 1 ≤ x ^ (1 - β) :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - β)).eventually_ge_atTop _
  have e5 : ∀ᶠ x : ℝ in atTop, Real.log x ^ B < x ^ θ := by
    have h := (isLittleO_log_rpow_rpow_atTop B hθ0).def (by norm_num : (0:ℝ) < 1 / 2)
    filter_upwards [h, eventually_gt_atTop (1:ℝ)] with x hx hx1
    have h0 : 0 < x ^ θ := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0] at hx
    have := le_abs_self (Real.log x ^ B)
    linarith
  have e6 : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log x ^ B := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2] with x hx
    calc (2:ℝ) ≤ Real.log x := hx
      _ = Real.log x ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log x ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) hB
  have e7 : ∀ᶠ x : ℝ in atTop,
      2 * Real.log x ^ B * (Real.log x ^ B) ^ (480024:ℝ) * x ^ (1 - β / 2) ≤ c / 8 * x := by
    have h := (isLittleO_log_rpow_rpow_atTop (B * (1 + 480024)) (by positivity : 0 < β / 2)).def
      (by positivity : (0:ℝ) < c / 16)
    filter_upwards [h, eventually_gt_atTop (1:ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hwpos : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hlog B
    have hw : Real.log x ^ B * (Real.log x ^ B) ^ (480024:ℝ) =
        Real.log x ^ (B * (1 + 480024)) := by
      rw [Real.rpow_mul hlog.le, Real.rpow_add hwpos 1 480024, Real.rpow_one]
    have h0 : 0 < x ^ (β / 2) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0] at hx
    have h1 := le_abs_self (Real.log x ^ (B * (1 + 480024)))
    have h2 : x ^ (β / 2) * x ^ (1 - β / 2) = x := by
      rw [← Real.rpow_add hx0]; norm_num
    have h3 : 0 < x ^ (1 - β / 2) := by positivity
    calc 2 * Real.log x ^ B * (Real.log x ^ B) ^ (480024:ℝ) * x ^ (1 - β / 2)
        = 2 * (Real.log x ^ B * (Real.log x ^ B) ^ (480024:ℝ)) * x ^ (1 - β / 2) := by ring
      _ = 2 * Real.log x ^ (B * (1 + 480024)) * x ^ (1 - β / 2) := by rw [hw]
      _ ≤ 2 * (c / 16 * x ^ (β / 2)) * x ^ (1 - β / 2) := by
          apply mul_le_mul_of_nonneg_right _ h3.le
          have h4 : Real.log x ^ (B * (1 + 480024)) ≤ c / 16 * x ^ (β / 2) := le_trans h1 hx
          exact mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ = c / 8 * (x ^ (β / 2) * x ^ (1 - β / 2)) := by ring
      _ = c / 8 * x := by rw [h2]
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and hfam)))))))
  refine ⟨c / 8, x₀, by positivity, ?_⟩
  intro x hx
  obtain ⟨hx1, hxa, hx3, hx4, hwθ, hw2, herr, S, hS, hsum⟩ := hx₀ x hx
  have hx1' : (1:ℝ) ≤ x := hx1.le
  refine p186l_main a α B β θ c x S hβ0 hβθ hθα' hx1 hxa hx3 hx4 hw2 hwθ ?_ ?_ ?_ hc.le hsum herr
  · intro M hM
    exact (Real.rpow_le_rpow_of_exponent_le hx1' hlo).trans (hS M hM).1
  · intro M hM
    exact (hS M hM).2.1.trans (Real.rpow_le_rpow_of_exponent_le hx1' hhi)
  · intro M hM q hq
    obtain ⟨h1, h2⟩ := (hS M hM).2.2 q hq
    exact ⟨h1, h2.trans (Real.rpow_le_rpow_of_exponent_le hx1' hθα)⟩
