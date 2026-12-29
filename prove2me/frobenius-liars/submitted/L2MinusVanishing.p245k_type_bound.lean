import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_1_brun_progression
import Theorems.Thm_L2MinusVanishing_p245k_crt

open L2MinusVanishing Filter Topology

namespace P245KType

lemma mod_succ_zero_iff (r i : ℕ) (hi : 0 < i) (hr : r < i) : (r + 1) % i = 0 ↔ r = i - 1 := by
  constructor
  · intro h
    have h1 : i ∣ r + 1 := Nat.dvd_of_mod_eq_zero h
    have := Nat.le_of_dvd (by omega) h1
    omega
  · intro h
    subst h
    have : i - 1 + 1 = i := by omega
    rw [this]; exact Nat.mod_self i

lemma card_last (i : ℕ) (hi : 0 < i) :
    ((Finset.range i).filter (fun r : ℕ => (r + 1) % i = 0)).card = 1 := by
  have : (Finset.range i).filter (fun r : ℕ => (r + 1) % i = 0) = {i - 1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact (mod_succ_zero_iff r i hi h1).1 h2
    · rintro rfl; exact ⟨by omega, (mod_succ_zero_iff _ i hi (by omega)).2 rfl⟩
  rw [this]; rfl

lemma card_notlast (i : ℕ) (hi : 0 < i) :
    ((Finset.range i).filter (fun r : ℕ => ¬ (r + 1) % i = 0)).card = i - 1 := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range i)
    (fun r : ℕ => (r + 1) % i = 0)
  rw [card_last i hi, Finset.card_range] at h
  omega

lemma coprime_12 (ℓ : ℕ) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) : Nat.Coprime 12 ℓ := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ]
  intro h
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases ℓ <;> simp_all (config := {decide := true})

open Classical in
lemma count_C (Q0 Λ R : Finset ℕ) (hQ : ∀ ℓ ∈ Q0, ℓ.Prime ∧ 5 ≤ ℓ) (hΛ : ∀ ℓ ∈ Λ, ℓ.Prime ∧ 5 ≤ ℓ)
    (hdisj : Disjoint Q0 Λ) (hR : R ⊆ Q0) :
    ((Finset.range (12 * ((∏ ℓ ∈ Q0, ℓ) * ∏ ℓ ∈ Λ, ℓ))).filter (fun c : ℕ => c % 12 = 1 ∧
      (∀ ℓ ∈ Q0, ((c + 1) % ℓ = 0 ↔ ℓ ∈ R)) ∧ ∀ ℓ ∈ Λ, (c + 1) % ℓ = 0)).card =
      ∏ ℓ ∈ Q0 \ R, (ℓ - 1) := by
  set I : Finset ℕ := insert 12 (Q0 ∪ Λ) with hI
  have h12 : 12 ∉ Q0 ∪ Λ := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact absurd (hQ 12 h).1 (by norm_num)
    · exact absurd (hΛ 12 h).1 (by norm_num)
  let A : ℕ → ℕ → Prop := fun i r => (i = 12 → r = 1) ∧ (i ∈ Λ → (r + 1) % i = 0) ∧
    (i ∈ Q0 → ((r + 1) % i = 0 ↔ i ∈ R))
  have hprime : ∀ i ∈ Q0 ∪ Λ, i.Prime ∧ 5 ≤ i := by
    intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact hQ i h
    · exact hΛ i h
  have hpos : ∀ i ∈ I, 0 < i := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | h
    · norm_num
    · exact (hprime i h).1.pos
  have hcop : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Nat.Coprime i j := by
    intro i hi j hj hij
    rcases Finset.mem_insert.1 hi with rfl | hi'
    · rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact absurd rfl hij
      · exact coprime_12 j (hprime j hj').1 (hprime j hj').2
    · rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact (coprime_12 i (hprime i hi').1 (hprime i hi').2).symm
      · exact (Nat.coprime_primes (hprime i hi').1 (hprime j hj').1).2 hij
  have key := p245k_crt I hpos hcop A
  have hΛ12 : 12 ∉ Λ := fun h => h12 (Finset.mem_union_right _ h)
  have hQ12 : 12 ∉ Q0 := fun h => h12 (Finset.mem_union_left _ h)
  have hprodI : ∏ i ∈ I, i = 12 * ((∏ ℓ ∈ Q0, ℓ) * ∏ ℓ ∈ Λ, ℓ) := by
    rw [hI, Finset.prod_insert h12, Finset.prod_union hdisj]
  have hLHS : (Finset.range (12 * ((∏ ℓ ∈ Q0, ℓ) * ∏ ℓ ∈ Λ, ℓ))).filter (fun c : ℕ => c % 12 = 1 ∧
      (∀ ℓ ∈ Q0, ((c + 1) % ℓ = 0 ↔ ℓ ∈ R)) ∧ ∀ ℓ ∈ Λ, (c + 1) % ℓ = 0) =
      (Finset.range (∏ i ∈ I, i)).filter (fun c : ℕ => ∀ i ∈ I, A i (c % i)) := by
    rw [hprodI]
    apply Finset.filter_congr
    intro c _
    have hmod : ∀ i : ℕ, (c % i + 1) % i = (c + 1) % i := fun i => Nat.mod_add_mod c i 1
    rw [hI, Finset.forall_mem_insert]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun _ => h1, fun h => absurd h hΛ12, fun h => absurd h hQ12⟩, fun i hi => ?_⟩
      have hne : i ≠ 12 := fun h => h12 (h ▸ hi)
      rcases Finset.mem_union.1 hi with h | h
      · have hΛi : i ∉ Λ := fun h' => Finset.disjoint_left.1 hdisj h h'
        refine ⟨fun h' => absurd h' hne, fun h' => absurd h' hΛi, fun _ => ?_⟩
        rw [hmod]; exact h2 i h
      · have hQi : i ∉ Q0 := fun h' => Finset.disjoint_left.1 hdisj h' h
        refine ⟨fun h' => absurd h' hne, fun _ => ?_, fun h' => absurd h' hQi⟩
        rw [hmod]; exact h3 i h
    · rintro ⟨⟨h1, _, _⟩, h2⟩
      refine ⟨h1 rfl, fun i hi => ?_, fun i hi => ?_⟩
      · have := (h2 i (Finset.mem_union_left _ hi)).2.2 hi
        rwa [hmod] at this
      · have := (h2 i (Finset.mem_union_right _ hi)).2.1 hi
        rwa [hmod] at this
  rw [hLHS]
  have key2 : ((Finset.range (∏ i ∈ I, i)).filter (fun c : ℕ => ∀ i ∈ I, A i (c % i))).card =
      ∏ i ∈ I, ((Finset.range i).filter (A i)).card := by convert key
  rw [key2, hI, Finset.prod_insert h12, Finset.prod_union hdisj]
  have g12 : ((Finset.range 12).filter (A 12)).card = 1 := by
    have : (Finset.range 12).filter (A 12) = {1} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, A]
      constructor
      · rintro ⟨_, h, _, _⟩; exact h trivial
      · rintro rfl; exact ⟨by norm_num, fun _ => rfl, fun h => absurd h hΛ12, fun h => absurd h hQ12⟩
    rw [this]; rfl
  have gΛ : ∀ i ∈ Λ, ((Finset.range i).filter (A i)).card = 1 := by
    intro i hi
    have hne : i ≠ 12 := fun h => hΛ12 (h ▸ hi)
    have hQi : i ∉ Q0 := fun h' => Finset.disjoint_left.1 hdisj h' hi
    have e : (Finset.range i).filter (A i) = (Finset.range i).filter (fun r : ℕ => (r + 1) % i = 0) := by
      apply Finset.filter_congr
      intro r _
      simp only [A]
      exact ⟨fun h => h.2.1 hi, fun h => ⟨fun h' => absurd h' hne, fun _ => h, fun h' => absurd h' hQi⟩⟩
    rw [e]; exact card_last i (hΛ i hi).1.pos
  have gQ : ∀ i ∈ Q0, ((Finset.range i).filter (A i)).card = if i ∈ R then 1 else i - 1 := by
    intro i hi
    have hne : i ≠ 12 := fun h => hQ12 (h ▸ hi)
    have hΛi : i ∉ Λ := fun h' => Finset.disjoint_left.1 hdisj hi h'
    have hip := (hQ i hi).1.pos
    by_cases hiR : i ∈ R
    · rw [if_pos hiR]
      have e : (Finset.range i).filter (A i) = (Finset.range i).filter (fun r : ℕ => (r + 1) % i = 0) := by
        apply Finset.filter_congr
        intro r _
        simp only [A]
        exact ⟨fun h => (h.2.2 hi).2 hiR, fun h => ⟨fun h' => absurd h' hne, fun h' => absurd h' hΛi,
          fun _ => ⟨fun _ => hiR, fun _ => h⟩⟩⟩
      rw [e]; exact card_last i hip
    · rw [if_neg hiR]
      have e : (Finset.range i).filter (A i) = (Finset.range i).filter (fun r : ℕ => ¬ (r + 1) % i = 0) := by
        apply Finset.filter_congr
        intro r _
        simp only [A]
        exact ⟨fun h hh => hiR (((h.2.2 hi)).1 hh), fun h => ⟨fun h' => absurd h' hne, fun h' => absurd h' hΛi,
          fun _ => ⟨fun hh => absurd hh h, fun hh => absurd hh hiR⟩⟩⟩
      rw [e]; exact card_notlast i hip
  rw [g12, one_mul, Finset.prod_congr rfl gΛ, Finset.prod_congr rfl gQ]
  simp only [Finset.prod_const_one, mul_one]
  rw [Finset.sdiff_eq_filter, Finset.prod_filter]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h : i ∈ R <;> simp [h]

open Classical in
lemma fiber_bound (B5 : ℝ)
    (hbrun : ∀ (Y : ℝ) (q b : ℕ) (Q : Finset ℕ), 1 ≤ q → 1 ≤ Y / q →
      (∀ p ∈ Q, p.Prime ∧ ¬ p ∣ q ∧ (p : ℝ) < Y / q) →
      (((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => n ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
        B5 * (Y / q) * ∏ p ∈ Q, (1 - 1 / (p : ℝ)))
    (x : ℝ) (q n1 : ℕ) (hq : 1 ≤ q) (hn1 : 1 ≤ n1) (hcop : Nat.gcd q n1 = 1) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ ¬ p ∣ q ∧ (p : ℝ) < x / n1 / q) (hbig : 1 ≤ x / n1 / q)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ x ∧ n1 ∣ n ∧ (∀ p ∈ Q, ¬ p ∣ n / n1)) (c : ℕ)
    (hc : ∀ n ∈ S, n % q = c) :
    (S.card : ℝ) ≤ B5 * (x / n1 / q) * ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨n₀, hn₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    have h := hbrun (x / n1) q 0 Q hq hbig hQ
    refine le_trans (Nat.cast_nonneg _) h
  · set b := n₀ / n1 with hb
    have hn1pos : 0 < n1 := hn1
    have hn1r : (0 : ℝ) < n1 := by exact_mod_cast hn1pos
    have hmap : ∀ n ∈ S, n / n1 ∈ (Finset.Icc 1 ⌊x / n1⌋₊).filter
        (fun m : ℕ => m ≡ b [MOD q] ∧ ∀ p ∈ Q, ¬ p ∣ m) := by
      intro n hn
      obtain ⟨h1, h2, h3, h4⟩ := hS n hn
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) h3) hn1pos, ?_⟩, ?_, h4⟩
      · apply Nat.le_floor
        have e : ((n / n1 : ℕ) : ℝ) * n1 = n := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel h3]
        rw [le_div_iff₀ hn1r, e]; exact h2
      · have hmod : n ≡ n₀ [MOD q] := (hc n hn).trans (hc n₀ hn₀).symm
        obtain ⟨_, _, h3₀, _⟩ := hS n₀ hn₀
        refine Nat.ModEq.cancel_left_of_coprime hcop ?_
        rw [Nat.mul_div_cancel' h3, hb, Nat.mul_div_cancel' h3₀]
        exact hmod
    have hinj : Set.InjOn (fun n => n / n1) (S : Set ℕ) := by
      intro a ha a' ha' h
      simp only at h
      obtain ⟨_, _, h3, _⟩ := hS a ha
      obtain ⟨_, _, h3', _⟩ := hS a' ha'
      calc a = n1 * (a / n1) := (Nat.mul_div_cancel' h3).symm
        _ = n1 * (a' / n1) := by rw [h]
        _ = a' := Nat.mul_div_cancel' h3'
    have hcard := Finset.card_le_card_of_injOn (fun n => n / n1) hmap hinj
    exact le_trans (Nat.cast_le.2 hcard) (hbrun (x / n1) q b Q hq hbig hQ)

lemma rho_mul_P (Y : ℝ) (R : Finset ℕ) (hR : R ⊆ primesIcc5 Y) :
    rhoR Y R * ((∏ ℓ ∈ primesIcc5 Y, ℓ : ℕ) : ℝ) = ∏ ℓ ∈ primesIcc5 Y \ R, (((ℓ - 1 : ℕ) : ℝ)) := by
  have hpos : ∀ ℓ ∈ primesIcc5 Y, 1 ≤ ℓ := by
    intro ℓ hℓ
    unfold primesIcc5 at hℓ
    rw [Finset.mem_filter, Finset.mem_Icc] at hℓ
    omega
  unfold rhoR
  rw [Nat.cast_prod, ← Finset.prod_sdiff hR]
  have h1 : (∏ ℓ ∈ R, ((ℓ : ℝ))) * (∏ ℓ ∈ R, (1 / (ℓ : ℝ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro ℓ hℓ
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hpos ℓ (hR hℓ)
    field_simp
  have h2 : ∀ ℓ ∈ primesIcc5 Y \ R, (1 - 1 / (ℓ : ℝ)) * (ℓ : ℝ) = (((ℓ - 1 : ℕ) : ℝ)) := by
    intro ℓ hℓ
    have h := hpos ℓ (Finset.mem_sdiff.1 hℓ).1
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast h
    rw [Nat.cast_sub h]
    field_simp
    push_cast; ring
  calc ((∏ ℓ ∈ R, (1 / (ℓ : ℝ))) * ∏ ℓ ∈ primesIcc5 Y \ R, (1 - 1 / (ℓ : ℝ))) *
        ((∏ ℓ ∈ primesIcc5 Y \ R, (ℓ : ℝ)) * ∏ ℓ ∈ R, (ℓ : ℝ))
      = ((∏ ℓ ∈ R, ((ℓ : ℝ))) * (∏ ℓ ∈ R, (1 / (ℓ : ℝ)))) *
          ∏ ℓ ∈ primesIcc5 Y \ R, ((1 - 1 / (ℓ : ℝ)) * (ℓ : ℝ)) := by
        rw [Finset.prod_mul_distrib]; ring
    _ = _ := by rw [h1, one_mul]; exact Finset.prod_congr rfl h2

lemma tendsto_Lx : Tendsto Lx atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma ev_x {P : ℝ → Prop} (h : ∀ᶠ L in atTop, P L) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → P (Lx x) :=
  eventually_atTop.1 (tendsto_Lx.eventually h)

lemma exp_big (L : ℝ) (hL : 4 ≤ L) (he : 20 * L ^ 2 ≤ Real.exp L) :
    Real.exp (Real.exp L / L ^ 3) * (12 * (4 : ℝ) ^ ⌊L ^ 2⌋₊) < Real.exp (Real.exp L / 2) := by
  have hE := Real.exp_one_gt_d9
  have h12 : (12 : ℝ) ≤ Real.exp 3 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith
  have hk : (⌊L ^ 2⌋₊ : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
  have h4k : (4 : ℝ) ^ ⌊L ^ 2⌋₊ ≤ Real.exp (2 * ⌊L ^ 2⌋₊) := by
    calc (4 : ℝ) ^ ⌊L ^ 2⌋₊ ≤ (Real.exp 2) ^ ⌊L ^ 2⌋₊ := pow_le_pow_left₀ (by norm_num) h4 _
      _ = Real.exp (2 * ⌊L ^ 2⌋₊) := by rw [← Real.exp_nat_mul]; ring_nf
  have hprod : 12 * (4 : ℝ) ^ ⌊L ^ 2⌋₊ ≤ Real.exp (3 + 2 * L ^ 2) := by
    rw [Real.exp_add]
    apply mul_le_mul h12 (le_trans h4k (Real.exp_le_exp.2 (by linarith))) (by positivity) (Real.exp_pos _).le
  have hL3 : (64 : ℝ) ≤ L ^ 3 := by nlinarith [sq_nonneg L]
  have hEpos := Real.exp_pos L
  have hdiv : Real.exp L / L ^ 3 ≤ Real.exp L / 64 :=
    div_le_div_of_nonneg_left hEpos.le (by norm_num) hL3
  calc Real.exp (Real.exp L / L ^ 3) * (12 * (4 : ℝ) ^ ⌊L ^ 2⌋₊)
      ≤ Real.exp (Real.exp L / L ^ 3) * Real.exp (3 + 2 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (Real.exp L / L ^ 3 + (3 + 2 * L ^ 2)) := (Real.exp_add _ _).symm
    _ < Real.exp (Real.exp L / 2) := by
        apply Real.exp_lt_exp.2
        nlinarith

lemma prod_remove (S Λ : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S \ Λ, (1 - 1 / (p : ℝ)) ≤ 2 ^ Λ.card * ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  classical
  have hsub : S ∩ Λ ⊆ S := Finset.inter_subset_left
  have h1 := Finset.prod_sdiff (f := fun p : ℕ => (1 - 1 / (p : ℝ))) hsub
  have e : S \ (S ∩ Λ) = S \ Λ := Finset.sdiff_inter_self_left S Λ
  rw [e] at h1
  have hf : ∀ p ∈ S, (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have h2 : (1 / 2 : ℝ) ^ Λ.card ≤ ∏ p ∈ S ∩ Λ, (1 - 1 / (p : ℝ)) := by
    calc (1 / 2 : ℝ) ^ Λ.card ≤ (1 / 2 : ℝ) ^ (S ∩ Λ).card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.card_le_card Finset.inter_subset_right)
      _ = ∏ p ∈ S ∩ Λ, (1 / 2 : ℝ) := by rw [Finset.prod_const]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num) (fun p hp => hf p (hsub hp))
  have ha : 0 ≤ ∏ p ∈ S \ Λ, (1 - 1 / (p : ℝ)) :=
    Finset.prod_nonneg (fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p (Finset.mem_sdiff.1 hp).1).two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith)
  have h3 : (∏ p ∈ S \ Λ, (1 - 1 / (p : ℝ))) * (1 / 2 : ℝ) ^ Λ.card ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_left h2 ha
  have h4 : (2 : ℝ) ^ Λ.card * (1 / 2 : ℝ) ^ Λ.card = 1 := by
    rw [← mul_pow]; norm_num
  calc ∏ p ∈ S \ Λ, (1 - 1 / (p : ℝ)) = 2 ^ Λ.card * ((∏ p ∈ S \ Λ, (1 - 1 / (p : ℝ))) * (1 / 2 : ℝ) ^ Λ.card) := by
        rw [mul_left_comm, h4, mul_one]
    _ ≤ 2 ^ Λ.card * ∏ p ∈ S, (1 - 1 / (p : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma not_dvd_q (Q0 Λ : Finset ℕ) (t y : ℝ) (hQp : ∀ ℓ ∈ Q0, ℓ.Prime) (hQ : ∀ ℓ ∈ Q0, (ℓ : ℝ) ≤ y)
    (ht : 12 ≤ t) (hyt : y ≤ t) (p : ℕ) (hp : p.Prime) (hpt : t < p) (hpΛ : p ∉ Λ)
    (hΛ : ∀ ℓ ∈ Λ, ℓ.Prime) : ¬ p ∣ 12 * ((∏ ℓ ∈ Q0, ℓ) * ∏ ℓ ∈ Λ, ℓ) := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · have := Nat.le_of_dvd (by norm_num) h
    have : (p : ℝ) ≤ 12 := by exact_mod_cast this
    linarith
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · obtain ⟨ℓ, hℓ, hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
      have := (Nat.prime_dvd_prime_iff_eq hp (hQp ℓ hℓ)).1 hd
      have h2 := hQ ℓ hℓ
      rw [← this] at h2
      linarith
    · obtain ⟨ℓ, hℓ, hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
      have := (Nat.prime_dvd_prime_iff_eq hp (hΛ ℓ hℓ)).1 hd
      exact hpΛ (this ▸ hℓ)

end P245KType

open P245KType in
open Classical in
theorem solution : ∃ B x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (R Λ : Finset ℕ) (n1 : ℕ),
    R ⊆ primesIcc5 (y1 x) → 1 ≤ n1 → (n1 : ℝ) ≤ x ^ (1 / 4 : ℝ) →
    ((∏ ℓ ∈ Λ, ℓ : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) → (∀ ℓ ∈ Λ, ℓ.Prime ∧ y1 x < ℓ) →
    (∀ p : ℕ, p.Prime → p ∣ n1 → t0 x < p ∧ (p : ℝ) ≤ T1 x ∧ p ∉ Λ) →
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 1 ∧
        (∀ ℓ ∈ primesIcc5 (y1 x), (ℓ ∣ n + 1 ↔ ℓ ∈ R)) ∧ (∀ ℓ ∈ Λ, ℓ ∣ n + 1) ∧ n1 ∣ n ∧
        ∀ p : ℕ, p ∈ Sprime x R → p ∉ Λ → ¬ p ∣ n / n1)).card : ℝ) ≤
      B * x * rhoR (y1 x) R * 2 ^ Λ.card *
        (∏ p ∈ (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R), (1 - 1 / (p : ℝ))) /
        ((n1 : ℝ) * ((∏ ℓ ∈ Λ, ℓ : ℕ) : ℝ)) := by
  obtain ⟨B5, hB5⟩ := lemma_4_1_brun_progression
  have hev : ∀ᶠ L : ℝ in atTop, Real.exp 5 ≤ L ∧ 20 * L ^ 2 ≤ Real.exp L := by
    refine (eventually_ge_atTop (Real.exp 5)).and ?_
    filter_upwards [(Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 20,
      eventually_gt_atTop (0 : ℝ)] with L hL hL0
    rw [le_div_iff₀ (by positivity)] at hL
    linarith
  obtain ⟨x₁, hx₁⟩ := ev_x hev
  refine ⟨|B5| / 12, max x₁ (Real.exp (Real.exp (Real.exp 5))), fun x hx R Λ n1 hR hn1 hn1u hPLu hΛ hn1p => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : Real.exp (Real.exp (Real.exp 5)) ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hL5, he⟩ := hx₁ x hx1
  have hxpos : 1 < x := by
    have : (1 : ℝ) < Real.exp (Real.exp (Real.exp 5)) := Real.one_lt_exp_iff.2 (Real.exp_pos _)
    linarith
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log x = Real.exp (Lx x) := by
    have : 0 < Real.log x := Real.log_pos hxpos
    unfold Lx; rw [Real.exp_log this]
  set L := Lx x with hLdef
  have hE5 : (140 : ℝ) ≤ Real.exp 5 := by
    have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have h := Real.exp_one_gt_d9
    rw [this]
    have h2 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    norm_num at h2; linarith
  have hL148 : 140 ≤ L := le_trans hE5 hL5
  have hL0 : 0 < L := by linarith
  have hlogL : 5 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hL5
    rwa [Real.log_exp] at this
  have hL3 : 0 < L ^ 3 := by positivity
  have hy1 : y1 x = L ^ 2 := rfl
  have hT1 : T1 x = Real.exp (Real.exp L / L ^ 3) := by
    unfold T1
    rw [Real.rpow_def_of_pos hx0, ← hlogx]
    congr 1; rw [← hLdef]; ring
  have ht0 : t0 x = Real.exp (Real.log L ^ 3) := rfl
  have ht012 : 12 ≤ t0 x := by
    have h1 : 125 ≤ Real.log L ^ 3 := by nlinarith [sq_nonneg (Real.log L)]
    have := Real.add_one_le_exp (Real.log L ^ 3)
    rw [ht0]; linarith
  have hyt : y1 x ≤ t0 x := by
    rw [hy1, ht0]
    have h1 : L ^ 2 = Real.exp (2 * Real.log L) := by
      rw [show (2 : ℝ) * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num, Real.exp_nat_mul, Real.exp_log hL0]
    rw [h1]
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (Real.log L)]
  -- size
  have hsize := exp_big L (by linarith) he
  have hsqrt : x ^ (1 / 2 : ℝ) = Real.exp (Real.exp L / 2) := by
    rw [Real.rpow_def_of_pos hx0, hlogx]; congr 1; ring
  rw [← hT1, ← hsqrt] at hsize
  have hy1pos : 0 < y1 x := by rw [hy1]; positivity
  have hfl : (⌊y1 x⌋₊ : ℝ) ≤ y1 x := Nat.floor_le hy1pos.le
  have hfl' : (⌊L ^ 2⌋₊ : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
  -- the parameters
  set Q0 := primesIcc5 (y1 x) with hQ0
  have hQ0p : ∀ ℓ ∈ Q0, ℓ.Prime ∧ 5 ≤ ℓ := by
    intro ℓ hℓ
    rw [hQ0, primesIcc5, Finset.mem_filter, Finset.mem_Icc] at hℓ
    exact ⟨hℓ.2, hℓ.1.1⟩
  have hQ0le : ∀ ℓ ∈ Q0, (ℓ : ℝ) ≤ y1 x := by
    intro ℓ hℓ
    rw [hQ0, primesIcc5, Finset.mem_filter, Finset.mem_Icc] at hℓ
    exact (Nat.le_floor_iff hy1pos.le).1 hℓ.1.2
  have hΛ5 : ∀ ℓ ∈ Λ, ℓ.Prime ∧ 5 ≤ ℓ := by
    intro ℓ hℓ
    refine ⟨(hΛ ℓ hℓ).1, ?_⟩
    have h1 := (hΛ ℓ hℓ).2
    have : (4 : ℝ) < ℓ := by rw [hy1] at h1; nlinarith
    exact_mod_cast this
  have hdisj : Disjoint Q0 Λ := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    have := hQ0le ℓ h1
    have := (hΛ ℓ h2).2
    linarith
  set P : ℕ := ∏ ℓ ∈ Q0, ℓ with hP
  set PL : ℕ := ∏ ℓ ∈ Λ, ℓ with hPL
  have hPpos : 0 < P := Finset.prod_pos (fun ℓ hℓ => (hQ0p ℓ hℓ).1.pos)
  have hPLpos : 0 < PL := Finset.prod_pos (fun ℓ hℓ => (hΛ5 ℓ hℓ).1.pos)
  have hPle : P ≤ 4 ^ ⌊y1 x⌋₊ := by
    have h1 : P ∣ primorial ⌊y1 x⌋₊ := by
      unfold primorial
      apply Finset.prod_dvd_prod_of_subset
      intro ℓ hℓ
      rw [Finset.mem_filter, Finset.mem_range]
      have := hQ0p ℓ hℓ
      rw [hQ0, primesIcc5, Finset.mem_filter, Finset.mem_Icc] at hℓ
      exact ⟨by omega, this.1⟩
    exact le_trans (Nat.le_of_dvd (primorial_pos _) h1) (primorial_le_four_pow _)
  set q : ℕ := 12 * (P * PL) with hq
  have hqpos : 0 < q := by positivity
  have hqR : (q : ℝ) = 12 * ((P : ℝ) * (PL : ℝ)) := by rw [hq]; push_cast; ring
  have hdvd : ∀ i, (i = 12 ∨ i ∈ Q0 ∨ i ∈ Λ) → i ∣ q := by
    intro i hi
    rcases hi with rfl | h | h
    · exact Dvd.intro _ rfl
    · exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem _ h).mul_right _) _
    · exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem _ h).mul_left _) _
  -- size of n1 * q
  have hu : (0 : ℝ) < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have huu : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have hu2 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hn1pos : (0 : ℝ) < n1 := by exact_mod_cast hn1
  have hPR : (P : ℝ) ≤ (4 : ℝ) ^ ⌊y1 x⌋₊ := by exact_mod_cast hPle
  have hn1q : (n1 : ℝ) * q ≤ x ^ (1 / 2 : ℝ) * (12 * (4 : ℝ) ^ ⌊L ^ 2⌋₊) := by
    rw [hqR]
    have hPL' : (PL : ℝ) ≤ x ^ (1 / 4 : ℝ) := hPLu
    have h4 : (4 : ℝ) ^ ⌊y1 x⌋₊ = (4 : ℝ) ^ ⌊L ^ 2⌋₊ := rfl
    calc (n1 : ℝ) * (12 * ((P : ℝ) * PL)) = 12 * ((n1 : ℝ) * PL) * P := by ring
      _ ≤ 12 * (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) * (4 : ℝ) ^ ⌊L ^ 2⌋₊ := by
          rw [← h4]
          gcongr
      _ = _ := by rw [huu]; ring
  -- the sets
  set S' := (Finset.Icc 1 ⌊T1 x⌋₊).filter (fun p : ℕ => p ∈ Sprime x R) with hS'
  set Q := S' \ Λ with hQ
  have hQmem : ∀ p ∈ Q, p.Prime ∧ t0 x < p ∧ (p : ℝ) ≤ T1 x ∧ p ∉ Λ ∧ p ∈ Sprime x R := by
    intro p hp
    rw [hQ, Finset.mem_sdiff, hS', Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨_, _⟩, hS⟩, hΛp⟩ := hp
    exact ⟨hS.1, hS.2.1, hS.2.2.1, hΛp, hS⟩
  have hT1pos : 1 ≤ T1 x := by rw [hT1]; exact Real.one_le_exp (by positivity)
  have hTlt : T1 x * ((n1 : ℝ) * q) < x := by
    calc T1 x * ((n1 : ℝ) * q) ≤ T1 x * (x ^ (1 / 2 : ℝ) * (12 * (4 : ℝ) ^ ⌊L ^ 2⌋₊)) :=
          mul_le_mul_of_nonneg_left hn1q (by linarith)
      _ = x ^ (1 / 2 : ℝ) * (T1 x * (12 * (4 : ℝ) ^ ⌊L ^ 2⌋₊)) := by ring
      _ < x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := mul_lt_mul_of_pos_left hsize (Real.rpow_pos_of_pos hx0 _)
      _ = x := hu2
  have hqn1 : (0 : ℝ) < (n1 : ℝ) * q := by positivity
  have hTlt' : T1 x < x / n1 / q := by
    rw [div_div, lt_div_iff₀ hqn1]; exact hTlt
  have hbig : 1 ≤ x / n1 / q := le_trans hT1pos hTlt'.le
  have hcop : Nat.gcd q n1 = 1 := by
    rw [Nat.gcd_comm]
    apply Nat.coprime_of_dvd
    intro p hp hpd
    obtain ⟨h1, h2, h3⟩ := hn1p p hp hpd
    exact not_dvd_q Q0 Λ (t0 x) (y1 x) (fun ℓ hℓ => (hQ0p ℓ hℓ).1) hQ0le ht012 hyt p hp h1 h3
      (fun ℓ hℓ => (hΛ5 ℓ hℓ).1)
  have hQprops : ∀ p ∈ Q, p.Prime ∧ ¬ p ∣ q ∧ (p : ℝ) < x / n1 / q := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, _⟩ := hQmem p hp
    exact ⟨h1, not_dvd_q Q0 Λ (t0 x) (y1 x) (fun ℓ hℓ => (hQ0p ℓ hℓ).1) hQ0le ht012 hyt p h1 h2 h4
      (fun ℓ hℓ => (hΛ5 ℓ hℓ).1), lt_of_le_of_lt h3 hTlt'⟩
  -- the classes
  set C := (Finset.range (12 * ((∏ ℓ ∈ Q0, ℓ) * ∏ ℓ ∈ Λ, ℓ))).filter (fun c : ℕ => c % 12 = 1 ∧
      (∀ ℓ ∈ Q0, ((c + 1) % ℓ = 0 ↔ ℓ ∈ R)) ∧ ∀ ℓ ∈ Λ, (c + 1) % ℓ = 0) with hC
  have hCcard : (C.card : ℝ) = rhoR (y1 x) R * (P : ℝ) := by
    rw [hC, count_C Q0 Λ R hQ0p hΛ5 hdisj hR, rho_mul_P (y1 x) R hR]
    push_cast; rfl
  set N := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 1 ∧
        (∀ ℓ ∈ primesIcc5 (y1 x), (ℓ ∣ n + 1 ↔ ℓ ∈ R)) ∧ (∀ ℓ ∈ Λ, ℓ ∣ n + 1) ∧ n1 ∣ n ∧
        ∀ p : ℕ, p ∈ Sprime x R → p ∉ Λ → ¬ p ∣ n / n1) with hNdef
  have hNC : ∀ n ∈ N, n % q ∈ C := by
    intro n hn
    rw [hNdef, Finset.mem_filter] at hn
    obtain ⟨_, h12, hR', hΛ', _, _⟩ := hn
    have hmod : ∀ i, (i = 12 ∨ i ∈ Q0 ∨ i ∈ Λ) → (n % q + 1) % i = (n + 1) % i := by
      intro i hi
      exact ((Nat.mod_modEq n q).add_right 1).of_dvd (hdvd i hi)
    rw [hC, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hqpos, ?_, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
    · have : n % q % 12 = n % 12 := Nat.mod_mod_of_dvd n (hdvd 12 (Or.inl rfl))
      rw [this]; exact h12
    · rw [hmod ℓ (Or.inr (Or.inl hℓ)), ← Nat.dvd_iff_mod_eq_zero]; exact hR' ℓ hℓ
    · rw [hmod ℓ (Or.inr (Or.inr hℓ)), ← Nat.dvd_iff_mod_eq_zero]; exact hΛ' ℓ hℓ
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun n => n % q) (s := N) (t := C) hNC
  have hterm : ∀ c ∈ C, ((N.filter (fun n => n % q = c)).card : ℝ) ≤
      |B5| * (x / n1 / q) * ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := by
    intro c _
    have h := fiber_bound B5 hB5 x q n1 hqpos hn1 hcop Q hQprops hbig (N.filter (fun n => n % q = c))
      (by
        intro n hn
        rw [Finset.mem_filter, hNdef, Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨⟨h1, h2⟩, _, _, _, h4, h5⟩, _⟩ := hn
        refine ⟨h1, le_trans (by exact_mod_cast h2) (Nat.floor_le hx0.le), h4, fun p hp => ?_⟩
        obtain ⟨_, _, _, h6, h7⟩ := hQmem p hp
        exact h5 p h7 h6) c (fun n hn => (Finset.mem_filter.1 hn).2)
    refine le_trans h ?_
    have hprodQ : 0 ≤ ∏ p ∈ Q, (1 - 1 / (p : ℝ)) :=
      Finset.prod_nonneg (fun p hp => by
        have : (2 : ℝ) ≤ p := by exact_mod_cast (hQprops p hp).1.two_le
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
        linarith)
    have : 0 ≤ x / n1 / q := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B5) this) hprodQ
  have hsumle : (N.card : ℝ) ≤ (C.card : ℝ) * (|B5| * (x / n1 / q) * ∏ p ∈ Q, (1 - 1 / (p : ℝ))) := by
    rw [hfib]
    push_cast
    calc ∑ c ∈ C, (((N.filter (fun n => n % q = c)).card : ℕ) : ℝ) ≤
        ∑ c ∈ C, (|B5| * (x / n1 / q) * ∏ p ∈ Q, (1 - 1 / (p : ℝ))) := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hrem := prod_remove S' Λ (fun p hp => by
    rw [hS', Finset.mem_filter] at hp; exact hp.2.1)
  rw [← hQ] at hrem
  have hPposR : (0 : ℝ) < P := by exact_mod_cast hPpos
  have hPLposR : (0 : ℝ) < PL := by exact_mod_cast hPLpos
  refine le_trans hsumle ?_
  rw [hCcard]
  have hrho : 0 ≤ rhoR (y1 x) R := by
    unfold rhoR
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun ℓ _ => by positivity)
    · apply Finset.prod_nonneg
      intro ℓ hℓ
      have h5 := (hQ0p ℓ (by rw [hQ0]; exact (Finset.mem_sdiff.1 hℓ).1)).2
      have : (5 : ℝ) ≤ ℓ := by exact_mod_cast h5
      have : 1 / (ℓ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
  have hx' : 0 ≤ x / n1 / q := by positivity
  have hB : 0 ≤ |B5| := abs_nonneg _
  calc rhoR (y1 x) R * (P : ℝ) * (|B5| * (x / n1 / q) * ∏ p ∈ Q, (1 - 1 / (p : ℝ)))
      ≤ rhoR (y1 x) R * (P : ℝ) * (|B5| * (x / n1 / q) * (2 ^ Λ.card * ∏ p ∈ S', (1 - 1 / (p : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hrem (mul_nonneg hB hx')
    _ = _ := by
        rw [hqR]
        field_simp
