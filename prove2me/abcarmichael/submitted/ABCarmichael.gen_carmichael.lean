import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_classification
import Theorems.Thm_ABCarmichael_count_rad
open Real Filter
open scoped Topology

namespace ABCarmichael

lemma p186_one_le (T : ℝ) (e f : ℝ) (hef : e ≤ f) (hT : 1 ≤ T) : T ^ e ≤ T ^ f :=
  Real.rpow_le_rpow_of_exponent_le hT hef

lemma p186_lich_lt : lichtmanExp < 3 / 10 := by
  have hs : (8 : ℝ) / 5 < Real.sqrt (Real.exp 1) := by
    apply Real.lt_sqrt_of_sq_lt
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  unfold lichtmanExp
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

lemma p186_lich_pos : 0 < lichtmanExp := by
  unfold lichtmanExp; positivity

lemma p186_beta0_pos : 0 < beta0 := by unfold beta0; positivity

lemma p186_beta0_lt : beta0 < 1 / 2 := by
  unfold beta0
  have : Real.exp (-(1 / 5 : ℝ)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

lemma p186_odd_prime (n : ℕ) (h1 : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n) :
    ∃ p ∈ n.primeFactors, Odd p := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  set p := n.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime hn1
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hmne : m ≠ 1 := by
    rintro rfl
    apply hnp
    have : n = p := by rw [hm]; ring
    rw [this]; exact hpp
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
  set q := m.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime hmne
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hpq : p ≠ q := by
    intro h
    have h2 : p * p ∣ n := by
      rw [hm]; exact Nat.mul_dvd_mul_left p (h ▸ hqm)
    have := hsq p h2
    exact hpp.one_lt.ne' (Nat.isUnit_iff.mp this)
  have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, Nat.minFac_dvd n, hn0⟩
  have hqn : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, hqm.trans ⟨p, by rw [hm]; ring⟩, hn0⟩
  by_cases hp2 : p = 2
  · exact ⟨q, hqn, hqp.odd_of_ne_two (by omega)⟩
  · exact ⟨p, hpn, hpp.odd_of_ne_two hp2⟩

lemma p186_dvd_iff (a b : ℤ) (n : ℕ) (hn : IsABCarmichael a b n) (p : ℕ) (hp : p ∈ n.primeFactors)
    (ℓ : ℕ) (hl : (ℓ : ℤ) ∣ (p : ℤ) - a) : ((ℓ : ℤ) ∣ b ↔ ℓ ∣ n) := by
  obtain ⟨_, _, _, _, hdiv⟩ := hn
  have h := hl.trans (hdiv p hp)
  rw [← Int.natCast_dvd_natCast]
  constructor
  · intro hb
    have := dvd_add h hb
    simpa using this
  · intro hn'
    have := dvd_sub hn' h
    simpa using this

lemma p186_forced (a b : ℤ) (n : ℕ) (hn : IsABCarmichael a b n) :
    (∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → (ℓ : ℤ) ∣ b → ℓ ∣ n) ∧
    (∀ p ∈ n.primeFactors, Nat.Coprime n b.natAbs → Int.gcd ((p : ℤ) - a) b = 1) ∧
    (∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → ℓ ∣ n → (ℓ : ℤ) ∣ b) ∧
    (Odd a → (2 : ℤ) ∣ (n : ℤ) - b) ∧
    (Even a → Odd b → Odd n) ∧
    (Nat.Coprime n b.natAbs → (Even a ∨ Odd b) ∧ Odd n) := by
  have hn0 := hn
  obtain ⟨h1, hnp, hsq, hnb, hdiv⟩ := hn
  have hF1 : ∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → (ℓ : ℤ) ∣ b → ℓ ∣ n :=
    fun p hp ℓ _ hl hb => (p186_dvd_iff a b n hn0 p hp ℓ hl).mp hb
  have hF3 : ∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → ℓ ∣ n → (ℓ : ℤ) ∣ b :=
    fun p hp ℓ _ hl hb => (p186_dvd_iff a b n hn0 p hp ℓ hl).mpr hb
  have hF2 : ∀ p ∈ n.primeFactors, Nat.Coprime n b.natAbs → Int.gcd ((p : ℤ) - a) b = 1 := by
    intro p hp hcop
    by_contra hne
    obtain ⟨ℓ, hl, hld⟩ := Nat.exists_prime_and_dvd hne
    have h1' : (ℓ : ℤ) ∣ (p : ℤ) - a := (Int.natCast_dvd_natCast.mpr hld).trans (Int.gcd_dvd_left _ _)
    have h2' : (ℓ : ℤ) ∣ b := (Int.natCast_dvd_natCast.mpr hld).trans (Int.gcd_dvd_right _ _)
    have hln : ℓ ∣ n := hF1 p hp ℓ hl h1' h2'
    have hlb : ℓ ∣ b.natAbs := Int.natCast_dvd.mp h2'
    have := Nat.eq_one_of_dvd_coprimes hcop hln hlb
    exact hl.one_lt.ne' this
  obtain ⟨p, hp, hpodd⟩ := p186_odd_prime n h1 hnp hsq
  have hF4 : Odd a → (2 : ℤ) ∣ (n : ℤ) - b := by
    intro ha
    have h := hdiv p hp
    have hp' : (2 : ℤ) ∣ (p : ℤ) - a := by
      obtain ⟨k, hk⟩ := hpodd
      obtain ⟨j, hj⟩ := ha
      exact ⟨k - j, by push_cast [hk]; omega⟩
    exact hp'.trans h
  have hF5 : Even a → Odd b → Odd n := by
    intro ha hb
    by_contra hno
    have hne : Even n := Nat.not_odd_iff_even.mp hno
    have h2 : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hne, by omega⟩
    have h := hdiv 2 h2
    have h2a : (2 : ℤ) ∣ 2 - a := by
      obtain ⟨k, hk⟩ := ha
      exact ⟨1 - k, by omega⟩
    have h' := h2a.trans h
    obtain ⟨j, hj⟩ := hb
    obtain ⟨i, hi⟩ := hne
    obtain ⟨c, hc⟩ := h'
    push_cast at hc
    omega
  refine ⟨hF1, hF2, hF3, hF4, hF5, ?_⟩
  intro hcop
  have hodd : Odd n := by
    by_contra hno
    have hne : Even n := Nat.not_odd_iff_even.mp hno
    have h2n : 2 ∣ n := even_iff_two_dvd.mp hne
    rcases Int.even_or_odd b with hb | hb
    · have h2b : 2 ∣ b.natAbs := by
        have : (2 : ℤ) ∣ b := even_iff_two_dvd.mp hb
        exact Int.natCast_dvd.mp (by exact_mod_cast this)
      have := Nat.eq_one_of_dvd_coprimes hcop h2n h2b
      omega
    · rcases Int.even_or_odd a with ha | ha
      · exact hno (hF5 ha hb)
      · have h := hF4 ha
        obtain ⟨j, hj⟩ := hb
        obtain ⟨i, hi⟩ := hne
        obtain ⟨c, hc⟩ := h
        omega
  refine ⟨?_, hodd⟩
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hna, hnb'⟩ := hno
  have ha : Odd a := Int.not_even_iff_odd.mp hna
  have hb : Even b := Int.not_odd_iff_even.mp hnb'
  have h := hF4 ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨i, hi⟩ := hodd
  obtain ⟨c, hc⟩ := h
  omega



theorem gen_carmichael_part_ii : ∀ k : ℤ, k ≠ 0 → Even k → ∀ n : ℕ, IsGenCarmichael k n → 1 < n →
    ¬ n.Prime → ¬ Nat.Coprime n k.natAbs := by
  intro k hk hke n hn h1 hnp hcop
  obtain ⟨hsq, hmax, hdiv⟩ := hn
  have hnk : (n : ℤ) ≠ k := by
    have : k < (n : ℤ) := lt_of_le_of_lt (le_max_left _ _) hmax
    omega
  have hABC : IsABCarmichael 1 k n := ⟨h1, hnp, hsq, hnk, hdiv⟩
  obtain ⟨_, _, _, _, _, hF6⟩ := p186_forced 1 k n hABC
  rcases (hF6 hcop).1 with h | h
  · exact (Int.not_even_iff_odd.mpr odd_one) h
  · exact (Int.not_odd_iff_even.mpr hke) h


lemma p186_sub_const (f g K : ℝ) (hf : 0 < f) (hg : g < f) (X : ℝ → ℝ)
    (h : ∀ᶠ T : ℝ in atTop, T ^ f ≤ X T + K) : ∀ᶠ T : ℝ in atTop, T ^ g ≤ X T := by
  set g' := max g 0 with hg'
  have hg'f : g' < f := max_lt hg hf
  have hgg' : g ≤ g' := le_max_left _ _
  have h1 : Tendsto (fun T : ℝ => T ^ (f - g')) atTop atTop := tendsto_rpow_atTop (by linarith)
  have h2 : Tendsto (fun T : ℝ => T ^ f) atTop atTop := tendsto_rpow_atTop hf
  filter_upwards [h, h1.eventually_ge_atTop (2 : ℝ), h2.eventually_ge_atTop (2 * K),
    eventually_ge_atTop (1 : ℝ)] with T hT hT1 hT2 hT3
  have hT0 : 0 < T := by linarith
  have hsplit : T ^ f = T ^ g' * T ^ (f - g') := by
    rw [← Real.rpow_add hT0]; congr 1; ring
  have hpos : 0 < T ^ g' := Real.rpow_pos_of_pos hT0 _
  have h3 : 2 * T ^ g' ≤ T ^ f := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hT1 hpos.le
    linarith
  have h4 : T ^ g ≤ T ^ g' := Real.rpow_le_rpow_of_exponent_le hT3 hgg'
  linarith

lemma p186_gen_bound (k : ℤ) (T : ℝ) :
    ({n : ℕ | IsABCarmichael 1 k n ∧ Nat.Coprime n k.natAbs ∧ (n : ℝ) ≤ T}.ncard : ℝ) ≤
    ({n : ℕ | IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
        (n : ℝ) ≤ T}.ncard : ℝ) + ((k.toNat + 1 : ℕ) : ℝ) := by
  have hfinB : ({n : ℕ | IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
        (n : ℝ) ≤ T}).Finite := by
    refine (Set.finite_Iic ⌈T⌉₊).subset ?_
    rintro n ⟨_, _, _, _, hn⟩
    exact (Nat.cast_le (α := ℝ)).mp (hn.trans (Nat.le_ceil T))
  have hfinR : ((Finset.range (k.toNat + 1) : Finset ℕ) : Set ℕ).Finite := Finset.finite_toSet _
  have hsub : {n : ℕ | IsABCarmichael 1 k n ∧ Nat.Coprime n k.natAbs ∧ (n : ℝ) ≤ T} ⊆
      {n : ℕ | IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
        (n : ℝ) ≤ T} ∪ ((Finset.range (k.toNat + 1) : Finset ℕ) : Set ℕ) := by
    rintro n ⟨⟨h1, hnp, hsq, hnk, hdiv⟩, hcop, hT⟩
    by_cases h : max k 0 < (n : ℤ)
    · exact Or.inl ⟨⟨hsq, h, fun p hp => hdiv p hp⟩, h1, hnp, hcop, hT⟩
    · right
      have h' : (n : ℤ) ≤ max k 0 := not_lt.mp h
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
  have h1 := Set.ncard_le_ncard hsub (hfinB.union hfinR)
  have h2 := Set.ncard_union_le {n : ℕ | IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧
      Nat.Coprime n k.natAbs ∧ (n : ℝ) ≤ T} ((Finset.range (k.toNat + 1) : Finset ℕ) : Set ℕ)
  rw [Set.ncard_coe_finset, Finset.card_range] at h2
  exact_mod_cast h1.trans h2

theorem p186_gen_main :
    (GRHStatement → ∀ k : ℤ, Odd k → ∀ ε : ℝ, 0 < ε →
      (∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
          (n : ℝ) ≤ T}.ncard : ℝ)) ∧
      ((k = 1 ∨ k = -1) → ∀ᶠ T : ℝ in atTop, T ^ (1 - lichtmanExp - ε) ≤
        ({n : ℕ | IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
          (n : ℝ) ≤ T}.ncard : ℝ))) ∧
    (∀ k : ℤ, k ≠ 0 → Even k → ∀ n : ℕ, IsGenCarmichael k n → 1 < n → ¬ n.Prime →
      ¬ Nat.Coprime n k.natAbs) := by
  refine ⟨fun hGRH k hodd ε hε => ?_, gen_carmichael_part_ii⟩
  have hk0 : k ≠ 0 := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have hb0 := p186_beta0_pos
  have hb1 := p186_beta0_lt
  set ε₁ := min (ε / 2) (1 / 8) with hε₁
  have he0 : 0 < ε₁ := lt_min (by linarith) (by norm_num)
  have he1 : ε₁ ≤ ε / 2 := min_le_left _ _
  have he2 : ε₁ ≤ 1 / 8 := min_le_right _ _
  have hKnn : (0 : ℝ) ≤ ((k.toNat + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, fun hk => ?_⟩
  · have hcl := (classification).2 hGRH 1 k one_ne_zero hk0 (Or.inr hodd) ε₁ he0
    have hX : ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε₁) ≤
        ({n : ℕ | IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
          (n : ℝ) ≤ T}.ncard : ℝ) + ((k.toNat + 1 : ℕ) : ℝ) := by
      filter_upwards [hcl] with T hT
      exact hT.1.trans (p186_gen_bound k T)
    exact p186_sub_const (1 - beta0 - ε₁) (1 - beta0 - ε) _ (by linarith) (by linarith)
      (fun T => ({n : ℕ | IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
          (n : ℝ) ≤ T}.ncard : ℝ)) hX
  · have hrad : ∀ p ∈ k.natAbs.primeFactors, (p : ℤ) ∣ 1 := by
      rcases hk with rfl | rfl <;> simp
    have hL := p186_lich_lt
    have hL0 := p186_lich_pos
    have hcl := ((count_rad hGRH 1 k one_ne_zero hk0 hrad ε₁ he0).2 one_pos)
    have hX : ∀ᶠ T : ℝ in atTop, T ^ (1 - lichtmanExp - ε₁) ≤
        ({n : ℕ | IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
          (n : ℝ) ≤ T}.ncard : ℝ) + ((k.toNat + 1 : ℕ) : ℝ) := by
      filter_upwards [hcl] with T hT
      exact hT.1.trans (p186_gen_bound k T)
    exact p186_sub_const (1 - lichtmanExp - ε₁) (1 - lichtmanExp - ε) _ (by linarith) (by linarith)
      (fun T => ({n : ℕ | IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
          (n : ℝ) ≤ T}.ncard : ℝ)) hX

end ABCarmichael

theorem solution :
    (ABCarmichael.GRHStatement → ∀ k : ℤ, Odd k → ∀ ε : ℝ, 0 < ε →
      (∀ᶠ T : ℝ in Filter.atTop, T ^ (1 - ABCarmichael.beta0 - ε) ≤
        ({n : ℕ | ABCarmichael.IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
          (n : ℝ) ≤ T}.ncard : ℝ)) ∧
      ((k = 1 ∨ k = -1) → ∀ᶠ T : ℝ in Filter.atTop,
        T ^ (1 - ABCarmichael.lichtmanExp - ε) ≤
        ({n : ℕ | ABCarmichael.IsGenCarmichael k n ∧ 1 < n ∧ ¬ n.Prime ∧ Nat.Coprime n k.natAbs ∧
          (n : ℝ) ≤ T}.ncard : ℝ))) ∧
    (∀ k : ℤ, k ≠ 0 → Even k → ∀ n : ℕ, ABCarmichael.IsGenCarmichael k n → 1 < n → ¬ n.Prime →
      ¬ Nat.Coprime n k.natAbs) :=
  ABCarmichael.p186_gen_main
