import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_counting_proposition
import Theorems.Thm_ABCarmichael_published_supply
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



theorem prime_dividing_a_part_i (a : ℤ) (ha : a ≠ 0) (Q : ℕ) (hQ : Q.Prime) :
    (((Q : ℤ) = a ∨ (Q = 2 ∧ Odd a)) → ∀ n : ℕ, IsABCarmichael a a n → ¬ Q ∣ n) := by
  intro hcase n hn hQn
  obtain ⟨_, _, _, hF4, _, _⟩ := (p186_forced a a n hn)
  rcases hcase with h | ⟨hQ2, hao⟩
  · obtain ⟨h1, _, _, hne, hdiv⟩ := hn
    have hmem : Q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hQ, hQn, by omega⟩
    have h0 := hdiv Q hmem
    rw [h, sub_self, zero_dvd_iff] at h0
    exact hne (by omega)
  · have h2 := hF4 hao
    subst hQ2
    obtain ⟨c, hc⟩ := h2
    obtain ⟨j, hj⟩ := hao
    obtain ⟨d, hd⟩ := hQn
    omega


lemma p186_pda_core (hGRH : GRHStatement) (a : ℤ) (ha : a ≠ 0) (Q : ℕ) (hQ : Q.Prime)
    (hQa : (Q : ℤ) ∣ a) (hQne : (Q : ℤ) ≠ a) (α : ℝ) (h0 : 0 < α) (h1 : α < 1 / 2)
    (hSup : ∀ e : ℕ, 1 ≤ e → (∀ p ∈ e.primeFactors, (p : ℤ) ∣ a) → Supply 1 a e α)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤
      ({n : ℕ | IsABCarmichael a a n ∧ Q ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by
  obtain ⟨a', ha'⟩ := hQa
  have hQpos : 0 < Q := hQ.pos
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have ha'0 : a' ≠ 0 := by
    rintro rfl
    simp at ha'
    exact ha ha'
  have ha'1 : a' ≠ 1 := by
    rintro rfl
    apply hQne
    simpa using ha'.symm
  have hMpos : 1 ≤ (a' - 1).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr ha'1)
  have hcop : Nat.Coprime (a' - 1).natAbs (a' * 1).natAbs := by
    have : IsCoprime (a' - 1) (a' * 1) := ⟨-1, 1, by ring⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp this
  have hSa : Supply 1 a (a' * 1).natAbs α := by
    have := hSup a'.natAbs (Int.natAbs_pos.mpr ha'0) (by
      intro p hp
      have hp1 : p ∣ a'.natAbs := Nat.dvd_of_mem_primeFactors hp
      have hp2 : (p : ℤ) ∣ a' := Int.natCast_dvd.mpr hp1
      rw [ha']
      exact hp2.mul_left _)
    simpa using this
  have h2a : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha
  have hB1 : 1 ≤ (2 * a).natAbs := Int.natAbs_pos.mpr h2a
  have haB : a.natAbs ≤ (2 * a).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr h2a) (Int.natAbs_dvd_natAbs.mpr ⟨2, by ring⟩)
  have hQB : Q ≤ (2 * a).natAbs := by
    have : Q ∣ a.natAbs := Int.natCast_dvd.mp ⟨a', ha'⟩
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) this).trans haB
  have hprop := counting_proposition hGRH 1 le_rfl a a' 1 ha ha'0 one_ne_zero (a' - 1).natAbs hMpos
    hcop (((2 * a).natAbs : ℕ) : ℝ) (by exact_mod_cast hB1) α h0 h1 hSa (ε / 2) (by positivity)
  have hT' : Tendsto (fun T : ℝ => T / Q) atTop atTop :=
    tendsto_id.atTop_div_const hQr
  have hTpow : Tendsto (fun T : ℝ => T ^ (ε / 2)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  filter_upwards [hT'.eventually hprop, hTpow.eventually_ge_atTop (Q : ℝ),
    eventually_ge_atTop (1 : ℝ)] with T hS hQT hT1
  have hfin : ({n : ℕ | IsABCarmichael a a n ∧ Q ∣ n ∧ (n : ℝ) ≤ T}).Finite := by
    refine (Set.finite_Iic ⌈T⌉₊).subset ?_
    rintro n ⟨_, _, hn⟩
    exact (Nat.cast_le (α := ℝ)).mp (hn.trans (Nat.le_ceil T))
  have hcard : ({n' : ℕ | Squarefree n' ∧ (n' : ℝ) ≤ T / Q ∧ 2 ≤ n'.primeFactors.card ∧
        ∀ p ∈ n'.primeFactors, (((2 * a).natAbs : ℕ) : ℝ) < p ∧
          Int.gcd (((1 : ℕ) : ℤ) * p - a) (a' * 1) = 1 ∧
          ((Nat.lcm (a' - 1).natAbs (((1 : ℕ) : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ 1 * n' - a'}.ncard)
      ≤ ({n : ℕ | IsABCarmichael a a n ∧ Q ∣ n ∧ (n : ℝ) ≤ T}.ncard) := by
    refine Set.ncard_le_ncard_of_injOn (fun n' => Q * n') ?_ ?_ hfin
    · rintro n' ⟨hsq, hle, hcd, hall⟩
      have hne : n'.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hp⟩ := hne
      obtain ⟨hpp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
      have hpn' : p ≤ n' := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn
      have hBp : (2 * a).natAbs < p := by exact_mod_cast (hall p hp).1
      have h2 := hpp.two_le
      have hpq : ∀ r ∈ n'.primeFactors, ((r : ℤ) - a) ∣ ((n' : ℤ) - a') := by
        intro r hr
        have h := (hall r hr).2.2
        have h' := (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right (a' - 1).natAbs
          (((1 : ℕ) : ℤ) * r - a).natAbs)).trans h
        have h'' := Int.natAbs_dvd.mp h'
        simpa using h''
      have hM : (a' - 1) ∣ ((n' : ℤ) - a') := by
        have h := (hall p hp).2.2
        have h' := (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left (a' - 1).natAbs
          (((1 : ℕ) : ℤ) * p - a).natAbs)).trans h
        have h'' := Int.natAbs_dvd.mp h'
        simpa using h''
      have hQn : ¬ Q ∣ n' := by
        intro hd
        have hmem : Q ∈ n'.primeFactors := Nat.mem_primeFactors.mpr ⟨hQ, hd, hn0⟩
        have : (2 * a).natAbs < Q := by exact_mod_cast (hall Q hmem).1
        omega
      have hn'2 : 2 ≤ n' := by omega
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨n', rfl⟩, ?_⟩
      · have := hQ.two_le
        calc 1 < 2 := by norm_num
          _ ≤ Q * n' := by nlinarith
      · exact Nat.not_prime_mul (by have := hQ.two_le; omega) (by omega)
      · exact Nat.squarefree_mul_iff.mpr ⟨(Nat.Prime.coprime_iff_not_dvd hQ).mpr hQn,
          hQ.squarefree, hsq⟩
      · intro h
        have : a.natAbs = Q * n' := by subst h; exact Int.natAbs_natCast _
        have := hQ.two_le
        have : n' ≤ Q * n' := Nat.le_mul_of_pos_left n' hQpos
        omega
      · intro r hr
        have hrQn : r ∣ Q * n' := Nat.dvd_of_mem_primeFactors hr
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
        rcases (Nat.Prime.dvd_mul hrp).mp hrQn with hrQ | hrn
        · have hrQ' : r = Q := (Nat.prime_dvd_prime_iff_eq hrp hQ).mp hrQ
          subst hrQ'
          obtain ⟨k, hk⟩ := hM
          exact ⟨-k, by push_cast; linear_combination (r : ℤ) * hk - (1 + k) * ha'⟩
        · have hrn' : r ∈ n'.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn0⟩
          obtain ⟨k, hk⟩ := hpq r hrn'
          exact ⟨(Q : ℤ) * k, by push_cast; linear_combination (Q : ℤ) * hk - ha'⟩
      · push_cast
        have := (le_div_iff₀ hQr).mp hle
        linarith
    · intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_left hQpos hxy
  have hcard' : (({n' : ℕ | Squarefree n' ∧ (n' : ℝ) ≤ T / Q ∧ 2 ≤ n'.primeFactors.card ∧
        ∀ p ∈ n'.primeFactors, (((2 * a).natAbs : ℕ) : ℝ) < p ∧
          Int.gcd (((1 : ℕ) : ℤ) * p - a) (a' * 1) = 1 ∧
          ((Nat.lcm (a' - 1).natAbs (((1 : ℕ) : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ 1 * n' - a'}.ncard : ℕ) : ℝ)
      ≤ ({n : ℕ | IsABCarmichael a a n ∧ Q ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := Nat.cast_le.mpr hcard
  refine le_trans ?_ (hS.trans hcard')
  set e := 1 - α - ε / 2 with he
  have hT0 : 0 < T := by linarith
  have he1 : e ≤ 1 := by rw [he]; linarith
  have hQe : (Q : ℝ) ^ e ≤ T ^ (ε / 2) := by
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQpos
    calc (Q : ℝ) ^ e ≤ (Q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 he1
      _ = Q := Real.rpow_one _
      _ ≤ _ := hQT
  have hsplit : (1 - α - ε) = e - ε / 2 := by rw [he]; ring
  rw [hsplit, Real.rpow_sub hT0, Real.div_rpow hT0.le hQr.le]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hT0.le _) (Real.rpow_pos_of_pos hQr _) hQe

theorem p186_prime_dividing_a_main (a : ℤ) (ha : a ≠ 0) (Q : ℕ) (hQ : Q.Prime) :
    (((Q : ℤ) = a ∨ (Q = 2 ∧ Odd a)) → ∀ n : ℕ, IsABCarmichael a a n → ¬ Q ∣ n) ∧
    (GRHStatement → (Q : ℤ) ∣ a → (Q : ℤ) ≠ a → ∀ ε : ℝ, 0 < ε →
      (∀ᶠ T : ℝ in atTop, T ^ ((7039 : ℝ) / 10000 - ε) ≤
        ({n : ℕ | IsABCarmichael a a n ∧ Q ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ)) ∧
      (0 < a → ∀ᶠ T : ℝ in atTop, T ^ (1 - lichtmanExp - ε) ≤
        ({n : ℕ | IsABCarmichael a a n ∧ Q ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ))) := by
  refine ⟨prime_dividing_a_part_i a ha Q hQ, fun hGRH hQa hQne ε hε => ⟨?_, fun hapos => ?_⟩⟩
  · filter_upwards [p186_pda_core hGRH a ha Q hQ hQa hQne (2961 / 10000) (by norm_num)
      (by norm_num) (fun e he hr => (published_supply a ha e he hr).1 _ le_rfl (by norm_num)) ε hε]
      with T hT
    have e : 1 - (2961 : ℝ) / 10000 - ε = 7039 / 10000 - ε := by ring
    rw [e] at hT
    exact hT
  · have hL := p186_lich_lt
    have hL0 := p186_lich_pos
    set δ := min (ε / 2) (1 / 10) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ 1 / 10 := min_le_right _ _
    filter_upwards [p186_pda_core hGRH a ha Q hQ hQa hQne (lichtmanExp + δ) (by linarith)
      (by linarith) (fun e he hr => (published_supply a ha e he hr).2 hapos _ (by linarith)
        (by linarith)) (ε / 2) (by linarith), eventually_ge_atTop (1 : ℝ)] with T hT hT1
    have hexp : 1 - lichtmanExp - ε ≤ 1 - (lichtmanExp + δ) - ε / 2 := by linarith
    exact (p186_one_le T _ _ hexp hT1).trans hT

end ABCarmichael

theorem solution (a : ℤ) (ha : a ≠ 0) (Q : ℕ) (hQ : Q.Prime) :
    (((Q : ℤ) = a ∨ (Q = 2 ∧ Odd a)) → ∀ n : ℕ, ABCarmichael.IsABCarmichael a a n → ¬ Q ∣ n) ∧
    (ABCarmichael.GRHStatement → (Q : ℤ) ∣ a → (Q : ℤ) ≠ a → ∀ ε : ℝ, 0 < ε →
      (∀ᶠ T : ℝ in Filter.atTop, T ^ ((7039 : ℝ) / 10000 - ε) ≤
        ({n : ℕ | ABCarmichael.IsABCarmichael a a n ∧ Q ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ)) ∧
      (0 < a → ∀ᶠ T : ℝ in Filter.atTop, T ^ (1 - ABCarmichael.lichtmanExp - ε) ≤
        ({n : ℕ | ABCarmichael.IsABCarmichael a a n ∧ Q ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ))) :=
  ABCarmichael.p186_prime_dividing_a_main a ha Q hQ
