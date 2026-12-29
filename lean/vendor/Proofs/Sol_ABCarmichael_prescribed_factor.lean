/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.prescribed_factor`, Prove2Me theorem f6c2a76c-ad3d-5c25-97bb-01c4f1cce50b
  https://prove2.me/theorems/f6c2a76c-ad3d-5c25-97bb-01c4f1cce50b
Submission 05f85b26-82da-4f08-ad7d-93afc6db9607 by vincentmele,
  submitted 2026-12-23 06:27 UTC, accepted 2026-12-23 08:05 UTC.
Statement by vincentmele, published 2026-12-22 20:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 08:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_prescribed_factor`;
  14 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_counting_proposition
import Theorems.Thm_ABCarmichael_supply_corollary
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186_one_le (T : ℝ) (e f : ℝ) (hef : e ≤ f) (hT : 1 ≤ T) : T ^ e ≤ T ^ f :=
  Real.rpow_le_rpow_of_exponent_le hT hef

private lemma p186_lich_lt : lichtmanExp < 3 / 10 := by
  have hs : (8 : ℝ) / 5 < Real.sqrt (Real.exp 1) := by
    apply Real.lt_sqrt_of_sq_lt
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  unfold lichtmanExp
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

private lemma p186_lich_pos : 0 < lichtmanExp := by
  unfold lichtmanExp; positivity

private lemma p186_beta0_pos : 0 < beta0 := by unfold beta0; positivity

private lemma p186_beta0_lt : beta0 < 1 / 2 := by
  unfold beta0
  have : Real.exp (-(1 / 5 : ℝ)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

private lemma p186_odd_prime (n : ℕ) (h1 : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n) :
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

private lemma p186_dvd_iff (a b : ℤ) (n : ℕ) (hn : IsABCarmichael a b n) (p : ℕ) (hp : p ∈ n.primeFactors)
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

private lemma p186_forced (a b : ℤ) (n : ℕ) (hn : IsABCarmichael a b n) :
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



private theorem factor_necessary (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hn : IsABCarmichael a b n)
    (hcop : Nat.Coprime n b.natAbs) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hdvd : m₀ ∣ n) :
    Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
      ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1 := by
  obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ := p186_forced a b n hn
  have hn0 : n ≠ 0 := by obtain ⟨h1, _⟩ := hn; omega
  refine ⟨(hF6 hcop).2.of_dvd_nat hdvd, Nat.Coprime.coprime_dvd_left hdvd hcop, ?_⟩
  intro ℓ hℓ
  have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
  have hℓm : ℓ ∣ m₀ := Nat.dvd_of_mem_primeFactors hℓ
  have hℓn : ℓ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓp, hℓm.trans hdvd, hn0⟩
  by_contra hne
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
  have h1 : (r : ℤ) ∣ (ℓ : ℤ) - a := (Int.natCast_dvd_natCast.mpr hrd).trans (Int.gcd_dvd_left _ _)
  have h2 : (r : ℤ) ∣ b * m₀ := (Int.natCast_dvd_natCast.mpr hrd).trans (Int.gcd_dvd_right _ _)
  have hrint : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  rcases hrint.dvd_or_dvd h2 with hb' | hm'
  · have hrn : r ∣ n := hF1 ℓ hℓn r hr h1 hb'
    have hrb : r ∣ b.natAbs := Int.natCast_dvd.mp hb'
    exact hr.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hrn hrb)
  · have hrm : r ∣ m₀ := Int.natCast_dvd_natCast.mp hm'
    have hrn : r ∣ n := hrm.trans hdvd
    have hrb : (r : ℤ) ∣ b := hF3 ℓ hℓn r hr h1 hrn
    have hrb' : r ∣ b.natAbs := Int.natCast_dvd.mp hrb
    exact hr.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hrn hrb')


private theorem prescribed_factor_parts_12 (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Even a ∨ Odd b)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hsq : Squarefree m₀) :
    ((∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n) →
      (Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
        ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ)) →
      (∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, hcop, hdvd⟩
    exact factor_necessary a b ha hb n hn hcop m₀ hm₀ hdvd
  · intro h
    have h1 := h 1 one_pos
    obtain ⟨T, hT, hT0⟩ := (h1.and (eventually_gt_atTop (0 : ℝ))).exists
    have hpos : (0 : ℝ) < T ^ (1 - beta0 - 1) := Real.rpow_pos_of_pos hT0 _
    have hne : ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧ (n : ℝ) ≤ T}.ncard) ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at hT
      exact absurd hT (not_le.mpr hpos)
    obtain ⟨n, hn1, hn2, hn3, _⟩ := Set.nonempty_of_ncard_ne_zero hne
    exact ⟨n, hn1, hn2, hn3⟩


private lemma p186_transfer (m : ℕ) (hm : 1 ≤ m) (S Tg : ℝ → Set ℕ) (e ε : ℝ) (he : e ≤ 1) (hε : 0 < ε)
    (hmap : ∀ T : ℝ, ∀ n' ∈ S (T / m), m * n' ∈ Tg T) (hfin : ∀ T : ℝ, (Tg T).Finite)
    (hS : ∀ᶠ T : ℝ in atTop, T ^ e ≤ ((S T).ncard : ℝ)) :
    ∀ᶠ T : ℝ in atTop, T ^ (e - ε) ≤ ((Tg T).ncard : ℝ) := by
  have hQpos : 0 < m := hm
  have hQr : (0 : ℝ) < m := by exact_mod_cast hQpos
  have hT' : Tendsto (fun T : ℝ => T / m) atTop atTop := tendsto_id.atTop_div_const hQr
  have hTpow : Tendsto (fun T : ℝ => T ^ ε) atTop atTop := tendsto_rpow_atTop hε
  filter_upwards [hT'.eventually hS, hTpow.eventually_ge_atTop (m : ℝ),
    eventually_ge_atTop (1 : ℝ)] with T hST hQT hT1
  have hcard : (S (T / m)).ncard ≤ (Tg T).ncard :=
    Set.ncard_le_ncard_of_injOn (fun n' => m * n') (fun n' hn' => hmap T n' hn')
      (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hQpos hxy) (hfin T)
  have hcard' : (((S (T / m)).ncard : ℕ) : ℝ) ≤ (((Tg T).ncard : ℕ) : ℝ) := Nat.cast_le.mpr hcard
  refine le_trans ?_ (hST.trans hcard')
  have hT0 : 0 < T := by linarith
  have hQe : (m : ℝ) ^ e ≤ T ^ ε := by
    have hQ1 : (1 : ℝ) ≤ m := by exact_mod_cast hQpos
    calc (m : ℝ) ^ e ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 he
      _ = m := Real.rpow_one _
      _ ≤ _ := hQT
  rw [Real.rpow_sub hT0, Real.div_rpow hT0.le hQr.le]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hT0.le _) (Real.rpow_pos_of_pos hQr _) hQe

private lemma p186_pf_elt (a b : ℤ) (hb : b ≠ 0) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hsqm : Squarefree m₀)
    (hcopb : Nat.Coprime m₀ b.natAbs) (M₀ : ℕ) (hM : ∀ ℓ ∈ m₀.primeFactors, ((ℓ : ℤ) - a).natAbs ∣ M₀)
    (n' : ℕ) (hsq : Squarefree n') (hcard : 2 ≤ n'.primeFactors.card)
    (hall : ∀ p ∈ n'.primeFactors, (((b * (m₀ : ℤ)).natAbs : ℕ) : ℝ) < p ∧
      ((Nat.lcm M₀ (((1 : ℕ) : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ (m₀ : ℤ) * n' - b) :
    IsABCarmichael a b (m₀ * n') ∧ Nat.Coprime (m₀ * n') b.natAbs := by
  have hne : n'.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hpn' : p ≤ n' := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn
  have hBp : (b * (m₀ : ℤ)).natAbs < p := by exact_mod_cast (hall p hp).1
  have h2 := hpp.two_le
  have hbm : (b * (m₀ : ℤ)).natAbs = b.natAbs * m₀ := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hb1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
  have hbB : b.natAbs ≤ (b * (m₀ : ℤ)).natAbs := by rw [hbm]; exact Nat.le_mul_of_pos_right _ hm₀
  have hmB : m₀ ≤ (b * (m₀ : ℤ)).natAbs := by rw [hbm]; exact Nat.le_mul_of_pos_left _ hb1
  have hcop : Nat.Coprime m₀ n' := by
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓm hℓn
    have hℓmem : ℓ ∈ n'.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓn, hn0⟩
    have hBl : (b * (m₀ : ℤ)).natAbs < ℓ := by exact_mod_cast (hall ℓ hℓmem).1
    have := Nat.le_of_dvd hm₀ hℓm
    omega
  have hmn0 : m₀ * n' ≠ 0 := Nat.mul_ne_zero (by omega) hn0
  have hn'n : n' ≤ m₀ * n' := Nat.le_mul_of_pos_left n' hm₀
  have hsub : n'.primeFactors ⊆ (m₀ * n').primeFactors := Nat.primeFactors_mono (dvd_mul_left n' m₀) hmn0
  refine ⟨⟨by omega, ?_, Nat.squarefree_mul_iff.mpr ⟨hcop, hsqm, hsq⟩, ?_, ?_⟩, ?_⟩
  · intro hpr
    have := Finset.card_le_card hsub
    rw [hpr.primeFactors] at this
    simp at this
    omega
  · intro h
    have : b.natAbs = m₀ * n' := by subst h; exact Int.natAbs_natCast _
    omega
  · intro r hr
    have hrd : r ∣ m₀ * n' := Nat.dvd_of_mem_primeFactors hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hmain := (hall p hp).2
    have hM₀ : (M₀ : ℤ) ∣ (m₀ : ℤ) * n' - b :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)).trans hmain
    push_cast
    rcases (Nat.Prime.dvd_mul hrp).mp hrd with hrm | hrn
    · have hrmem : r ∈ m₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrm, by omega⟩
      have h1 : ((r : ℤ) - a) ∣ (M₀ : ℤ) :=
        Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr (hM r hrmem))
      exact h1.trans hM₀
    · have hrmem : r ∈ n'.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn0⟩
      have h := (hall r hrmem).2
      have h' := (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right M₀
          (((1 : ℕ) : ℤ) * r - a).natAbs)).trans h
      have h'' := Int.natAbs_dvd.mp h'
      simpa using h''
  · apply Nat.Coprime.mul hcopb
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓn hℓb
    have hℓmem : ℓ ∈ n'.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓn, hn0⟩
    have hBl : (b * (m₀ : ℤ)).natAbs < ℓ := by exact_mod_cast (hall ℓ hℓmem).1
    have := Nat.le_of_dvd hb1 hℓb
    omega

private theorem p186_prescribed_factor_iii (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Even a ∨ Odd b) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hsq : Squarefree m₀) :
    (Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
        ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ) := by
  rintro ⟨hodd, hcopb, hg⟩ ε hε
  have hb0 := p186_beta0_pos
  have hb1 := p186_beta0_lt
  have hm0 : (m₀ : ℤ) ≠ 0 := by exact_mod_cast (by omega : m₀ ≠ 0)
  have hbm0 : b * (m₀ : ℤ) ≠ 0 := mul_ne_zero hb hm0
  set M₀ : ℕ := ∏ ℓ ∈ m₀.primeFactors, ((ℓ : ℤ) - a).natAbs with hM₀def
  have hMcop : Nat.Coprime M₀ (b * (m₀ : ℤ)).natAbs :=
    by rw [hM₀def]; exact Nat.Coprime.prod_left (fun ℓ hℓ => hg ℓ hℓ)
  have hMpos : 1 ≤ M₀ := by
    apply Nat.one_le_iff_ne_zero.mpr
    rw [hM₀def]
    apply Finset.prod_ne_zero_iff.mpr
    intro ℓ hℓ h0
    have h0' : (ℓ : ℤ) - a = 0 := Int.natAbs_eq_zero.mp h0
    have := hg ℓ hℓ
    rw [h0', Int.gcd_zero_left] at this
    have hbm : (b * (m₀ : ℤ)).natAbs = b.natAbs * m₀ := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [hbm] at this
    have hm1 : m₀ = 1 := Nat.eq_one_of_mul_eq_one_left this
    have hℓm := (Nat.mem_primeFactors.mp hℓ)
    rw [hm1] at hℓm
    exact hℓm.1.one_lt.ne' (Nat.dvd_one.mp hℓm.2.1)
  have hMdvd : ∀ ℓ ∈ m₀.primeFactors, ((ℓ : ℤ) - a).natAbs ∣ M₀ :=
    fun ℓ hℓ => Finset.dvd_prod_of_mem _ hℓ
  have hEO : Even a ∨ Odd (b * (m₀ : ℤ)).natAbs := by
    rcases hab with h | h
    · exact Or.inl h
    · right
      rw [Int.natAbs_odd]
      exact h.mul (by exact_mod_cast hodd)
  set δ := min (ε / 3) ((1 / 2 - beta0) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ ε / 3 := min_le_left _ _
  have hδ2 : δ ≤ (1 / 2 - beta0) / 2 := min_le_right _ _
  have hS : Supply 1 a (b * (m₀ : ℤ)).natAbs (beta0 + δ) :=
    (supply_corollary (beta0 + δ) (by linarith) (by linarith)).1 a _ ha
      (Int.natAbs_pos.mpr hbm0) hEO
  have hB1 : 1 ≤ (b * (m₀ : ℤ)).natAbs := Int.natAbs_pos.mpr hbm0
  have hprop := counting_proposition hGRH 1 le_rfl a b (m₀ : ℤ) ha hb hm0 M₀ hMpos hMcop
    (((b * (m₀ : ℤ)).natAbs : ℕ) : ℝ) (by exact_mod_cast hB1) (beta0 + δ) (by linarith)
    (by linarith) hS (ε / 3) (by linarith)
  have htr := p186_transfer m₀ hm₀
    (fun T => {n : ℕ | Squarefree n ∧ (n : ℝ) ≤ T ∧ 2 ≤ n.primeFactors.card ∧
        ∀ p ∈ n.primeFactors, (((b * (m₀ : ℤ)).natAbs : ℕ) : ℝ) < p ∧
          Int.gcd (((1 : ℕ) : ℤ) * p - a) (b * (m₀ : ℤ)) = 1 ∧
          ((Nat.lcm M₀ (((1 : ℕ) : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ (m₀ : ℤ) * n - b})
    (fun T => {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧ (n : ℝ) ≤ T})
    (1 - (beta0 + δ) - ε / 3) (ε / 3) (by linarith) (by linarith)
    (by
      intro T n' hn'
      obtain ⟨hsq', hle, hcd, hall⟩ := hn'
      obtain ⟨h1, h2⟩ := p186_pf_elt a b hb m₀ hm₀ hsq hcopb M₀ hMdvd n' hsq' hcd
        (fun p hp => ⟨(hall p hp).1, (hall p hp).2.2⟩)
      refine ⟨h1, h2, dvd_mul_right _ _, ?_⟩
      have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
      have := (le_div_iff₀ hm').mp hle
      push_cast
      linarith)
    (by
      intro T
      refine (Set.finite_Iic ⌈T⌉₊).subset ?_
      rintro n ⟨_, _, _, hn⟩
      exact (Nat.cast_le (α := ℝ)).mp (hn.trans (Nat.le_ceil T)))
    hprop
  filter_upwards [htr, eventually_ge_atTop (1 : ℝ)] with T hT hT1
  have hexp : 1 - beta0 - ε ≤ 1 - (beta0 + δ) - ε / 3 - ε / 3 := by linarith
  exact (p186_one_le T _ _ hexp hT1).trans hT

private theorem p186_prescribed_factor_main (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Even a ∨ Odd b)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hsq : Squarefree m₀) :
    ((∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n) →
      (Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
        ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ)) →
      (∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n)) ∧
    (GRHStatement →
      (Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
        ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ)) := by
  obtain ⟨h1, h2⟩ := prescribed_factor_parts_12 a b ha hb hab m₀ hm₀ hsq
  exact ⟨h1, h2, fun hGRH => p186_prescribed_factor_iii hGRH a b ha hb hab m₀ hm₀ hsq⟩

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_prescribed_factor (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Even a ∨ Odd b)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hsq : Squarefree m₀) :
    ((∃ n : ℕ, ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n) →
      (Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
        ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in Filter.atTop, T ^ (1 - ABCarmichael.beta0 - ε) ≤
        ({n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧
          (n : ℝ) ≤ T}.ncard : ℝ)) →
      (∃ n : ℕ, ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n)) ∧
    (ABCarmichael.GRHStatement →
      (Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
        ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in Filter.atTop, T ^ (1 - ABCarmichael.beta0 - ε) ≤
        ({n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧
          (n : ℝ) ≤ T}.ncard : ℝ)) :=
  ABCarmichael.p186_prescribed_factor_main a b ha hb hab m₀ hm₀ hsq
