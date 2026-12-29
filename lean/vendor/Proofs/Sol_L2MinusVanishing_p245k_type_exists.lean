/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245k_type_exists`, Prove2Me theorem 0339f8d7-dadc-5aed-b579-fcb6ae6a5b6b
  https://prove2.me/theorems/0339f8d7-dadc-5aed-b579-fcb6ae6a5b6b
Submission acaaf39b-583c-4bdc-9e35-4d8ce04dae95 by vincentmele,
  submitted 2026-12-27 03:25 UTC, accepted 2026-12-27 03:26 UTC.
Statement by vincentmele, published 2026-12-27 03:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245k_type_exists`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_6_1_key_step

open L2MinusVanishing Filter Topology

namespace P245KExists

private lemma tendsto_Lx : Tendsto Lx atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma ev_x {P : ℝ → Prop} (h : ∀ᶠ L in atTop, P L) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → P (Lx x) :=
  eventually_atTop.1 (tendsto_Lx.eventually h)

private lemma sq_sub_one' (p : ℕ) (hp : 1 ≤ p) : p ^ 2 - 1 = (p - 1) * (p + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have : (m + 1) ^ 2 = m * (m + 1 + 1) + 1 := by ring
  simp only [Nat.add_sub_cancel]
  omega

private lemma mod_succ_zero_iff (r i : ℕ) (hi : 0 < i) (hr : r < i) : (r + 1) % i = 0 ↔ r = i - 1 := by
  constructor
  · intro h
    have h1 : i ∣ r + 1 := Nat.dvd_of_mod_eq_zero h
    have := Nat.le_of_dvd (by omega) h1
    omega
  · intro h
    subst h
    have : i - 1 + 1 = i := by omega
    rw [this]; exact Nat.mod_self i

/-- an odd prime `ℓ` dividing `p ^ 2 - 1` for an odd prime `p`: `ℓ ≤ p` and `p ≡ ±1 (ℓ)` -/
private lemma ell_facts (ℓ p : ℕ) (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (hp : p.Prime) (hp4 : p % 4 = 3)
    (hd : ℓ ∣ p ^ 2 - 1) : ℓ ≤ p ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) := by
  have hp1 : 1 ≤ p := hp.pos
  rw [sq_sub_one' p hp1] at hd
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  have hℓodd : Nat.Coprime 2 ℓ := by
    rw [Nat.coprime_primes Nat.prime_two hℓ]; omega
  have hpe : 2 ∣ p - 1 := by omega
  have hpe' : 2 ∣ p + 1 := by omega
  rcases (Nat.Prime.dvd_mul hℓ).1 hd with h | h
  · have h2 : 2 * ℓ ∣ p - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hℓodd hpe h
    have := Nat.le_of_dvd (by omega) h2
    refine ⟨by omega, Or.inl ?_⟩
    obtain ⟨k, hk⟩ := h
    have : p = ℓ * k + 1 := by omega
    rw [this, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · have h2 : 2 * ℓ ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hℓodd hpe' h
    have := Nat.le_of_dvd (by omega) h2
    refine ⟨by omega, Or.inr ?_⟩
    have hlt : p % ℓ < ℓ := Nat.mod_lt _ (by omega)
    have h0 : (p % ℓ + 1) % ℓ = 0 := by
      rw [Nat.mod_add_mod]; exact Nat.mod_eq_zero_of_dvd h
    exact (mod_succ_zero_iff _ ℓ (by omega) hlt).1 h0

end P245KExists

open P245KExists in
open Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245k_type_exists : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 12 = 1 →
    L2minus n ≠ 0 →
    (¬ ∃ d : ℕ, (d ∣ n ∨ d ∣ n + 1) ∧ x ^ (1 / 4 : ℝ) < d ∧ (Pplus d : ℝ) ≤ T1 x) →
    ∃ (R Λ : Finset ℕ) (n1 : ℕ), R ⊆ primesIcc5 (y1 x) ∧ 1 ≤ n1 ∧ (n1 : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧
      ((∏ ℓ ∈ Λ, ℓ : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧ (∀ ℓ ∈ Λ, ℓ.Prime ∧ y1 x < ℓ ∧ (ℓ : ℝ) ≤ T1 x) ∧
      (∀ p : ℕ, p.Prime → p ∣ n1 →
        t0 x < p ∧ (p : ℝ) ≤ T1 x ∧ p ∉ Λ ∧ ∃ ℓ ∈ Λ, p % ℓ = 1 ∨ p % ℓ = ℓ - 1) ∧
      (∃ f : ℕ → ℕ, Set.InjOn f (Λ : Set ℕ) ∧
        ∀ ℓ ∈ Λ, (f ℓ).Prime ∧ f ℓ ∣ n1 ∧ (f ℓ % ℓ = 1 ∨ f ℓ % ℓ = ℓ - 1)) ∧
      (∀ ℓ ∈ primesIcc5 (y1 x), (ℓ ∣ n + 1 ↔ ℓ ∈ R)) ∧ (∀ ℓ ∈ Λ, ℓ ∣ n + 1) ∧ n1 ∣ n ∧
      ∀ p : ℕ, p ∈ Sprime x R → p ∉ Λ → ¬ p ∣ n / n1 := by
  obtain ⟨x₂, hkey⟩ := lemma_6_1_key_step
  have hev : ∀ᶠ L : ℝ in atTop, 2 ≤ L := eventually_ge_atTop 2
  obtain ⟨x₁, hx₁⟩ := ev_x hev
  refine ⟨max (max x₁ x₂) (Real.exp (Real.exp 2)), fun x hx n hn1 hnp h12 hL hne => ?_⟩
  have hx₁x : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₂x : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (Real.exp 2) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 1 < x := by
    have : (1 : ℝ) < Real.exp (Real.exp 2) := Real.one_lt_exp_iff.2 (Real.exp_pos _)
    linarith
  have hx0 : 0 < x := by linarith
  have hL2 : 2 ≤ Lx x := hx₁ x hx₁x
  have hy1 : (4 : ℝ) ≤ y1 x := by unfold y1; nlinarith
  have hT1 : 1 ≤ T1 x := by
    unfold T1
    exact Real.one_le_rpow hxpos.le (by positivity)
  have hn0 : n ≠ 0 := by omega
  -- the data
  set R := R0 x n with hRdef
  set F := n.primeFactors.filter (fun p : ℕ => p ∈ Sprime x R) with hF
  have hFmem : ∀ p ∈ F, p.Prime ∧ p ∣ n ∧ p ∈ Sprime x R := by
    intro p hp
    rw [hF, Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact ⟨hp.1.1, hp.1.2.1, hp.2⟩
  have hFmem' : ∀ p, p.Prime → p ∣ n → p ∈ Sprime x R → p ∈ F := by
    intro p hp hpn hS
    rw [hF, Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp, hpn, hn0⟩, hS⟩
  set n1 : ℕ := ∏ p ∈ F, p ^ n.factorization p with hn1def
  let lf : ℕ → ℕ := fun p => sInf {ℓ : ℕ | ℓ.Prime ∧ y1 x < ℓ ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1}
  have hlf : ∀ p ∈ F, (lf p).Prime ∧ y1 x < lf p ∧ lf p ∣ n + 1 ∧ lf p ∣ p ^ 2 - 1 := by
    intro p hp
    obtain ⟨hpp, hpn, hS⟩ := hFmem p hp
    obtain ⟨ℓ, hℓ⟩ := hkey x hx₂x n p hn1 hnp h12 hL hS hpn
    exact Nat.sInf_mem (s := {ℓ : ℕ | ℓ.Prime ∧ y1 x < ℓ ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1})
      ⟨ℓ, hℓ.1, hℓ.2.1, hℓ.2.2.1, hℓ.2.2.2⟩
  have hlf3 : ∀ p ∈ F, 3 ≤ lf p := by
    intro p hp
    have h1 := (hlf p hp).2.1
    have h2 := (hlf p hp).1.two_le
    have : (4 : ℝ) < lf p := by linarith
    have : 4 < lf p := by exact_mod_cast this
    omega
  have hlfp : ∀ p ∈ F, lf p ≤ p ∧ (p % lf p = 1 ∨ p % lf p = lf p - 1) := by
    intro p hp
    obtain ⟨hpp, hpn, hS⟩ := hFmem p hp
    exact ell_facts (lf p) p (hlf p hp).1 (hlf3 p hp) hpp hS.2.2.2.1 (hlf p hp).2.2.2
  set Λ := F.image lf with hΛdef
  have hΛmem : ∀ ℓ ∈ Λ, ∃ p ∈ F, lf p = ℓ := by
    intro ℓ hℓ
    obtain ⟨p, hp, h⟩ := Finset.mem_image.1 hℓ
    exact ⟨p, hp, h⟩
  have hΛprops : ∀ ℓ ∈ Λ, ℓ.Prime ∧ y1 x < ℓ ∧ ℓ ∣ n + 1 ∧ (ℓ : ℝ) ≤ T1 x := by
    intro ℓ hℓ
    obtain ⟨p, hp, rfl⟩ := hΛmem ℓ hℓ
    obtain ⟨h1, h2, h3, _⟩ := hlf p hp
    have h4 := (hlfp p hp).1
    have hp1 := (hFmem p hp).2.2.2.2.1
    refine ⟨h1, h2, h3, le_trans (by exact_mod_cast h4) hp1⟩
  -- prime factors of n1
  have hn1pf : ∀ p, p.Prime → p ∣ n1 → p ∈ F := by
    intro p hp hd
    obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hd
    have hqprime := (hFmem q hq).1
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hdq
    have := (Nat.prime_dvd_prime_iff_eq hp hqprime).1 hpq
    exact this ▸ hq
  have hn1dvd : n1 ∣ n := by
    have h := Finset.prod_dvd_prod_of_subset F n.primeFactors (fun p => p ^ n.factorization p)
      (by intro p hp; exact (Nat.mem_primeFactors.2 ⟨(hFmem p hp).1, (hFmem p hp).2.1, hn0⟩))
    rw [← Nat.prod_primeFactors_pow_factorization hn0] at h
    exact h
  have hn1pos : 1 ≤ n1 := by
    apply Nat.one_le_iff_ne_zero.2
    apply Finset.prod_ne_zero_iff.2
    intro p hp
    exact pow_ne_zero _ (hFmem p hp).1.ne_zero
  have hpplus : ∀ d : ℕ, d ≠ 0 → (∀ p, p.Prime → p ∣ d → (p : ℝ) ≤ T1 x) → (Pplus d : ℝ) ≤ T1 x := by
    intro d hd0 h
    unfold Pplus
    rw [Nat.cast_max]
    refine max_le (by simpa using hT1) ?_
    have : d.primeFactors.sup id ≤ d.primeFactors.sup id := le_rfl
    by_cases hemp : d.primeFactors = ∅
    · rw [hemp]; simp; linarith
    · obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup d.primeFactors (Finset.nonempty_iff_ne_empty.2 hemp) id
      rw [hpe]
      have hp' := Nat.mem_primeFactors.1 hp
      exact h p hp'.1 hp'.2.1
  refine ⟨R, Λ, n1, ?_, hn1pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hn1dvd, ?_⟩
  · -- R ⊆ primesIcc5
    intro ℓ hℓ
    rw [hRdef, R0, Finset.mem_filter] at hℓ
    exact hℓ.1
  · -- n1 ≤ x^(1/4)
    by_contra hcon
    have hcon := not_le.1 hcon
    apply hne
    refine ⟨n1, Or.inl hn1dvd, hcon, hpplus n1 (by omega) (fun p hp hd => ?_)⟩
    exact (hFmem p (hn1pf p hp hd)).2.2.2.2.1
  · -- ∏Λ ≤ x^(1/4)
    by_contra hcon
    have hcon := not_le.1 hcon
    apply hne
    have hdvd : ∏ ℓ ∈ Λ, ℓ ∣ n + 1 :=
      Finset.prod_primes_dvd (n + 1) (fun ℓ hℓ => (Nat.prime_iff.1 (hΛprops ℓ hℓ).1))
        (fun ℓ hℓ => (hΛprops ℓ hℓ).2.2.1)
    have hpos : ∏ ℓ ∈ Λ, ℓ ≠ 0 := Finset.prod_ne_zero_iff.2 (fun ℓ hℓ => (hΛprops ℓ hℓ).1.ne_zero)
    refine ⟨∏ ℓ ∈ Λ, ℓ, Or.inr hdvd, hcon, hpplus _ hpos (fun p hp hd => ?_)⟩
    obtain ⟨ℓ, hℓ, hdℓ⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hd
    have := (Nat.prime_dvd_prime_iff_eq hp (hΛprops ℓ hℓ).1).1 hdℓ
    rw [this]; exact (hΛprops ℓ hℓ).2.2.2
  · intro ℓ hℓ
    exact ⟨(hΛprops ℓ hℓ).1, (hΛprops ℓ hℓ).2.1, (hΛprops ℓ hℓ).2.2.2⟩
  · intro p hp hd
    have hpF := hn1pf p hp hd
    obtain ⟨_, _, hS⟩ := hFmem p hpF
    refine ⟨hS.2.1, hS.2.2.1, ?_, lf p, Finset.mem_image_of_mem _ hpF, (hlfp p hpF).2⟩
    intro hpΛ
    have h1 := (hΛprops p hpΛ).2.2.1
    have h2 := (hFmem p hpF).2.1
    have : p ∣ 1 := by
      have := (Nat.dvd_add_right h2).1 h1
      exact this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  · -- the injective choice
    refine ⟨fun ℓ => if h : ∃ p ∈ F, lf p = ℓ then h.choose else 0, ?_, ?_⟩
    · intro ℓ hℓ ℓ' hℓ' h
      have h1 : ∃ p ∈ F, lf p = ℓ := hΛmem ℓ hℓ
      have h2 : ∃ p ∈ F, lf p = ℓ' := hΛmem ℓ' hℓ'
      simp only [dif_pos h1, dif_pos h2] at h
      calc ℓ = lf h1.choose := h1.choose_spec.2.symm
        _ = lf h2.choose := by rw [h]
        _ = ℓ' := h2.choose_spec.2
    · intro ℓ hℓ
      have h1 : ∃ p ∈ F, lf p = ℓ := hΛmem ℓ hℓ
      simp only [dif_pos h1]
      have hch := h1.choose_spec
      generalize h1.choose = p0 at hch ⊢
      obtain ⟨hpF, hlfeq⟩ := hch
      subst hlfeq
      have hp := hFmem _ hpF
      refine ⟨hp.1, ?_, (hlfp _ hpF).2⟩
      refine dvd_trans (dvd_pow_self _ ?_) (Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hpF)
      exact (Nat.Prime.factorization_pos_of_dvd hp.1 hn0 hp.2.1).ne'
  · intro ℓ hℓ
    rw [hRdef, R0, Finset.mem_filter]
    exact ⟨fun h => ⟨hℓ, h⟩, fun h => h.2⟩
  · intro ℓ hℓ
    exact (hΛprops ℓ hℓ).2.2.1
  · intro p hpS hpΛ hpd
    have hpn : p ∣ n := dvd_trans hpd (Nat.div_dvd_of_dvd hn1dvd)
    have hpp := hpS.1
    have hpF := hFmem' p hpp hpn hpS
    have hsplit := Finset.mul_prod_erase F (fun p => p ^ n.factorization p) hpF
    obtain ⟨m, hm⟩ := hpd
    have hdiv : n1 * (n / n1) = n := Nat.mul_div_cancel' hn1dvd
    have hmain : p ^ (n.factorization p + 1) ∣ n1 * (n / n1) := by
      have e : n1 = p ^ n.factorization p * ∏ q ∈ F.erase p, q ^ n.factorization q := by
        rw [hn1def]; exact hsplit.symm
      rw [hm, e]
      exact ⟨(∏ q ∈ F.erase p, q ^ n.factorization q) * m, by ring⟩
    rw [hdiv] at hmain
    exact Nat.pow_succ_factorization_not_dvd hn0 hpp hmain
