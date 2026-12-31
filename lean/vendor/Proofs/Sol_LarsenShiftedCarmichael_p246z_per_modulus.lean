/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246z_per_modulus`, Prove2Me theorem 643b8b5a-01d1-5bb1-87ab-c6f379de778f
  https://prove2.me/theorems/643b8b5a-01d1-5bb1-87ab-c6f379de778f
Submission ad79a444-e790-4325-b3a3-531eede2ce85 by vincentmele,
  submitted 2026-12-30 03:19 UTC, accepted 2026-12-30 03:21 UTC.
Statement by vincentmele, published 2026-12-30 03:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 03:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_per_modulus`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246z_dichotomy
import Theorems.Thm_LarsenShiftedCarmichael_p246z_quad_char
import Theorems.Thm_LarsenShiftedCarmichael_p246z_greedy

/-!
One modulus `k = 2m`, `m` odd. Put `G = (ℤ/m)ˣ`, of order `φ(k) = 2^e r` (`r` odd, `2^e ≤ Hmax`), `ψ g = g^r`. Each `J`-subset
`T` has the class `f T ∈ G` of `B(T) = ∏_{p ∈ Bf T} p`. Call a class `h ∈ ψ(G)` popular if at least
`θ = C(N,J)/(Hmax J²)` of the `T` have `ψ(f T) = h`. By `p246z_dichotomy`, either the target class is a product of
fewer than `Hmax` popular classes, and `p246z_greedy` picks pairwise disjoint `J`-subsets (disjoint from `A`) with
those classes, so `∏A ∏B(T_i)` agrees with `τ` after raising to the odd power `r`; or some non-trivial sign character
of `G` is `1` on all popular classes, hence equals a Jacobi symbol `(·/q)`, `q ∣ m`, by `p246z_quad_char`, and then
`(B(T)/q) ≠ 1` only for the unpopular `T`, fewer than `ψ(G) θ ≤ C(N,J)/J²`.
-/

open Finset LarsenShiftedCarmichael

namespace P246zPM

private lemma range_card_le {G : Type} [CommGroup G] [Fintype G] (e r : ℕ) (hr : Odd r)
    (hcard : Fintype.card G = 2 ^ e * r) :
    Nat.card (powMonoidHom r : G →* G).range ≤ 2 ^ e := by
  set ψ : G →* G := powMonoidHom r with hψ
  have hψapp : ∀ g, ψ g = g ^ r := fun g => rfl
  have h2pow : ∀ y : ψ.range, y ^ (2 ^ e) = 1 := by
    rintro ⟨_, g, rfl⟩
    apply Subtype.ext
    show (ψ g) ^ (2 ^ e) = 1
    have hrm : r * 2 ^ e = Fintype.card G := by rw [hcard]; ring
    rw [hψapp, ← pow_mul, hrm]
    exact pow_card_eq_one
  have hpg : IsPGroup 2 ψ.range := fun y => ⟨e, h2pow y⟩
  obtain ⟨n, hn⟩ := hpg.exists_card_eq
  have hdvd : Nat.card ψ.range ∣ 2 ^ e * r := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card ψ.range
  rw [hn] at hdvd ⊢
  have hcop : Nat.Coprime (2 ^ n) r :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (by rintro ⟨c, hc⟩; rcases hr with ⟨d, hd⟩; omega))
  have : 2 ^ n ∣ 2 ^ e := hcop.dvd_of_dvd_mul_right hdvd
  exact Nat.le_of_dvd (by positivity) this

private lemma odd_of_coprime_even {n k : ℕ} (hk : 2 ∣ k) (h : Nat.Coprime n k) : Odd n := by
  rcases Nat.even_or_odd n with he | ho
  · exfalso
    have := Nat.dvd_gcd he.two_dvd hk
    rw [h] at this
    exact absurd (Nat.le_of_dvd one_pos this) (by norm_num)
  · exact ho

end P246zPM

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_per_modulus (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime) (J : ℕ) (hJ : 0 < J)
    (Bf : Finset ℕ → Finset ℕ) (hBf : ∀ T ∈ C.powersetCard J, Bf T ⊆ T)
    (k Hmax : ℕ) (hk4 : k % 4 = 2) (hCk : ∀ p ∈ C, Nat.Coprime p k)
    (hH : 2 ^ padicValNat 2 (Nat.totient k) ≤ Hmax) (hN : Hmax ^ 2 * J ^ 4 < C.card) :
    (∀ A ⊆ C, A.card ≤ J → ∀ τ : ℕ, Nat.Coprime τ k → ∃ s < Hmax, ∃ T : Fin s → Finset ℕ,
      (∀ i, T i ∈ C.powersetCard J) ∧ (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) ∧
      ∃ m : ℕ, Odd m ∧ ((∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p) ^ m ≡ τ ^ m [MOD k]) ∨
    (∃ q : ℕ, Odd q ∧ 1 < q ∧ q ∣ k ∧
      ((C.powersetCard J).filter (fun T => jacobiSym ((∏ p ∈ Bf T, p : ℕ) : ℤ) q ≠ 1)).card * J ^ 2 ≤
        C.card.choose J) := by
  have hHmax : 1 ≤ Hmax := le_trans Nat.one_le_two_pow hH
  have hJN : J ≤ C.card := by
    have h1 : J ≤ J ^ 4 := Nat.le_self_pow (by norm_num) J
    have h2 : J ^ 4 ≤ Hmax ^ 2 * J ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  -- the modulus
  set m := k / 2 with hm
  have hk : k = 2 * m := by omega
  have hmodd : Odd m := by rw [Nat.odd_iff]; omega
  have hmpos : 0 < m := hmodd.pos
  haveI : NeZero m := ⟨hmpos.ne'⟩
  have hcop2m : Nat.Coprime 2 m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
      rintro ⟨c, hc⟩; rcases hmodd with ⟨d, hd⟩; omega)
  have hmk : m ∣ k := ⟨2, by omega⟩
  have h2k : 2 ∣ k := ⟨m, hk⟩
  -- group order
  have hcardG : Fintype.card (ZMod m)ˣ = Nat.totient k := by
    rw [ZMod.card_units_eq_totient, hk, Nat.totient_mul hcop2m]
    simp [Nat.totient_two]
  have hφne : Nat.totient k ≠ 0 := (Nat.totient_pos.mpr (by omega)).ne'
  obtain ⟨e, r, hr, hφ⟩ := Nat.exists_eq_two_pow_mul_odd hφne
  have hv : padicValNat 2 (Nat.totient k) = e := by
    rw [hφ, padicValNat.mul (by positivity) hr.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by rintro ⟨c, hc⟩; rcases hr with ⟨d, hd⟩; omega)]
    simp
  rw [hv] at hH
  have hcard : Fintype.card (ZMod m)ˣ = 2 ^ e * r := by rw [hcardG, hφ]
  -- class function
  set Fam := C.powersetCard J with hFam
  set N := C.card with hNdef
  set W := N.choose J with hW
  have hWpos : (0 : ℝ) < W := by exact_mod_cast Nat.choose_pos hJN
  have hBcop : ∀ T ∈ Fam, Nat.Coprime (∏ p ∈ Bf T, p) m := by
    intro T hT
    apply Nat.Coprime.prod_left
    intro p hp
    exact (hCk p ((mem_powersetCard.mp hT).1 (hBf T hT hp))).coprime_dvd_right hmk
  let f : Finset ℕ → (ZMod m)ˣ := fun T =>
    if h : Nat.Coprime (∏ p ∈ Bf T, p) m then ZMod.unitOfCoprime _ h else 1
  have hf : ∀ T ∈ Fam, (((f T : (ZMod m)ˣ)) : ZMod m) = ((∏ p ∈ Bf T, p : ℕ) : ZMod m) := by
    intro T hT
    simp only [f, dif_pos (hBcop T hT), ZMod.coe_unitOfCoprime]
  set θ : ℝ := (W : ℝ) / ((Hmax : ℝ) * (J : ℝ) ^ 2) with hθ
  let Pop : Set (ZMod m)ˣ := {h | (∃ g' : (ZMod m)ˣ, g' ^ r = h) ∧
      θ ≤ (((Fam.filter (fun T => (f T) ^ r = h)).card : ℕ) : ℝ)}
  have h2e : 2 ^ e ≤ Hmax := hH
  rcases LarsenShiftedCarmichael.p246z_dichotomy e r hr hcard Pop (fun g hg => hg.1) with hwords | ⟨χ, hχ1, hχ⟩
  · -- generation case
    left
    intro A hAC hAJ τ hτ
    have hAcop : Nat.Coprime (∏ p ∈ A, p) m := by
      apply Nat.Coprime.prod_left
      intro p hp
      exact (hCk p (hAC hp)).coprime_dvd_right hmk
    have hτm : Nat.Coprime τ m := hτ.coprime_dvd_right hmk
    set uA : (ZMod m)ˣ := ZMod.unitOfCoprime _ hAcop with huA
    set uτ : (ZMod m)ˣ := ZMod.unitOfCoprime τ hτm with huτ
    obtain ⟨l, hlPop, hlprod, hllen⟩ := hwords ((uτ * uA⁻¹) ^ r) ⟨uτ * uA⁻¹, rfl⟩
    have hlen : l.length < Hmax := lt_of_lt_of_le hllen h2e
    have hθ' : ((A.card + l.length * J : ℕ) : ℝ) * J * (N.choose J : ℝ) < θ * N := by
      have h1 : A.card + l.length * J ≤ Hmax * J := by nlinarith
      have h1' : ((A.card + l.length * J : ℕ) : ℝ) ≤ (Hmax : ℝ) * J := by exact_mod_cast h1
      have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
      have hH0 : (0 : ℝ) < Hmax := by exact_mod_cast hHmax
      have hNr : (Hmax : ℝ) ^ 2 * (J : ℝ) ^ 4 < N := by exact_mod_cast hN
      have step1 : ((A.card + l.length * J : ℕ) : ℝ) * J * (N.choose J : ℝ) ≤ (Hmax : ℝ) * J * J * W := by
        have : (0 : ℝ) ≤ (J : ℝ) * W := by positivity
        calc ((A.card + l.length * J : ℕ) : ℝ) * J * (N.choose J : ℝ)
            = ((A.card + l.length * J : ℕ) : ℝ) * ((J : ℝ) * W) := by rw [hW]; ring
          _ ≤ ((Hmax : ℝ) * J) * ((J : ℝ) * W) := mul_le_mul_of_nonneg_right h1' this
          _ = (Hmax : ℝ) * J * J * W := by ring
      refine lt_of_le_of_lt step1 ?_
      rw [hθ, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      have : W * ((Hmax : ℝ) ^ 2 * (J : ℝ) ^ 4) < W * N := mul_lt_mul_of_pos_left hNr hWpos
      nlinarith
    obtain ⟨T, hT, hdisj, hdA⟩ := LarsenShiftedCarmichael.p246z_greedy C J hJN (fun T => (f T) ^ r) θ l A
      (fun h hh => (hlPop h hh).2) hθ'
    refine ⟨l.length, hlen, T, fun i => (hT i).1, hdisj, hdA, r, hr, ?_⟩
    -- the congruence
    set X : ℕ := (∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p with hX
    have hBi : ∀ i, Nat.Coprime (∏ p ∈ Bf (T i), p) m := fun i => hBcop _ (hT i).1
    have hXcop : Nat.Coprime X m := Nat.Coprime.mul (hAcop) (Nat.Coprime.prod_left (fun i _ => hBi i))
    have hXk : Nat.Coprime X k := by
      apply Nat.Coprime.mul
      · apply Nat.Coprime.prod_left; intro p hp; exact hCk p (hAC hp)
      · apply Nat.Coprime.prod_left; intro i _
        apply Nat.Coprime.prod_left; intro p hp
        exact hCk p ((mem_powersetCard.mp (hT i).1).1 (hBf _ (hT i).1 hp))
    have hunit : (ZMod.unitOfCoprime X hXcop : (ZMod m)ˣ) = uA * ∏ i, f (T i) := by
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime, Units.val_mul, Units.coe_prod]
      simp only [huA, ZMod.coe_unitOfCoprime]
      rw [hX]
      push_cast
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [hf _ (hT i).1, Nat.cast_prod]
    have hpow : (ZMod.unitOfCoprime X hXcop) ^ r = uτ ^ r := by
      rw [hunit, mul_pow, ← Finset.prod_pow]
      have h1 : ∏ i, (f (T i)) ^ r = l.prod := by
        rw [← Fin.prod_univ_getElem]
        apply Finset.prod_congr rfl
        intro i _
        exact (hT i).2
      rw [h1, hlprod, mul_pow, inv_pow, mul_left_comm, mul_inv_cancel, mul_one]
    have hmodm : X ^ r ≡ τ ^ r [MOD m] := by
      have := congrArg (fun u : (ZMod m)ˣ => ((u : ZMod m))) hpow
      simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, huτ] at this
      rw [← Nat.cast_pow, ← Nat.cast_pow] at this
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp this
    have hXodd : Odd X := P246zPM.odd_of_coprime_even h2k hXk
    have hτodd : Odd τ := P246zPM.odd_of_coprime_even h2k hτ
    have hmod2 : X ^ r ≡ τ ^ r [MOD 2] := by
      have h1 := Nat.odd_iff.mp (hXodd.pow (n := r))
      have h2 := Nat.odd_iff.mp (hτodd.pow (n := r))
      unfold Nat.ModEq; omega
    rw [hk]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop2m).mp ⟨hmod2, hmodm⟩
  · -- quadratic character case
    right
    obtain ⟨q, hqm, hqs, hq1, hqχ⟩ := LarsenShiftedCarmichael.p246z_quad_char m hmodd χ
    have hq : 1 < q := hq1 hχ1
    refine ⟨q, Odd.of_dvd_nat hmodd hqm, hq, hqm.trans hmk, ?_⟩
    -- Bad ⊆ NP
    set NP := Fam.filter (fun T => (f T) ^ r ∉ Pop) with hNP
    have hBad : (Fam.filter (fun T => jacobiSym ((∏ p ∈ Bf T, p : ℕ) : ℤ) q ≠ 1)) ⊆ NP := by
      intro T hT
      rw [mem_filter] at hT ⊢
      refine ⟨hT.1, fun hmem => hT.2 ?_⟩
      have h1 := hqχ (f T)
      rw [hχ (f T) hmem] at h1
      have hval : ((f T : (ZMod m)ˣ) : ZMod m).val = (∏ p ∈ Bf T, p) % m := by
        rw [hf T hT.1, ZMod.val_natCast]
      rw [hval] at h1
      have h2 : jacobiSym ((((∏ p ∈ Bf T, p) % m : ℕ)) : ℤ) q = jacobiSym ((∏ p ∈ Bf T, p : ℕ) : ℤ) q := by
        apply jacobiSym.mod_left'
        have : ((∏ p ∈ Bf T, p) % m) % q = (∏ p ∈ Bf T, p) % q := Nat.mod_mod_of_dvd _ hqm
        exact_mod_cast this
      rw [h2] at h1
      simpa using h1.symm
    -- |NP| ≤ |Hs| θ
    set Hs : Finset (ZMod m)ˣ := Finset.univ.filter (fun h => (∃ g' : (ZMod m)ˣ, g' ^ r = h) ∧ h ∉ Pop) with hHs
    have hNPsub : NP ⊆ Hs.biUnion (fun h => Fam.filter (fun T => (f T) ^ r = h)) := by
      intro T hT
      rw [hNP, mem_filter] at hT
      rw [mem_biUnion]
      refine ⟨(f T) ^ r, ?_, ?_⟩
      · rw [hHs, mem_filter]; exact ⟨mem_univ _, ⟨f T, rfl⟩, hT.2⟩
      · rw [mem_filter]; exact ⟨hT.1, rfl⟩
    have hHscard : Hs.card ≤ Hmax := by
      have h1 : Hs ⊆ Finset.univ.filter (fun h => h ∈ (powMonoidHom r : (ZMod m)ˣ →* (ZMod m)ˣ).range) := by
        intro h hh
        rw [hHs, mem_filter] at hh
        rw [mem_filter]
        obtain ⟨g', hg'⟩ := hh.2.1
        exact ⟨mem_univ _, ⟨g', hg'⟩⟩
      have h2 := card_le_card h1
      have h4 : (Finset.univ.filter (fun h => h ∈ (powMonoidHom r : (ZMod m)ˣ →* (ZMod m)ˣ).range)).card =
          Nat.card (powMonoidHom r : (ZMod m)ˣ →* (ZMod m)ˣ).range := by
        rw [Nat.card_eq_fintype_card]
        exact (Fintype.card_subtype _).symm
      have h3 := P246zPM.range_card_le (G := (ZMod m)ˣ) e r hr hcard
      omega
    have hfib : ∀ h ∈ Hs, (((Fam.filter (fun T => (f T) ^ r = h)).card : ℕ) : ℝ) ≤ θ := by
      intro h hh
      rw [hHs, mem_filter] at hh
      by_contra hcon
      push Not at hcon
      exact hh.2.2 ⟨hh.2.1, hcon.le⟩
    have hNPle : (NP.card : ℝ) ≤ (Hmax : ℝ) * θ := by
      have h1 := card_le_card hNPsub
      have h2 := card_biUnion_le (s := Hs) (t := fun h => Fam.filter (fun T => (f T) ^ r = h))
      have h3 : (NP.card : ℝ) ≤ ∑ h ∈ Hs, (((Fam.filter (fun T => (f T) ^ r = h)).card : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h2
      refine h3.trans ?_
      calc ∑ h ∈ Hs, (((Fam.filter (fun T => (f T) ^ r = h)).card : ℕ) : ℝ) ≤ ∑ h ∈ Hs, θ := sum_le_sum hfib
        _ = (Hs.card : ℝ) * θ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (Hmax : ℝ) * θ := by
          have hθ0 : 0 ≤ θ := by positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hHscard) hθ0
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    have hH0 : (0 : ℝ) < Hmax := by exact_mod_cast hHmax
    have hBadle : ((((Fam.filter (fun T => jacobiSym ((∏ p ∈ Bf T, p : ℕ) : ℤ) q ≠ 1)).card : ℕ)) : ℝ) ≤
        (NP.card : ℝ) := by exact_mod_cast card_le_card hBad
    have hfin : ((((Fam.filter (fun T => jacobiSym ((∏ p ∈ Bf T, p : ℕ) : ℤ) q ≠ 1)).card : ℕ)) : ℝ) *
        (J : ℝ) ^ 2 ≤ W := by
      have h1 : (Hmax : ℝ) * θ = (W : ℝ) / (J : ℝ) ^ 2 := by
        rw [hθ]; field_simp
      have h2 := hBadle.trans (hNPle.trans h1.le)
      rw [le_div_iff₀ (by positivity)] at h2
      exact h2
    exact_mod_cast hfin
