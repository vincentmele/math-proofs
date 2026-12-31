import Mathlib

theorem solution (K π n : ℕ) (hK : 0 < K) (hKp : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ K → ℓ ≤ 3)
    (hπ : Nat.Coprime π K) (hn : n ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % K = π % K ∧
      ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ n → p % ℓ = 1 := by
  classical
  set S := n.primeFactors.filter (5 ≤ ·) with hS
  set R : ℕ := ∏ ℓ ∈ S, ℓ with hR
  have hSp : ∀ ℓ ∈ S, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ n := by
    intro ℓ hℓ
    have h := Finset.mem_filter.1 hℓ
    exact ⟨Nat.prime_of_mem_primeFactors h.1, h.2, Nat.dvd_of_mem_primeFactors h.1⟩
  have hR0 : R ≠ 0 := Finset.prod_ne_zero_iff.2 fun ℓ hℓ => (hSp ℓ hℓ).1.ne_zero
  have hcop : Nat.Coprime K R := by
    refine Nat.Coprime.prod_right fun ℓ hℓ => ?_
    obtain ⟨hp, h5, _⟩ := hSp ℓ hℓ
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_)
    have := hKp ℓ hp h
    omega
  haveI : NeZero K := ⟨hK.ne'⟩
  haveI : NeZero R := ⟨hR0⟩
  haveI : NeZero (K * R) := ⟨mul_ne_zero hK.ne' hR0⟩
  let e := ZMod.chineseRemainder hcop
  have hunit : IsUnit ((π : ZMod K), (1 : ZMod R)) :=
    Prod.isUnit_iff.2 ⟨(ZMod.isUnit_iff_coprime π K).2 hπ, isUnit_one⟩
  have hau : IsUnit (e.symm ((π : ZMod K), (1 : ZMod R))) := hunit.map e.symm
  obtain ⟨p, hpN, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod hau N
  have hpe : e (p : ZMod (K * R)) = ((π : ZMod K), (1 : ZMod R)) := by
    rw [hpa]; exact e.apply_symm_apply _
  have h2 := hpe.symm.trans (map_natCast e p)
  have hpe1 : (π : ZMod K) = (p : ZMod K) := congrArg Prod.fst h2
  have hpe2 : (1 : ZMod R) = (p : ZMod R) := congrArg Prod.snd h2
  refine ⟨p, hp, hpN, ((ZMod.natCast_eq_natCast_iff' p π K).1 hpe1.symm), ?_⟩
  intro ℓ hℓ h5 hℓn
  have hℓS : ℓ ∈ S := Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hℓ, hℓn, hn⟩, h5⟩
  have hℓR : ℓ ∣ R := Finset.dvd_prod_of_mem _ hℓS
  have h3 : (p : ZMod ℓ) = 1 := by
    have := congrArg (ZMod.castHom hℓR (ZMod ℓ)) hpe2.symm
    rw [map_natCast, map_one] at this
    exact this
  have h4 := (ZMod.natCast_eq_natCast_iff' p 1 ℓ).1 (by simpa using h3)
  rw [h4]; exact Nat.mod_eq_of_lt (by omega)
