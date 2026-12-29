/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245a_crt_sum`, Prove2Me theorem 08b6cf22-e010-5632-a394-330a3acfdaa1
  https://prove2.me/theorems/08b6cf22-e010-5632-a394-330a3acfdaa1
Submission 702ae0ca-2c2a-45b2-abe6-f1a96fc59671 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC.
Statement by vincentmele, published 2026-12-27 01:15 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245a_crt_sum`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

private lemma zero_of_local (n : ℕ) (hn : 0 < n) (c : ZMod n)
    (h : ∀ p ∈ n.primeFactors, ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) c = 0) :
    c = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  by_cases hc : c.val = 0
  · exact (ZMod.val_eq_zero c).1 hc
  have hdvd : n ∣ c.val := by
    rw [← Nat.factorization_le_iff_dvd hn.ne' hc]
    intro q
    by_cases hq : q ∈ n.primeFactors
    · have hq' := h q hq
      have : q ^ n.factorization q ∣ c.val := by
        have h2 := ZMod.natCast_zmod_val c
        rw [← h2] at hq'
        rw [map_natCast] at hq'
        exact (ZMod.natCast_eq_zero_iff _ _).1 hq'
      have hqp := Nat.prime_of_mem_primeFactors hq
      exact (hqp.pow_dvd_iff_le_factorization hc).1 this
    · have : n.factorization q = 0 := by
        apply Finsupp.notMem_support_iff.1
        rwa [Nat.support_factorization]
      rw [this]; exact Nat.zero_le _
  have := (ZMod.natCast_zmod_val c).symm
  rw [this]
  exact (ZMod.natCast_eq_zero_iff _ _).2 hdvd

private lemma crt_inj (n : ℕ) (hn : 0 < n) (a a' : ℕ) (ha : a < n) (ha' : a' < n)
    (h : ∀ p ∈ n.primeFactors, a % p ^ n.factorization p = a' % p ^ n.factorization p) : a = a' := by
  have : NeZero n := ⟨hn.ne'⟩
  have h0 : ((a : ZMod n) - a') = 0 := by
    apply zero_of_local n hn
    intro p hp
    rw [map_sub, map_natCast, map_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
    exact h p hp
  rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at h0
  exact h0

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245a_crt_sum (n : ℕ) (hn : 0 < n) (H : (↥n.primeFactors → ℕ × ℕ) → ℚ) :
    ∑ x ∈ Finset.range n ×ˢ Finset.range n,
      H (fun p => (x.1 % p.1 ^ n.factorization p.1, x.2 % p.1 ^ n.factorization p.1)) =
    ∑ y ∈ Fintype.piFinset (fun p : ↥n.primeFactors =>
      Finset.range (p.1 ^ n.factorization p.1) ×ˢ Finset.range (p.1 ^ n.factorization p.1)), H y := by
  have hpos : ∀ p : ↥n.primeFactors, 0 < p.1 ^ n.factorization p.1 := fun p =>
    pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
  have hi : ∀ x ∈ Finset.range n ×ˢ Finset.range n,
      (fun p : ↥n.primeFactors => (x.1 % p.1 ^ n.factorization p.1, x.2 % p.1 ^ n.factorization p.1)) ∈
        Fintype.piFinset (fun p : ↥n.primeFactors =>
          Finset.range (p.1 ^ n.factorization p.1) ×ˢ Finset.range (p.1 ^ n.factorization p.1)) := by
    intro x _
    rw [Fintype.mem_piFinset]
    intro p
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt _ (hpos p), Nat.mod_lt _ (hpos p)⟩
  have hinj : ∀ x ∈ Finset.range n ×ˢ Finset.range n, ∀ x' ∈ Finset.range n ×ˢ Finset.range n,
      (fun p : ↥n.primeFactors => (x.1 % p.1 ^ n.factorization p.1, x.2 % p.1 ^ n.factorization p.1)) =
      (fun p : ↥n.primeFactors => (x'.1 % p.1 ^ n.factorization p.1, x'.2 % p.1 ^ n.factorization p.1)) →
      x = x' := by
    intro x hx x' hx' h
    simp only [Finset.mem_product, Finset.mem_range] at hx hx'
    have h1 : ∀ p ∈ n.primeFactors, x.1 % p ^ n.factorization p = x'.1 % p ^ n.factorization p := by
      intro p hp
      exact congrArg Prod.fst (congrFun h ⟨p, hp⟩)
    have h2 : ∀ p ∈ n.primeFactors, x.2 % p ^ n.factorization p = x'.2 % p ^ n.factorization p := by
      intro p hp
      exact congrArg Prod.snd (congrFun h ⟨p, hp⟩)
    exact Prod.ext (crt_inj n hn _ _ hx.1 hx'.1 h1) (crt_inj n hn _ _ hx.2 hx'.2 h2)
  have hcard : (Fintype.piFinset (fun p : ↥n.primeFactors =>
      Finset.range (p.1 ^ n.factorization p.1) ×ˢ Finset.range (p.1 ^ n.factorization p.1))).card ≤
      (Finset.range n ×ˢ Finset.range n).card := by
    rw [Fintype.card_piFinset, Finset.card_product, Finset.card_range]
    have : ∏ p : ↥n.primeFactors, ((Finset.range (p.1 ^ n.factorization p.1) ×ˢ
        Finset.range (p.1 ^ n.factorization p.1)).card) = n * n := by
      simp only [Finset.card_product, Finset.card_range]
      rw [Finset.prod_mul_distrib]
      have h3 : ∏ p : ↥n.primeFactors, p.1 ^ n.factorization p.1 = n := by
        rw [Finset.prod_coe_sort n.primeFactors (fun p => p ^ n.factorization p)]
        have := Nat.prod_factorization_pow_eq_self hn.ne'
        rw [Finsupp.prod, Nat.support_factorization] at this
        exact this
      rw [h3]
    rw [this]
  apply (Finset.sum_bij (fun x _ => (fun p : ↥n.primeFactors =>
      (x.1 % p.1 ^ n.factorization p.1, x.2 % p.1 ^ n.factorization p.1))) hi hinj ?_ ?_)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.surj_on_of_inj_on_of_card_le
      (fun x _ => (fun p : ↥n.primeFactors =>
        (x.1 % p.1 ^ n.factorization p.1, x.2 % p.1 ^ n.factorization p.1))) hi (fun a₁ a₂ h1 h2 h => hinj a₁ h1 a₂ h2 h) hcard y hy
    exact ⟨x, hx, hxy.symm⟩
  · intro x _; rfl
