/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246p_pairrem`, Prove2Me theorem 6229b30e-d8f8-5617-90a8-04d73439adeb
  https://prove2.me/theorems/6229b30e-d8f8-5617-90a8-04d73439adeb
Submission a9c9dd91-c4fc-4f3c-9322-37e97f24fc98 by vincentmele,
  submitted 2026-12-29 18:26 UTC, accepted 2026-12-29 18:27 UTC.
Statement by vincentmele, published 2026-12-29 18:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_pairrem`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

/-!
The remainder in the sieve for `x (h x + a)` with `x` in a residue class: for squarefree `d` whose prime
factors do not divide `2 h M`, the number of `x ∈ [K₁, K₂)` with `x ≡ r (mod M)` and `d ∣ x (h x + a)` is
`2^{ω(d)} (K₂ - K₁) / (M d)` up to an error of at most `2^{ω(d)}`.
-/

open Finset

namespace LarsenShiftedCarmichael.P246pRem

/-- Counting a predicate of period `Q` in an interval. -/
private theorem count_Ico_periodic (Φ : ℕ → Prop) [DecidablePred Φ] (Q : ℕ) (hQ : 0 < Q)
    (hp : Function.Periodic Φ Q) (K₁ K₂ : ℕ) (hK : K₁ ≤ K₂) :
    |(((Ico K₁ K₂).filter Φ).card : ℝ) - ((K₂ : ℝ) - K₁) / Q * (Q.count Φ)| ≤ Q.count Φ := by
  have hblocks : ∀ i : ℕ, ((Ico K₁ (K₁ + i * Q)).filter Φ).card = i * Q.count Φ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hsplit : Ico K₁ (K₁ + (i + 1) * Q) = Ico K₁ (K₁ + i * Q) ∪ Ico (K₁ + i * Q) (K₁ + i * Q + Q) := by
        rw [Ico_union_Ico_eq_Ico (by omega) (by nlinarith)]
        congr 1; ring
      rw [hsplit, filter_union, card_union_of_disjoint
        (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ih,
        Nat.filter_Ico_card_eq_of_periodic _ _ Φ hp]
      ring
  set L := K₂ - K₁ with hL
  set j := L / Q with hj
  set s := L % Q with hs
  have hLjs : L = j * Q + s := by rw [hj, hs]; exact (Nat.div_add_mod' L Q).symm
  have hsQ : s < Q := Nat.mod_lt _ hQ
  have hK₂ : K₂ = K₁ + j * Q + s := by omega
  have hsplit : Ico K₁ K₂ = Ico K₁ (K₁ + j * Q) ∪ Ico (K₁ + j * Q) K₂ :=
    (Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hdisj : Disjoint ((Ico K₁ (K₁ + j * Q)).filter Φ) ((Ico (K₁ + j * Q) K₂).filter Φ) :=
    disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)
  have hrest : ((Ico (K₁ + j * Q) K₂).filter Φ).card ≤ Q.count Φ := by
    rw [← Nat.filter_Ico_card_eq_of_periodic (K₁ + j * Q) Q Φ hp]
    apply card_le_card
    apply filter_subset_filter
    apply Ico_subset_Ico le_rfl
    omega
  have htot : ((Ico K₁ K₂).filter Φ).card = j * Q.count Φ + ((Ico (K₁ + j * Q) K₂).filter Φ).card := by
    rw [hsplit, filter_union, card_union_of_disjoint hdisj, hblocks]
  have hLr : ((K₂ : ℝ) - K₁) = (j : ℝ) * Q + s := by
    have : (K₂ : ℝ) = K₁ + j * Q + s := by rw [hK₂]; push_cast; ring
    linarith
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdiv : ((K₂ : ℝ) - K₁) / Q = j + (s : ℝ) / Q := by
    rw [hLr]; field_simp
  have hs1 : (s : ℝ) / Q < 1 := by rw [div_lt_one hQr]; exact_mod_cast hsQ
  have hs0 : 0 ≤ (s : ℝ) / Q := by positivity
  rw [htot, hdiv]
  have hc0 : (0 : ℝ) ≤ (Q.count Φ : ℝ) := by positivity
  generalize ((Ico (K₁ + j * Q) K₂).filter Φ).card = T at hrest ⊢
  generalize Q.count Φ = c at hrest hc0 ⊢
  push_cast
  have htc : (T : ℝ) ≤ c := by exact_mod_cast hrest
  have ht0 : (0 : ℝ) ≤ T := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- The Chinese remainder theorem for counts of periodic predicates. -/
private theorem count_mul_coprime (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n)
    (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (hP : Function.Periodic P m) (hR : Function.Periodic R n) :
    (m * n).count (fun x => P x ∧ R x) = m.count P * n.count R := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
    ← card_product]
  apply card_nbij' (fun x => (x % m, x % n)) (fun uv => (Nat.chineseRemainder co uv.1 uv.2 : ℕ))
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx
    simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_setOf_eq]
    refine ⟨⟨Nat.mod_lt _ hm, ?_⟩, ⟨Nat.mod_lt _ hn, ?_⟩⟩
    · rw [hP.map_mod_nat]; exact hx.2.1
    · rw [hR.map_mod_nat]; exact hx.2.2
  · intro uv huv
    simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_setOf_eq] at huv
    simp only [coe_filter, mem_range, Set.mem_setOf_eq]
    obtain ⟨⟨hu, hPu⟩, ⟨hv, hRv⟩⟩ := huv
    set k := Nat.chineseRemainder co uv.1 uv.2
    have hk := k.2
    refine ⟨Nat.chineseRemainder_lt_mul co _ _ hm.ne' hn.ne', ?_, ?_⟩
    · rw [← hP.map_mod_nat, hk.1, Nat.mod_eq_of_lt hu]; exact hPu
    · rw [← hR.map_mod_nat, hk.2, Nat.mod_eq_of_lt hv]; exact hRv
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx
    set k := Nat.chineseRemainder co (x % m) (x % n)
    have hk := k.2
    have h1 : (k : ℕ) ≡ x [MOD m] := hk.1.trans (Nat.mod_modEq x m)
    have h2 : (k : ℕ) ≡ x [MOD n] := hk.2.trans (Nat.mod_modEq x n)
    have h3 : (k : ℕ) ≡ x [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul co).1 ⟨h1, h2⟩
    have hklt := Nat.chineseRemainder_lt_mul co (x % m) (x % n) hm.ne' hn.ne'
    unfold Nat.ModEq at h3
    rw [Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hx.1] at h3
    exact h3
  · intro uv huv
    simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_setOf_eq] at huv
    obtain ⟨⟨hu, _⟩, ⟨hv, _⟩⟩ := huv
    have hk := (Nat.chineseRemainder co uv.1 uv.2).2
    simp only
    rw [hk.1, hk.2, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]

/-- The polynomial `x (h x + a)`. -/
private def fpoly (h : ℕ) (a : ℤ) (x : ℕ) : ℤ := (x : ℤ) * (h * x + a)

private theorem fpoly_periodic (h : ℕ) (a : ℤ) (m : ℕ) :
    Function.Periodic (fun x : ℕ => (m : ℤ) ∣ fpoly h a x) m := by
  intro x
  simp only [fpoly]
  have e : ((x + m : ℕ) : ℤ) * (h * ((x + m : ℕ) : ℤ) + a) =
      (x : ℤ) * (h * x + a) + m * (2 * h * x + h * m + a) := by push_cast; ring
  rw [e]
  exact propext (dvd_add_left (dvd_mul_right _ _))

/-- Exactly two roots modulo a prime `q ∤ h`. -/
private theorem count_prime (q h : ℕ) (a : ℤ) (hq : q.Prime) (hqh : ¬ q ∣ h) (ha : a = 1 ∨ a = -1) :
    q.count (fun x => (q : ℤ) ∣ fpoly h a x) = 2 := by
  haveI := Fact.mk hq
  have hh : (h : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hqh
  have ha0 : (a : ZMod q) ≠ 0 := by
    rcases ha with rfl | rfl
    · simp
    · simp
  set y : ZMod q := -(a : ZMod q) / (h : ZMod q) with hy
  set x₀ := y.val with hx₀
  have hx₀q : x₀ < q := ZMod.val_lt y
  have hy0 : y ≠ 0 := by
    rw [hy]; exact div_ne_zero (neg_ne_zero.2 ha0) hh
  have hx₀0 : x₀ ≠ 0 := by
    rw [hx₀]; intro h0; exact hy0 ((ZMod.val_eq_zero y).1 h0)
  have key : ∀ x : ℕ, x < q → ((q : ℤ) ∣ fpoly h a x ↔ x = 0 ∨ x = x₀) := by
    intro x hx
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, fpoly]
    push_cast
    rw [mul_eq_zero]
    have e1 : ((x : ZMod q) = 0 ↔ x = 0) := by
      rw [ZMod.natCast_eq_zero_iff]
      constructor
      · intro hd; exact Nat.eq_zero_of_dvd_of_lt hd hx
      · rintro rfl; exact dvd_zero _
    have e2 : ((h : ZMod q) * x + a = 0 ↔ x = x₀) := by
      constructor
      · intro hz
        have : (x : ZMod q) = y := by
          rw [hy]; field_simp; linear_combination hz
        have := congrArg ZMod.val this
        rw [ZMod.val_cast_of_lt hx] at this
        exact this
      · rintro rfl
        rw [hx₀, ZMod.natCast_zmod_val, hy]
        field_simp
        ring
    rw [e1, e2]
  rw [Nat.count_eq_card_filter_range]
  have : (range q).filter (fun x => (q : ℤ) ∣ fpoly h a x) = {0, x₀} := by
    ext x
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, hd⟩; exact (key x hx).1 hd
    · intro hx
      have hxq : x < q := by rcases hx with rfl | rfl; exact hq.pos; exact hx₀q
      exact ⟨hxq, (key x hxq).2 hx⟩
  rw [this, card_pair (Ne.symm hx₀0)]

/-- `ρ(∏ q) = 2^{#s}` for a finite set of primes not dividing `h`. -/
private theorem count_prod (h : ℕ) (a : ℤ) (ha : a = 1 ∨ a = -1) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ ¬ q ∣ h) :
    (∏ q ∈ s, q).count (fun x => ((∏ q ∈ s, q : ℕ) : ℤ) ∣ fpoly h a x) = 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.count_one]
  | insert q s hqs ih =>
    have hq := (hs q (mem_insert_self q s)).1
    have hs' : ∀ p ∈ s, p.Prime ∧ ¬ p ∣ h := fun p hp => hs p (mem_insert_of_mem hp)
    have hpos : 0 < ∏ p ∈ s, p := prod_pos (fun p hp => (hs' p hp).1.pos)
    have co : Nat.Coprime q (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      rw [Nat.coprime_primes hq (hs' p hp).1]
      rintro rfl; exact hqs hp
    rw [prod_insert hqs, card_insert_of_notMem hqs, pow_succ, mul_comm (2 ^ s.card) 2]
    have hiff : ∀ x : ℕ, (((q * ∏ p ∈ s, p : ℕ) : ℤ) ∣ fpoly h a x) ↔
        ((q : ℤ) ∣ fpoly h a x ∧ ((∏ p ∈ s, p : ℕ) : ℤ) ∣ fpoly h a x) := by
      intro x
      push_cast
      constructor
      · intro hd
        exact ⟨(dvd_mul_right _ _).trans hd, (dvd_mul_left _ _).trans hd⟩
      · rintro ⟨h1, h2⟩
        have cz : IsCoprime (q : ℤ) ((∏ p ∈ s, p : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 co
        push_cast at cz
        exact cz.mul_dvd h1 h2
    have hcount := count_mul_coprime q (∏ p ∈ s, p) hq.pos hpos co
      (fun x => (q : ℤ) ∣ fpoly h a x) (fun x => ((∏ p ∈ s, p : ℕ) : ℤ) ∣ fpoly h a x)
      (fpoly_periodic h a q) (fpoly_periodic h a _)
    rw [count_prime q h a hq (hs q (mem_insert_self q s)).2 ha, ih hs'] at hcount
    rw [← hcount]
    congr 1
    funext x
    exact propext (hiff x)

private theorem count_class (M : ℕ) (hM : 0 < M) (r : ℤ) :
    M.count (fun x : ℕ => (x : ℤ) ≡ r [ZMOD M]) = 1 := by
  rw [Nat.count_eq_card_filter_range, card_eq_one]
  refine ⟨(r % M).toNat, ?_⟩
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ r % M := Int.emod_nonneg _ hM'.ne'
  have h1 : r % M < M := Int.emod_lt_of_pos _ hM'
  ext x
  simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨hx, hc⟩
    have : (x : ℤ) % M = r % M := hc
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx)] at this
    omega
  · rintro rfl
    refine ⟨by omega, ?_⟩
    show ((r % M).toNat : ℤ) % M = r % M
    rw [Int.toNat_of_nonneg h0, Int.emod_emod_of_dvd _ dvd_rfl]

end LarsenShiftedCarmichael.P246pRem

open LarsenShiftedCarmichael.P246pRem

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_pairrem (h M : ℕ) (a r : ℤ) (K₁ K₂ d : ℕ) (hh : 0 < h) (hM : 0 < M)
    (ha : a = 1 ∨ a = -1) (hK : K₁ ≤ K₂) (hd : Squarefree d)
    (hdq : ∀ q ∈ d.primeFactors, ¬ q ∣ 2 * h * M) :
    |(({x : ℕ | K₁ ≤ x ∧ x < K₂ ∧ (x : ℤ) ≡ r [ZMOD M] ∧ (d : ℤ) ∣ (x : ℤ) * (h * x + a)}.ncard : ℕ) : ℝ) -
        2 ^ d.primeFactors.card * (((K₂ : ℝ) - K₁) / (M * d))| ≤ 2 ^ d.primeFactors.card := by
  classical
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hprod : ∏ q ∈ d.primeFactors, q = d := Nat.prod_primeFactors_of_squarefree hd
  have hs : ∀ q ∈ d.primeFactors, q.Prime ∧ ¬ q ∣ h := by
    intro q hq
    refine ⟨Nat.prime_of_mem_primeFactors hq, fun hqh => hdq q hq ?_⟩
    exact hqh.trans (by
      rw [mul_comm 2 h, mul_assoc]; exact dvd_mul_right _ _)
  have co : Nat.Coprime M d := by
    rw [Nat.coprime_comm]
    apply Nat.coprime_of_dvd
    intro k hk hkd hkM
    exact hdq k (Nat.mem_primeFactors.2 ⟨hk, hkd, hd.ne_zero⟩) (hkM.trans (dvd_mul_left _ _))
  have hρ := count_prod h a ha d.primeFactors hs
  rw [hprod] at hρ
  have hPclass : Function.Periodic (fun x : ℕ => (x : ℤ) ≡ r [ZMOD M]) M := by
    intro x
    show (((x + M : ℕ) : ℤ) ≡ r [ZMOD M]) = ((x : ℤ) ≡ r [ZMOD M])
    push_cast
    exact propext ⟨fun h => (Int.add_modEq_right).symm.trans h, fun h => Int.add_modEq_right.trans h⟩
  have hcnt := count_mul_coprime M d hM hd0 co (fun x : ℕ => (x : ℤ) ≡ r [ZMOD M])
    (fun x => (d : ℤ) ∣ fpoly h a x) hPclass (fpoly_periodic h a d)
  have hper : Function.Periodic
      (fun x : ℕ => (x : ℤ) ≡ r [ZMOD M] ∧ (d : ℤ) ∣ fpoly h a x) (M * d) := by
    intro x
    have h1 := (hPclass.nat_mul d) x
    have h2 := ((fpoly_periodic h a d).nat_mul M) x
    simp only [Nat.cast_id] at h1 h2 ⊢
    rw [show M * d = d * M by ring, h1, show d * M = M * d by ring, h2]
  have hcount : (M * d).count
      (fun x : ℕ => (x : ℤ) ≡ r [ZMOD M] ∧ (d : ℤ) ∣ fpoly h a x) = 2 ^ d.primeFactors.card := by
    rw [hcnt, count_class M hM r, hρ, one_mul]
  have hI := count_Ico_periodic _ (M * d) (Nat.mul_pos hM hd0) hper K₁ K₂ hK
  rw [hcount] at hI
  have hset : {x : ℕ | K₁ ≤ x ∧ x < K₂ ∧ (x : ℤ) ≡ r [ZMOD M] ∧ (d : ℤ) ∣ (x : ℤ) * (h * x + a)} =
      ↑((Ico K₁ K₂).filter (fun x : ℕ => (x : ℤ) ≡ r [ZMOD M] ∧ (d : ℤ) ∣ fpoly h a x)) := by
    ext x
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq]
    simp only [fpoly]
    tauto
  rw [hset, Set.ncard_coe_finset]
  push_cast at hI ⊢
  convert hI using 3
  ring
