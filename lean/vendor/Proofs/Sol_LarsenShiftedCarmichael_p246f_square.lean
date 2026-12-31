/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_square`, Prove2Me theorem c68fd0d5-b957-5ce5-9971-417979537133
  https://prove2.me/theorems/c68fd0d5-b957-5ce5-9971-417979537133
Submission 96bdc600-850d-4979-aeb8-58025cb90568 by vincentmele,
  submitted 2026-12-30 05:13 UTC, accepted 2026-12-30 05:14 UTC.
Statement by vincentmele, published 2026-12-30 04:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:14 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_square`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
/-! `τ` is a square unit modulo `∏_{q ∈ Q} q`. For each `q ∈ Q`, `x = bm mod q` has odd order `o = 2j+1`,
so `x ≠ 0` and `x = x^(o+1) = (x^(j+1))²`. From `mτ ≡ b` we get `x = m² τ mod q`, so `m, τ ≢ 0` and
`τ = (x^(j+1) m⁻¹)²` mod `q`. The squares modulo the distinct primes glue by the Chinese remainder
theorem (`ZMod.chineseRemainder`, induction on `Q`), and `τ` is coprime to each `q`, hence to `∏ Q`. -/

namespace P246fSquare

/-- Squares modulo coprime `m` and `n` glue to a square modulo `m n`. -/
private lemma isSquare_mul {m n : ℕ} (h : m.Coprime n) (t : ℕ) (h1 : IsSquare (t : ZMod m))
    (h2 : IsSquare (t : ZMod n)) : IsSquare (t : ZMod (m * n)) := by
  obtain ⟨r1, hr1⟩ := h1
  obtain ⟨r2, hr2⟩ := h2
  refine ⟨(ZMod.chineseRemainder h).symm (r1, r2), ?_⟩
  apply (ZMod.chineseRemainder h).injective
  rw [map_mul, RingEquiv.apply_symm_apply, map_natCast]
  ext
  · simp [hr1]
  · simp [hr2]

/-- A natural number that is a square modulo each prime of `Q` is a square modulo `∏ Q`. -/
private lemma sq_prod (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (t : ℕ)
    (h : ∀ q ∈ Q, IsSquare ((t : ℕ) : ZMod q)) : IsSquare ((t : ℕ) : ZMod (∏ q ∈ Q, q)) := by
  induction Q using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
    exact ⟨0, Subsingleton.elim _ _⟩
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : a.Prime := hQ a (Finset.mem_insert_self a s)
    have hcop : a.Coprime (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      refine (Nat.coprime_primes ha (hQ q (Finset.mem_insert_of_mem hq))).mpr ?_
      intro hEq
      exact has (hEq ▸ hq)
    exact isSquare_mul hcop t (h a (Finset.mem_insert_self a s))
      (ih (fun q hq => hQ q (Finset.mem_insert_of_mem hq))
        (fun q hq => h q (Finset.mem_insert_of_mem hq)))

/-- The local statement at one prime `q`. -/
private lemma local_sq (q : ℕ) (hq : q.Prime) (b : ℤ) (m τ : ℕ)
    (hodd : Odd (orderOf ((b * m : ℤ) : ZMod q)))
    (hmτ : (m : ℤ) * τ ≡ b [ZMOD (q : ℤ)]) :
    IsSquare ((τ : ℕ) : ZMod q) ∧ ¬ q ∣ τ := by
  have := Fact.mk hq
  have h1 : ((((m : ℤ) * τ : ℤ)) : ZMod q) = ((b : ℤ) : ZMod q) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmτ
  push_cast at h1
  have hx : ((b * m : ℤ) : ZMod q) = (m : ZMod q) ^ 2 * τ := by
    push_cast
    rw [← h1]
    ring
  generalize hxg : ((b * m : ℤ) : ZMod q) = x at hodd hx
  obtain ⟨j, hj⟩ := hodd
  have hpow : x ^ orderOf x = 1 := pow_orderOf_eq_one x
  rw [hj] at hpow
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  have hm0 : (m : ZMod q) ≠ 0 := by
    intro h0
    apply hx0
    rw [hx, h0]
    ring
  have hτ0 : (τ : ZMod q) ≠ 0 := by
    intro h0
    apply hx0
    rw [hx, h0]
    ring
  refine ⟨⟨x ^ (j + 1) * (m : ZMod q)⁻¹, ?_⟩, ?_⟩
  · have hsq : x ^ (j + 1) * x ^ (j + 1) = x := by
      rw [← pow_add, show j + 1 + (j + 1) = (2 * j + 1) + 1 by ring, pow_succ, hpow, one_mul]
    calc (τ : ZMod q)
        = (m : ZMod q) ^ 2 * τ * ((m : ZMod q)⁻¹ * (m : ZMod q)⁻¹) := by
          rw [show (m : ZMod q) ^ 2 * τ * ((m : ZMod q)⁻¹ * (m : ZMod q)⁻¹)
              = τ * (((m : ZMod q) * (m : ZMod q)⁻¹) * ((m : ZMod q) * (m : ZMod q)⁻¹)) by ring,
            mul_inv_cancel₀ hm0]
          ring
      _ = x * ((m : ZMod q)⁻¹ * (m : ZMod q)⁻¹) := by rw [hx]
      _ = (x ^ (j + 1) * x ^ (j + 1)) * ((m : ZMod q)⁻¹ * (m : ZMod q)⁻¹) := by rw [hsq]
      _ = x ^ (j + 1) * (m : ZMod q)⁻¹ * (x ^ (j + 1) * (m : ZMod q)⁻¹) := by ring
  · intro hdvd
    exact hτ0 ((ZMod.natCast_eq_zero_iff τ q).mpr hdvd)

end P246fSquare

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_square (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (b : ℤ) (m τ : ℕ)
    (hodd : ∀ q ∈ Q, Odd (orderOf ((b * m : ℤ) : ZMod q)))
    (hmτ : (m : ℤ) * τ ≡ b [ZMOD ((∏ q ∈ Q, q : ℕ) : ℤ)]) :
    IsSquare ((τ : ℕ) : ZMod (∏ q ∈ Q, q)) ∧ Nat.Coprime τ (∏ q ∈ Q, q) := by
  have hloc : ∀ q ∈ Q, IsSquare ((τ : ℕ) : ZMod q) ∧ ¬ q ∣ τ := by
    intro q hq
    apply P246fSquare.local_sq q (hQ q hq) b m τ (hodd q hq)
    apply Int.ModEq.of_dvd _ hmτ
    exact Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun q : ℕ => q) hq)
  constructor
  · exact P246fSquare.sq_prod Q hQ τ (fun q hq => (hloc q hq).1)
  · apply Nat.Coprime.prod_right
    intro q hq
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hQ q hq)).mpr (hloc q hq).2)
