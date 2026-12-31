/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_step4`, Prove2Me theorem 3148ae6c-5a27-56ed-8359-9f44732a326a
  https://prove2.me/theorems/3148ae6c-5a27-56ed-8359-9f44732a326a
Submission c68f576c-f853-4468-8297-0d4db87a0c8c by vincentmele,
  submitted 2026-12-30 01:05 UTC, accepted 2026-12-30 01:06 UTC.
Statement by vincentmele, published 2026-12-30 00:51 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:06 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_step4`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# Step 4 of the proof of Proposition 7.6: from far sets at net points to (7^V)

A non-principal `χ` modulo `∏_{q∈S} q` is induced by its primitive character `χ₁` modulo the conductor
`c = ∏_{q ∈ T} q`, `∅ ≠ T ⊆ S`, and `χ(q) = χ₁(q)` for `q ∤ ∏ S`. For real `β` take the net point `k/N` with
`‖β - k/N‖ ≤ 1/N`; on the far set of `(T, χ₁, k)`, `‖β_q - β‖ ≥ η - 1/N ≥ η/2`.
-/

namespace LarsenShiftedCarmichael

open Finset

private theorem dni_add (u v : ℝ) : distNearestInt (u + v) ≤ distNearestInt u + distNearestInt v := by
  simp only [distNearestInt]
  calc |u + v - (round (u + v) : ℝ)| ≤ |u + v - ((round u + round v : ℤ) : ℝ)| := round_le _ _
    _ = |(u - round u) + (v - round v)| := by push_cast; ring_nf
    _ ≤ |u - round u| + |v - round v| := abs_add_le _ _

private theorem dni_le_abs (u : ℝ) : distNearestInt u ≤ |u| := by
  simp only [distNearestInt]
  have := round_le u 0
  simpa using this

private theorem dni_add_int (u : ℝ) (m : ℤ) : distNearestInt (u + m) = distNearestInt u := by
  simp only [distNearestInt, round_add_intCast]
  push_cast; ring_nf

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_step4 (Q₁ Q₂ : Finset ℕ) (hQ : ∀ q ∈ Q₁ ∪ Q₂, q.Prime) (hdisj : Disjoint Q₁ Q₂)
    (R V₀ : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (H : ∀ T ⊆ Q₁, T.Nonempty → (T.card : ℝ) ≤ R → ∀ (d : ℕ), d = ∏ q ∈ T, q →
      ∀ χ₁ : DirichletCharacter ℂ d, χ₁.IsPrimitive → ∀ k : ℕ, k < N → ∃ η : ℝ, 2 / N ≤ η ∧
        V₀ ≤ η ^ 2 * ((Q₂.filter fun q : ℕ =>
          η ≤ distNearestInt (Complex.arg (χ₁ (q : ZMod d)) / (2 * Real.pi) - k / N)).card : ℝ)) :
    ∀ S ⊆ Q₁, (S.card : ℝ) ≤ R → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
      V₀ / 4 ≤ ∑ q ∈ Q₂, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) / (2 * Real.pi) - β) ^ 2 := by
  classical
  intro S hS hSR χ hχ β
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => hQ q (Finset.mem_union_left _ (hS hq))
  have hn0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => (hSp q hq).ne_zero
  haveI : NeZero (∏ q ∈ S, q) := ⟨hn0⟩
  set c := χ.conductor with hc
  have hcdvd : c ∣ ∏ q ∈ S, q := χ.conductor_dvd_level
  have hc1 : c ≠ 1 := fun h => hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).2 h)
  have hc0 : c ≠ 0 := DirichletCharacter.conductor_ne_zero χ
  have hsqS : Squarefree (∏ q ∈ S, q) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (f := id) ?_ (fun q hq => (hSp q hq).squarefree)
    intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hSp a ha) (hSp b hb)).2 hab)
  have hsqc : Squarefree c := hsqS.squarefree_of_dvd hcdvd
  set T := c.primeFactors with hT
  have hcT : c = ∏ q ∈ T, q := (Nat.prod_primeFactors_of_squarefree hsqc).symm
  have hTS : T ⊆ S := by
    rw [hT, ← Nat.primeFactors_prod hSp]
    exact Nat.primeFactors_mono hcdvd hn0
  have hTne : T.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
  have hTR : (T.card : ℝ) ≤ R := le_trans (by exact_mod_cast Finset.card_le_card hTS) hSR
  set χ₁ := χ.primitiveCharacter with hχ₁
  -- the net point
  set fb := β - ⌊β⌋ with hfb
  have hfb0 : 0 ≤ fb := by rw [hfb]; linarith [Int.floor_le β]
  have hfb1 : fb < 1 := by rw [hfb]; linarith [Int.lt_floor_add_one β]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set k := ⌊fb * N⌋₊ with hk
  have hkN : k < N := by
    have : fb * N < N := by nlinarith
    exact (Nat.floor_lt (by positivity)).2 this
  have hk1 : (k : ℝ) ≤ fb * N := Nat.floor_le (by positivity)
  have hk2 : fb * N < k + 1 := Nat.lt_floor_add_one _
  obtain ⟨η, hη, hV⟩ := H T (hTS.trans hS) hTne hTR c hcT χ₁
    (DirichletCharacter.primitiveCharacter_isPrimitive χ) k hkN
  have hnet : distNearestInt (β - k / N) ≤ 1 / N := by
    have e : β - k / N = (fb - k / N) + ((⌊β⌋ : ℤ) : ℝ) := by rw [hfb]; ring
    rw [e, dni_add_int]
    refine le_trans (dni_le_abs _) ?_
    have h1 : (k : ℝ) / N ≤ fb := by rw [div_le_iff₀ hNr]; linarith
    have h2 : fb < ((k : ℝ) + 1) / N := by rw [lt_div_iff₀ hNr]; linarith
    have e : ((k : ℝ) + 1) / N = k / N + 1 / N := by ring
    have h3 : (0 : ℝ) ≤ 1 / N := by positivity
    rw [abs_le]
    constructor <;> linarith
  -- χ and χ₁ agree on Q₂
  have hagree : ∀ q ∈ Q₂, χ (q : ZMod (∏ q ∈ S, q)) = χ₁ (q : ZMod c) := by
    intro q hq
    have hcop : Nat.Coprime q (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      refine (Nat.coprime_primes (hQ q (Finset.mem_union_right _ hq)) (hSp r hr)).2 ?_
      rintro rfl
      exact Finset.disjoint_left.1 hdisj (hS hr) hq
    have hic : IsCoprime (q : ℤ) ((∏ q ∈ S, q : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
    have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ hcdvd hic
    rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
    simpa using h
  -- the far set
  set F := Q₂.filter fun q : ℕ =>
    η ≤ distNearestInt (Complex.arg (χ₁ (q : ZMod c)) / (2 * Real.pi) - k / N) with hF
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hfar : ∀ q ∈ F, η / 2 ≤
      distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) / (2 * Real.pi) - β) := by
    intro q hq
    obtain ⟨hq2, hqη⟩ := Finset.mem_filter.1 hq
    rw [hagree q hq2]
    have htri := dni_add (Complex.arg (χ₁ (q : ZMod c)) / (2 * Real.pi) - β) (β - k / N)
    rw [show Complex.arg (χ₁ (q : ZMod c)) / (2 * Real.pi) - β + (β - k / N) =
      Complex.arg (χ₁ (q : ZMod c)) / (2 * Real.pi) - k / N by ring] at htri
    have : 1 / (N : ℝ) ≤ η / 2 := by
      rw [div_le_iff₀ hNr] at hη; rw [div_le_div_iff₀ hNr (by norm_num)]; linarith
    linarith
  calc V₀ / 4 ≤ η ^ 2 * (F.card : ℝ) / 4 := by linarith
    _ = ∑ q ∈ F, (η / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ q ∈ F, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) / (2 * Real.pi) - β) ^ 2 :=
        Finset.sum_le_sum fun q hq => pow_le_pow_left₀ (by positivity) (hfar q hq) 2
    _ ≤ ∑ q ∈ Q₂, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) / (2 * Real.pi) - β) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
