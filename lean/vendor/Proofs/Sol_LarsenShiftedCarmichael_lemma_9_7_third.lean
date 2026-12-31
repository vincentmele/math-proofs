/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_9_7_third`, Prove2Me theorem 131d9c2c-a897-5170-a9ce-582a8a2c710d
  https://prove2.me/theorems/131d9c2c-a897-5170-a9ce-582a8a2c710d
Submission 7d840512-f603-451a-90c9-65df8d8eb052 by vincentmele,
  submitted 2026-12-29 18:48 UTC, accepted 2026-12-29 18:49 UTC.
Statement by vincentmele, published 2026-12-29 18:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:49 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_7_third`;
  22 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace P257E1

open LarsenShiftedCarmichael

private theorem zmod_inv_self (G : ℕ) (hG : G ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) (g s : ℤ)
    (h : g * s ≡ 1 [ZMOD G]) : g ≡ s [ZMOD G] := by
  have key : ∀ x y : ZMod G, x * y = 1 → x = y := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hG
    rcases hG with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h1 : ((g * s : ℤ) : ZMod G) = ((1 : ℤ) : ZMod G) := (ZMod.intCast_eq_intCast_iff _ _ _).2 h
  push_cast at h1
  exact (ZMod.intCast_eq_intCast_iff _ _ _).1 (key _ _ h1)

private theorem fin12_1 (d₂ : ℕ)
    (hd₂ : d₂ ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) (s g : ℤ) (hg : g % 2 = 1)
    (h3 : 3 ∣ d₂ → g % 3 ≠ 0) (hc : g ≡ s [ZMOD (Nat.gcd 1 d₂ : ℕ)])
    (h1 : (1 ≡ s [ZMOD 1]) ∨ (11 ≡ s [ZMOD 1]))
    (h2 : (g ≡ 1 [ZMOD d₂]) ∨ (11 * g ≡ 1 [ZMOD d₂]))
    (hno : ¬ (1 ≡ s [ZMOD 1] ∧ g ≡ 1 [ZMOD d₂]) ∧ ¬ (11 ≡ s [ZMOD 1] ∧ 11 * g ≡ 1 [ZMOD d₂])) :
    (4 ∣ 1 ∧ ¬ 3 ∣ 1 ∧ 3 ∣ d₂ ∧ ¬ 4 ∣ d₂ ∧ ∀ s' w : ℤ, 7 * s' ≡ s [ZMOD 1] →
        w ≡ 7 * g [ZMOD 6] →
        ((1 ≡ s' [ZMOD 1] ∧ 1 * w ≡ 1 [ZMOD 6]) ∨ (11 ≡ s' [ZMOD 1] ∧ 11 * w ≡ 1 [ZMOD 6]))) ∨
    (3 ∣ 1 ∧ ¬ 4 ∣ 1 ∧ 4 ∣ d₂ ∧ ¬ 3 ∣ d₂ ∧ ∀ s' w : ℤ, 5 * s' ≡ s [ZMOD 1] →
        w ≡ 5 * g [ZMOD 4] →
        ((1 ≡ s' [ZMOD 1] ∧ 1 * w ≡ 1 [ZMOD 4]) ∨ (11 ≡ s' [ZMOD 1] ∧ 11 * w ≡ 1 [ZMOD 4]))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd₂
  rcases hd₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Int.ModEq, Nat.cast_ofNat, Nat.cast_one, Nat.reduceGcd] at * <;> first
    | (left; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro s' w h5 h6; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
    | (right; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro s' w h5 h6; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
    | (exfalso; omega)

private theorem fin12_2 (d₂ : ℕ)
    (hd₂ : d₂ ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) (s g : ℤ) (hg : g % 2 = 1)
    (h3 : 3 ∣ d₂ → g % 3 ≠ 0) (hc : g ≡ s [ZMOD (Nat.gcd 2 d₂ : ℕ)])
    (h1 : (1 ≡ s [ZMOD 2]) ∨ (11 ≡ s [ZMOD 2]))
    (h2 : (g ≡ 1 [ZMOD d₂]) ∨ (11 * g ≡ 1 [ZMOD d₂]))
    (hno : ¬ (1 ≡ s [ZMOD 2] ∧ g ≡ 1 [ZMOD d₂]) ∧ ¬ (11 ≡ s [ZMOD 2] ∧ 11 * g ≡ 1 [ZMOD d₂])) :
    (4 ∣ 2 ∧ ¬ 3 ∣ 2 ∧ 3 ∣ d₂ ∧ ¬ 4 ∣ d₂ ∧ ∀ s' w : ℤ, 7 * s' ≡ s [ZMOD 2] →
        w ≡ 7 * g [ZMOD 6] →
        ((1 ≡ s' [ZMOD 2] ∧ 1 * w ≡ 1 [ZMOD 6]) ∨ (11 ≡ s' [ZMOD 2] ∧ 11 * w ≡ 1 [ZMOD 6]))) ∨
    (3 ∣ 2 ∧ ¬ 4 ∣ 2 ∧ 4 ∣ d₂ ∧ ¬ 3 ∣ d₂ ∧ ∀ s' w : ℤ, 5 * s' ≡ s [ZMOD 2] →
        w ≡ 5 * g [ZMOD 4] →
        ((1 ≡ s' [ZMOD 2] ∧ 1 * w ≡ 1 [ZMOD 4]) ∨ (11 ≡ s' [ZMOD 2] ∧ 11 * w ≡ 1 [ZMOD 4]))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd₂
  rcases hd₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Int.ModEq, Nat.cast_ofNat, Nat.cast_one, Nat.reduceGcd] at * <;> first
    | (left; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro s' w h5 h6; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
    | (right; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro s' w h5 h6; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
    | (exfalso; omega)

private theorem fin12_3 (d₂ : ℕ)
    (hd₂ : d₂ ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) (s g : ℤ) (hg : g % 2 = 1)
    (h3 : 3 ∣ d₂ → g % 3 ≠ 0) (hc : g ≡ s [ZMOD (Nat.gcd 3 d₂ : ℕ)])
    (h1 : (1 ≡ s [ZMOD 3]) ∨ (11 ≡ s [ZMOD 3]))
    (h2 : (g ≡ 1 [ZMOD d₂]) ∨ (11 * g ≡ 1 [ZMOD d₂]))
    (hno : ¬ (1 ≡ s [ZMOD 3] ∧ g ≡ 1 [ZMOD d₂]) ∧ ¬ (11 ≡ s [ZMOD 3] ∧ 11 * g ≡ 1 [ZMOD d₂])) :
    (4 ∣ 3 ∧ ¬ 3 ∣ 3 ∧ 3 ∣ d₂ ∧ ¬ 4 ∣ d₂ ∧ ∀ s' w : ℤ, 7 * s' ≡ s [ZMOD 3] →
        w ≡ 7 * g [ZMOD 6] →
        ((1 ≡ s' [ZMOD 3] ∧ 1 * w ≡ 1 [ZMOD 6]) ∨ (11 ≡ s' [ZMOD 3] ∧ 11 * w ≡ 1 [ZMOD 6]))) ∨
    (3 ∣ 3 ∧ ¬ 4 ∣ 3 ∧ 4 ∣ d₂ ∧ ¬ 3 ∣ d₂ ∧ ∀ s' w : ℤ, 5 * s' ≡ s [ZMOD 3] →
        w ≡ 5 * g [ZMOD 4] →
        ((1 ≡ s' [ZMOD 3] ∧ 1 * w ≡ 1 [ZMOD 4]) ∨ (11 ≡ s' [ZMOD 3] ∧ 11 * w ≡ 1 [ZMOD 4]))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd₂
  rcases hd₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Int.ModEq, Nat.cast_ofNat, Nat.cast_one, Nat.reduceGcd] at * <;> first
    | (left; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro s' w h5 h6; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
    | (right; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro s' w h5 h6; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
    | (exfalso; omega)

private theorem fin12_4 (d₂ : ℕ)
    (hd₂ : d₂ ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) (s g : ℤ) (hg : g % 2 = 1)
    (h3 : 3 ∣ d₂ → g % 3 ≠ 0) (hc : g ≡ s [ZMOD (Nat.gcd 4 d₂ : ℕ)])
    (h1 : (1 ≡ s [ZMOD 4]) ∨ (11 ≡ s [ZMOD 4]))
    (h2 : (g ≡ 1 [ZMOD d₂]) ∨ (11 * g ≡ 1 [ZMOD d₂]))
    (hno : ¬ (1 ≡ s [ZMOD 4] ∧ g ≡ 1 [ZMOD d₂]) ∧ ¬ (11 ≡ s [ZMOD 4] ∧ 11 * g ≡ 1 [ZMOD d₂])) :
    (4 ∣ 4 ∧ ¬ 3 ∣ 4 ∧ 3 ∣ d₂ ∧ ¬ 4 ∣ d₂ ∧ ∀ s' w : ℤ, 7 * s' ≡ s [ZMOD 4] →
        w ≡ 7 * g [ZMOD 6] →
        ((1 ≡ s' [ZMOD 4] ∧ 1 * w ≡ 1 [ZMOD 6]) ∨ (11 ≡ s' [ZMOD 4] ∧ 11 * w ≡ 1 [ZMOD 6]))) ∨
    (3 ∣ 4 ∧ ¬ 4 ∣ 4 ∧ 4 ∣ d₂ ∧ ¬ 3 ∣ d₂ ∧ ∀ s' w : ℤ, 5 * s' ≡ s [ZMOD 4] →
        w ≡ 5 * g [ZMOD 4] →
        ((1 ≡ s' [ZMOD 4] ∧ 1 * w ≡ 1 [ZMOD 4]) ∨ (11 ≡ s' [ZMOD 4] ∧ 11 * w ≡ 1 [ZMOD 4]))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd₂
  rcases hd₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Int.ModEq, Nat.cast_ofNat, Nat.cast_one, Nat.reduceGcd] at * <;> first
    | (left; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro s' w h5 h6; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
    | (right; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro s' w h5 h6; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
    | (exfalso; omega)

private theorem fin12_6 (d₂ : ℕ)
    (hd₂ : d₂ ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) (s g : ℤ) (hg : g % 2 = 1)
    (h3 : 3 ∣ d₂ → g % 3 ≠ 0) (hc : g ≡ s [ZMOD (Nat.gcd 6 d₂ : ℕ)])
    (h1 : (1 ≡ s [ZMOD 6]) ∨ (11 ≡ s [ZMOD 6]))
    (h2 : (g ≡ 1 [ZMOD d₂]) ∨ (11 * g ≡ 1 [ZMOD d₂]))
    (hno : ¬ (1 ≡ s [ZMOD 6] ∧ g ≡ 1 [ZMOD d₂]) ∧ ¬ (11 ≡ s [ZMOD 6] ∧ 11 * g ≡ 1 [ZMOD d₂])) :
    (4 ∣ 6 ∧ ¬ 3 ∣ 6 ∧ 3 ∣ d₂ ∧ ¬ 4 ∣ d₂ ∧ ∀ s' w : ℤ, 7 * s' ≡ s [ZMOD 6] →
        w ≡ 7 * g [ZMOD 6] →
        ((1 ≡ s' [ZMOD 6] ∧ 1 * w ≡ 1 [ZMOD 6]) ∨ (11 ≡ s' [ZMOD 6] ∧ 11 * w ≡ 1 [ZMOD 6]))) ∨
    (3 ∣ 6 ∧ ¬ 4 ∣ 6 ∧ 4 ∣ d₂ ∧ ¬ 3 ∣ d₂ ∧ ∀ s' w : ℤ, 5 * s' ≡ s [ZMOD 6] →
        w ≡ 5 * g [ZMOD 4] →
        ((1 ≡ s' [ZMOD 6] ∧ 1 * w ≡ 1 [ZMOD 4]) ∨ (11 ≡ s' [ZMOD 6] ∧ 11 * w ≡ 1 [ZMOD 4]))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd₂
  rcases hd₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Int.ModEq, Nat.cast_ofNat, Nat.cast_one, Nat.reduceGcd] at * <;> first
    | (left; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro s' w h5 h6; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
    | (right; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro s' w h5 h6; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
    | (exfalso; omega)

private theorem fin12_12 (d₂ : ℕ)
    (hd₂ : d₂ ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) (s g : ℤ) (hg : g % 2 = 1)
    (h3 : 3 ∣ d₂ → g % 3 ≠ 0) (hc : g ≡ s [ZMOD (Nat.gcd 12 d₂ : ℕ)])
    (h1 : (1 ≡ s [ZMOD 12]) ∨ (11 ≡ s [ZMOD 12]))
    (h2 : (g ≡ 1 [ZMOD d₂]) ∨ (11 * g ≡ 1 [ZMOD d₂]))
    (hno : ¬ (1 ≡ s [ZMOD 12] ∧ g ≡ 1 [ZMOD d₂]) ∧ ¬ (11 ≡ s [ZMOD 12] ∧ 11 * g ≡ 1 [ZMOD d₂])) :
    (4 ∣ 12 ∧ ¬ 3 ∣ 12 ∧ 3 ∣ d₂ ∧ ¬ 4 ∣ d₂ ∧ ∀ s' w : ℤ, 7 * s' ≡ s [ZMOD 12] →
        w ≡ 7 * g [ZMOD 6] →
        ((1 ≡ s' [ZMOD 12] ∧ 1 * w ≡ 1 [ZMOD 6]) ∨ (11 ≡ s' [ZMOD 12] ∧ 11 * w ≡ 1 [ZMOD 6]))) ∨
    (3 ∣ 12 ∧ ¬ 4 ∣ 12 ∧ 4 ∣ d₂ ∧ ¬ 3 ∣ d₂ ∧ ∀ s' w : ℤ, 5 * s' ≡ s [ZMOD 12] →
        w ≡ 5 * g [ZMOD 4] →
        ((1 ≡ s' [ZMOD 12] ∧ 1 * w ≡ 1 [ZMOD 4]) ∨ (11 ≡ s' [ZMOD 12] ∧ 11 * w ≡ 1 [ZMOD 4]))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd₂
  rcases hd₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Int.ModEq, Nat.cast_ofNat, Nat.cast_one, Nat.reduceGcd] at * <;> first
    | (left; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro s' w h5 h6; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
    | (right; refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro s' w h5 h6; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)
    | (exfalso; omega)

/-- The finite check behind Lemma 9.7: everything modulo `12`. -/
private theorem fin12 (d₁ d₂ : ℕ) (hd₁ : d₁ ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ))
    (hd₂ : d₂ ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) (s g : ℤ) (hg : g % 2 = 1)
    (h3 : 3 ∣ d₂ → g % 3 ≠ 0) (hc : g ≡ s [ZMOD (Nat.gcd d₁ d₂ : ℕ)])
    (h1 : (1 ≡ s [ZMOD d₁]) ∨ (11 ≡ s [ZMOD d₁]))
    (h2 : (g ≡ 1 [ZMOD d₂]) ∨ (11 * g ≡ 1 [ZMOD d₂]))
    (hno : ¬ (1 ≡ s [ZMOD d₁] ∧ g ≡ 1 [ZMOD d₂]) ∧ ¬ (11 ≡ s [ZMOD d₁] ∧ 11 * g ≡ 1 [ZMOD d₂])) :
    (4 ∣ d₁ ∧ ¬ 3 ∣ d₁ ∧ 3 ∣ d₂ ∧ ¬ 4 ∣ d₂ ∧ ∀ s' w : ℤ, 7 * s' ≡ s [ZMOD d₁] →
        w ≡ 7 * g [ZMOD 6] →
        ((1 ≡ s' [ZMOD d₁] ∧ 1 * w ≡ 1 [ZMOD 6]) ∨ (11 ≡ s' [ZMOD d₁] ∧ 11 * w ≡ 1 [ZMOD 6]))) ∨
    (3 ∣ d₁ ∧ ¬ 4 ∣ d₁ ∧ 4 ∣ d₂ ∧ ¬ 3 ∣ d₂ ∧ ∀ s' w : ℤ, 5 * s' ≡ s [ZMOD d₁] →
        w ≡ 5 * g [ZMOD 4] →
        ((1 ≡ s' [ZMOD d₁] ∧ 1 * w ≡ 1 [ZMOD 4]) ∨ (11 ≡ s' [ZMOD d₁] ∧ 11 * w ≡ 1 [ZMOD 4]))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁
  rcases hd₁ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fin12_1 d₂ hd₂ s g hg h3 hc h1 h2 hno
  · exact fin12_2 d₂ hd₂ s g hg h3 hc h1 h2 hno
  · exact fin12_3 d₂ hd₂ s g hg h3 hc h1 h2 hno
  · exact fin12_4 d₂ hd₂ s g hg h3 hc h1 h2 hno
  · exact fin12_6 d₂ hd₂ s g hg h3 hc h1 h2 hno
  · exact fin12_12 d₂ hd₂ s g hg h3 hc h1 h2 hno


private theorem carLam_eq (n : ℕ) (hn : n ≠ 0) : carLam n = ArithmeticFunction.carmichael n :=
  (ArithmeticFunction.carmichael_eq_exponent hn).symm

private theorem carLam_dvd_totient (n : ℕ) (hn : n ≠ 0) : carLam n ∣ Nat.totient n := by
  rw [carLam_eq n hn]; exact ArithmeticFunction.carmichael_dvd_totient n

private theorem carLam_pos (n : ℕ) (hn : n ≠ 0) : 0 < carLam n :=
  Nat.pos_of_dvd_of_pos (carLam_dvd_totient n hn) (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn))

private theorem carLam_mul_prime (p g : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hg : g ≠ 0)
    (hpg : Nat.Coprime p g) : carLam (p * g) = Nat.lcm (p - 1) (carLam g) := by
  rw [carLam_eq _ (mul_ne_zero hp.ne_zero hg), ArithmeticFunction.carmichael_mul hpg, carLam_eq g hg]
  have := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp hp2
  simp only [pow_one, Nat.totient_prime hp] at this
  rw [this]

private theorem gcd_lcm_distrib (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  have h1 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have h2 : Nat.gcd a c ≠ 0 := Nat.gcd_ne_zero_right hc
  have h3 : Nat.gcd b c ≠ 0 := Nat.gcd_ne_zero_right hc
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_right hc) (Nat.lcm_ne_zero h2 h3)
  intro p
  rw [Nat.factorization_gcd h1 hc, Nat.factorization_lcm ha hb, Nat.factorization_lcm h2 h3,
    Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega

private theorem gcd_dvd_two (G : ℕ) (hG : G ≠ 0) (h4 : ¬ 4 ∣ G) (hodd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ G → ℓ = 2) :
    G ∣ 2 := by
  have hG2 := Nat.eq_prime_pow_of_unique_prime_dvd hG (p := 2) (fun {d} hd hdG => hodd d hd hdG)
  generalize G.primeFactorsList.length = k at hG2
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k
    · rw [hG2]; simp
    · rw [hG2]; simp
  · exfalso; apply h4
    rw [hG2]
    exact (pow_dvd_pow 2 h : 2 ^ 2 ∣ 2 ^ k)

/-- Dirichlet's theorem, in the form used by the third reduction: a prime `p > m` with `p ≡ π (mod 12)`
(`π ∈ {5, 7}`) and `p ≢ 1` modulo every prime `ℓ ≥ 5` dividing `m`. -/
private theorem exists_prime_class (m : ℕ) (hm : m ≠ 0) (π : ℕ) (hπ : π = 5 ∨ π = 7) :
    ∃ p : ℕ, p.Prime ∧ m < p ∧ p % 12 = π ∧
      ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m → ¬ ℓ ∣ p - 1 := by
  classical
  set S := m.primeFactors.filter (5 ≤ ·) with hS
  set M : ℕ := ∏ ℓ ∈ S, ℓ with hM
  have hSp : ∀ ℓ ∈ S, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ m := by
    intro ℓ hℓ
    have h := Finset.mem_filter.1 hℓ
    exact ⟨Nat.prime_of_mem_primeFactors h.1, h.2, Nat.dvd_of_mem_primeFactors h.1⟩
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun ℓ hℓ => (hSp ℓ hℓ).1.ne_zero
  have hMcop : Nat.Coprime 12 M := by
    refine Nat.Coprime.symm (Nat.Coprime.prod_left fun ℓ hℓ => ?_)
    obtain ⟨hp, h5, _⟩ := hSp ℓ hℓ
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_
    have : ℓ ≤ 12 := Nat.le_of_dvd (by norm_num) h
    interval_cases ℓ <;> first | exact absurd h (by decide) | exact absurd hp (by decide)
  have : NeZero (12 * M) := ⟨mul_ne_zero (by norm_num) hM0⟩
  let e := ZMod.chineseRemainder hMcop
  have hunit : IsUnit ((π : ZMod 12), (-1 : ZMod M)) := by
    refine Prod.isUnit_iff.2 ⟨?_, isUnit_one.neg⟩
    refine (ZMod.isUnit_iff_coprime π 12).2 ?_
    rcases hπ with rfl | rfl <;> decide
  have hau : IsUnit (e.symm ((π : ZMod 12), (-1 : ZMod M))) := hunit.map e.symm
  obtain ⟨p, hpm, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod hau m
  have hpe : e (p : ZMod (12 * M)) = ((π : ZMod 12), (-1 : ZMod M)) := by
    rw [hpa]; exact e.apply_symm_apply _
  have hpe1 : (p : ZMod 12) = (π : ZMod 12) := by
    have := congrArg Prod.fst hpe
    simpa [map_natCast] using this
  have hpe2 : (p : ZMod M) = -1 := by
    have := congrArg Prod.snd hpe
    simpa [map_natCast] using this
  refine ⟨p, hp, hpm, ?_, ?_⟩
  · have := (ZMod.natCast_eq_natCast_iff' p π 12).1 hpe1
    rcases hπ with rfl | rfl <;> omega
  · intro ℓ hℓ h5 hℓm hℓp
    have hℓS : ℓ ∈ S := Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hℓ, hℓm, hm⟩, h5⟩
    have hℓM : ℓ ∣ M := Finset.dvd_prod_of_mem _ hℓS
    have hMp : M ∣ p + 1 := by
      refine (ZMod.natCast_eq_zero_iff (p + 1) M).1 ?_
      push_cast
      rw [hpe2]; ring
    have h2 : ℓ ∣ (p + 1) - (p - 1) := Nat.dvd_sub (dvd_trans hℓM hMp) hℓp
    have h3 : (p + 1) - (p - 1) = 2 := by have := hp.one_lt; omega
    rw [h3] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega

private theorem five_le (ℓ : ℕ) (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h3 : ℓ ≠ 3) : 5 ≤ ℓ := by
  have := hℓ.two_le
  by_contra hlt
  interval_cases ℓ
  · exact h2 rfl
  · exact h3 rfl
  · norm_num at hℓ

private theorem mem_div12 (d : ℕ) (h : d ∣ 12) : d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases d <;> first | decide | (exfalso; omega)

/-- Congruent integers have the same gcd with the modulus. -/
private theorem gcd_congr_mod (x y : ℤ) (n : ℕ) (h : x ≡ y [ZMOD n]) : Int.gcd x n = Int.gcd y n := by
  have key : ∀ x y : ℤ, (n : ℤ) ∣ y - x → Int.gcd y n ∣ Int.gcd x n := by
    intro x y hxy
    have hy : ((Int.gcd y n : ℕ) : ℤ) ∣ y := Int.gcd_dvd_left y n
    have hn : ((Int.gcd y n : ℕ) : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_right y n
    have h2 : ((Int.gcd y n : ℕ) : ℤ) ∣ x := by
      have : x = y - (y - x) := by ring
      rw [this]; exact dvd_sub hy (dvd_trans hn hxy)
    have h3 := Int.dvd_coe_gcd h2 hn
    exact_mod_cast h3
  have h1 : (n : ℤ) ∣ y - x := Int.modEq_iff_dvd.1 h
  have h1' : (n : ℤ) ∣ x - y := by
    have := dvd_neg.2 h1
    rwa [neg_sub] at this
  exact Nat.dvd_antisymm (key y x h1') (key x y h1)

private theorem new_prog (m : ℕ) (hm : 0 < m) (r : ℤ) (g : ℕ) (hgdef : Int.gcd r m = g)
    (hr : LarsenShiftedCarmichael.IsCompatible r m) (p : ℕ) (hp : p.Prime) (hpm : m < p)
    (hchoice : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m → ¬ ℓ ∣ p - 1)
    (hcase : (¬ 3 ∣ m ∧ ¬ 3 ∣ g ∧ p % 12 = 7) ∨ (¬ 4 ∣ m ∧ p % 12 = 5)) :
    ∃ r' : ℤ, r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD p] ∧ LarsenShiftedCarmichael.IsCompatible r' (p * m) ∧
      Int.gcd r' ((p * m : ℕ) : ℤ) = p * g ∧ p * m / (p * g) = m / g := by
  have hp5 : 5 ≤ p := by rcases hcase with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
  have hmne : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hgpos : 0 < g := by rw [← hgdef]; exact Int.gcd_pos_of_ne_zero_right r hmne
  have hgm : g ∣ m := by rw [← hgdef]; exact Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgle : g ≤ m := Nat.le_of_dvd hm hgm
  unfold LarsenShiftedCarmichael.IsCompatible at hr
  rw [hgdef] at hr
  obtain ⟨C1, C2, C3⟩ := hr
  have hcop2 : Nat.Coprime g 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) C1
  have hgodd : g % 2 = 1 := Nat.odd_iff.1 (Nat.coprime_two_right.1 hcop2)
  have hcopφ : Nat.Coprime g (Nat.totient g) := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) C1
  have hpg : Nat.Coprime p g := (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
    have := Nat.le_of_dvd hgpos h; omega
  have hpm' : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
    have := Nat.le_of_dvd hm h; omega
  have hcopgp : Nat.Coprime g (p - 1) := by
    refine Nat.coprime_of_dvd fun ℓ hℓ hℓg hℓp => ?_
    by_cases h2 : ℓ = 2
    · subst h2; omega
    by_cases h3 : ℓ = 3
    · subst h3
      rcases hcase with ⟨_, h3g, _⟩ | ⟨_, h12⟩
      · exact h3g hℓg
      · omega
    · exact hchoice ℓ hℓ (five_le ℓ hℓ h2 h3) (dvd_trans hℓg hgm) hℓp
  have hG0 : Nat.gcd (p - 1) m ≠ 0 := Nat.gcd_ne_zero_right hm.ne'
  have hG4 : ¬ 4 ∣ Nat.gcd (p - 1) m := by
    intro h
    have h1 : 4 ∣ p - 1 := dvd_trans h (Nat.gcd_dvd_left _ _)
    have h2 : 4 ∣ m := dvd_trans h (Nat.gcd_dvd_right _ _)
    rcases hcase with ⟨_, _, h12⟩ | ⟨h4m, _⟩
    · omega
    · exact h4m h2
  have hGodd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.gcd (p - 1) m → ℓ = 2 := by
    intro ℓ hℓ hd
    have h1 : ℓ ∣ p - 1 := dvd_trans hd (Nat.gcd_dvd_left _ _)
    have h2 : ℓ ∣ m := dvd_trans hd (Nat.gcd_dvd_right _ _)
    by_contra h2'
    by_cases h3 : ℓ = 3
    · subst h3
      rcases hcase with ⟨h3m, _, _⟩ | ⟨_, h12⟩
      · exact h3m h2
      · omega
    · exact hchoice ℓ hℓ (five_le ℓ hℓ h2' h3) h2 h1
  have hG2 : Nat.gcd (p - 1) m ∣ 2 := gcd_dvd_two _ hG0 hG4 hGodd
  have h36 : ¬ 36 ∣ m := by rcases hcase with ⟨h3m, _, _⟩ | ⟨h4m, _⟩ <;> omega
  -- the integer r'
  obtain ⟨u, v, huv⟩ : IsCoprime (m : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 hpm'.symm
  have hr'm : r * (v * p) ≡ r [ZMOD m] := Int.modEq_iff_dvd.2 ⟨r * u, by linear_combination (-r) * huv⟩
  have hr'p : r * (v * p) ≡ 0 [ZMOD p] := Int.modEq_zero_iff_dvd.2 ⟨r * v, by ring⟩
  generalize r * (v * p) = r' at hr'm hr'p
  have hpdvd : p ∣ r'.natAbs := Int.natCast_dvd.1 (Int.modEq_zero_iff_dvd.1 hr'p)
  have hgcd' : Int.gcd r' ((p * m : ℕ) : ℤ) = p * g := by
    have e1 : Int.gcd r' ((p * m : ℕ) : ℤ) = Nat.gcd r'.natAbs (p * m) := rfl
    have e2 : Nat.gcd r'.natAbs m = g := by
      rw [← hgdef, ← gcd_congr_mod r' r m hr'm]; simp [Int.gcd]
    rw [e1, Nat.Coprime.gcd_mul _ hpm', Nat.gcd_eq_right hpdvd, e2]
  have hΛ : carLam (p * g) = Nat.lcm (p - 1) (carLam g) :=
    carLam_mul_prime p g hp (by omega) hgpos.ne' hpg
  have hφle : p ≤ Nat.totient g → False := by
    intro h
    have := Nat.totient_le g
    omega
  have hpΛ : Nat.Coprime p (Nat.lcm (p - 1) (carLam g)) := by
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_
    have h' : p ∣ (p - 1) * carLam g := dvd_trans h (Nat.lcm_dvd_mul _ _)
    rcases hp.dvd_mul.1 h' with h1 | h1
    · have := Nat.le_of_dvd (by omega) h1; omega
    · exact hφle (Nat.le_of_dvd (Nat.totient_pos.2 hgpos)
        (dvd_trans h1 (carLam_dvd_totient g hgpos.ne')))
  have hC1 : Nat.gcd (p * g) (2 * Nat.totient (p * g)) = 1 := by
    rw [Nat.totient_mul hpg, Nat.totient_prime hp]
    refine Nat.Coprime.mul_left ?_ ?_
    · refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_
      rcases hp.dvd_mul.1 h with h1 | h1
      · have := Nat.le_of_dvd (by norm_num) h1; omega
      · rcases hp.dvd_mul.1 h1 with h2 | h2
        · have := Nat.le_of_dvd (by omega) h2; omega
        · exact hφle (Nat.le_of_dvd (Nat.totient_pos.2 hgpos) h2)
    · exact Nat.Coprime.mul_right hcop2 (Nat.Coprime.mul_right hcopgp hcopφ)
  have hC2 : ((Nat.gcd (carLam (p * g)) (p * m) : ℕ) : ℤ) ∣ r' - 1 := by
    rw [hΛ, Nat.Coprime.gcd_mul_left_cancel_right m hpΛ,
      gcd_lcm_distrib (p - 1) (carLam g) m (by omega) (carLam_pos g hgpos.ne').ne' hm.ne']
    have he : ((Nat.gcd (p - 1) m : ℕ) : ℤ) ∣ r - 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 hG2 with h | h
      · rw [h]; simp
      · have h2m : 2 ∣ m := h ▸ Nat.gcd_dvd_right _ _
        have hr2 : ¬ (2 : ℤ) ∣ r := by
          intro hd
          have h22 : ((2 : ℕ) : ℤ) ∣ ((Int.gcd r m : ℕ) : ℤ) :=
            Int.dvd_coe_gcd (by exact_mod_cast hd) (by exact_mod_cast h2m)
          rw [hgdef] at h22
          have : 2 ∣ g := by exact_mod_cast h22
          omega
        have : (2 : ℤ) ∣ r - 1 := by omega
        rw [h]; exact_mod_cast this
    have h' : ((Nat.gcd (carLam g) m : ℕ) : ℤ) ∣ r - 1 := C2
    have hl : Nat.lcm (Nat.gcd (p - 1) m) (Nat.gcd (carLam g) m) ∣ (r - 1).natAbs :=
      Nat.lcm_dvd (Int.natCast_dvd.1 he) (Int.natCast_dvd.1 h')
    have hl' : ((Nat.lcm (Nat.gcd (p - 1) m) (Nat.gcd (carLam g) m) : ℕ) : ℤ) ∣ r - 1 :=
      Int.natCast_dvd.2 hl
    have hlm : Nat.lcm (Nat.gcd (p - 1) m) (Nat.gcd (carLam g) m) ∣ m :=
      Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hr'r : (m : ℤ) ∣ r' - r := by
      have := Int.modEq_iff_dvd.1 hr'm.symm
      exact this
    have : r' - 1 = (r - 1) + (r' - r) := by ring
    rw [this]
    exact dvd_add hl' (dvd_trans (by exact_mod_cast hlm) hr'r)
  have hC3 : ¬ (36 ∣ p * m) := by
    intro h
    have hc2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
    have hc3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).2 (by omega)
    have hc36 : Nat.Coprime p 36 := by
      have := Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 hc2) (Nat.Coprime.pow_right 2 hc3)
      simpa using this
    have h' : 36 ∣ m * p := by rwa [mul_comm]
    have h'' : 36 ∣ p * m := h
    first
      | exact h36 (Nat.Coprime.dvd_of_dvd_mul_left hc36.symm h')
      | exact h36 (Nat.Coprime.dvd_of_dvd_mul_left hc36.symm h'')
      | exact h36 (Nat.Coprime.dvd_of_dvd_mul_right hc36.symm h')
      | exact h36 (Nat.Coprime.dvd_of_dvd_mul_right hc36.symm h'')
  refine ⟨r', hr'm, hr'p, ?_, hgcd', Nat.mul_div_mul_left m g hp.pos⟩
  unfold LarsenShiftedCarmichael.IsCompatible
  rw [hgcd']
  exact ⟨hC1, hC2, fun h => hC3 h.1⟩

private theorem pm1_first (t : ℤ) (ht : PlusMinusOne12 t) (d : ℕ) (hd : d ∣ 12) (s : ℤ)
    (h : t ≡ s [ZMOD d]) : (1 ≡ s [ZMOD d]) ∨ (11 ≡ s [ZMOD d]) := by
  have hd' : (d : ℤ) ∣ 12 := by exact_mod_cast hd
  rcases ht with h12 | h12
  · exact Or.inl ((h12.of_dvd hd').symm.trans h)
  · exact Or.inr ((h12.of_dvd hd').symm.trans h)

private theorem pm1_second (t : ℤ) (ht : PlusMinusOne12 t) (d : ℕ) (hd : d ∣ 12) (g : ℤ)
    (h : t * g ≡ 1 [ZMOD d]) : (g ≡ 1 [ZMOD d]) ∨ (11 * g ≡ 1 [ZMOD d]) := by
  have hd' : (d : ℤ) ∣ 12 := by exact_mod_cast hd
  rcases ht with h12 | h12
  · left
    have := ((h12.of_dvd hd').mul_right g).symm.trans h
    simpa using this
  · right
    exact (((h12.of_dvd hd').mul_right g).symm.trans h)

private theorem gcd12_lcm (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.gcd (Nat.lcm a b) 12 = Nat.lcm (Nat.gcd a 12) (Nat.gcd b 12) :=
  gcd_lcm_distrib a b 12 ha hb (by norm_num)


end P257E1

open LarsenShiftedCarmichael P257E1 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_7_third (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m)
    (h1 : ∃ t : ℤ, PlusMinusOne12 t ∧ Mod12First r m t)
    (h2 : ∃ t : ℤ, PlusMinusOne12 t ∧ Mod12Second r m t) :
    (∃ t : ℤ, PlusMinusOne12 t ∧ Mod12First r m t ∧ Mod12Second r m t) ∨
    ∃ p : ℕ, p.Prime ∧ m < p ∧ (p % 12 = 7 ∨ p % 12 = 5) ∧
      ∃ r' : ℤ, r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD p] ∧ IsCompatible r' (p * m) ∧
        Int.gcd r' (p * m) = p * Int.gcd r m ∧ p * m / Int.gcd r' (p * m) = m / Int.gcd r m ∧
        ∃ t : ℤ, PlusMinusOne12 t ∧ Mod12First r' (p * m) t ∧ Mod12Second r' (p * m) t := by
  by_cases hjoint : ∃ t : ℤ, PlusMinusOne12 t ∧ Mod12First r m t ∧ Mod12Second r m t
  · exact Or.inl hjoint
  right
  have hmne : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ, Int.gcd r m = g := ⟨_, rfl⟩
  have hgpos : 0 < g := by rw [← hgdef]; exact Int.gcd_pos_of_ne_zero_right r hmne
  have hgm : g ∣ m := by rw [← hgdef]; exact Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgr : (g : ℤ) ∣ r := by rw [← hgdef]; exact Int.gcd_dvd_left r m
  have hC := hr
  unfold IsCompatible at hC
  rw [hgdef] at hC
  obtain ⟨C1, C2, C3⟩ := hC
  have hcop2 : Nat.Coprime g 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) C1
  have hcopφ : Nat.Coprime g (Nat.totient g) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) C1
  have hgodd : g % 2 = 1 := Nat.odd_iff.1 (Nat.coprime_two_right.1 hcop2)
  obtain ⟨s, hs⟩ : ∃ s : ℤ, r / (g : ℤ) = s := ⟨_, rfl⟩
  have hrs : r = g * s := by rw [← hs]; exact (Int.mul_ediv_cancel' hgr).symm
  obtain ⟨d₁, hd₁⟩ : ∃ d : ℕ, Nat.gcd (m / g) 12 = d := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d : ℕ, Nat.gcd (carLam g) 12 = d := ⟨_, rfl⟩
  have hd₁12 : d₁ ∣ 12 := hd₁ ▸ Nat.gcd_dvd_right _ _
  have hd₂12 : d₂ ∣ 12 := hd₂ ▸ Nat.gcd_dvd_right _ _
  simp only [Mod12First, Mod12Second, hgdef, hs, hd₁, hd₂] at h1 h2 hjoint
  obtain ⟨t₁, ht₁, hf₁⟩ := h1
  obtain ⟨t₂, ht₂, hf₂⟩ := h2
  have h1' := pm1_first t₁ ht₁ d₁ hd₁12 s hf₁
  have h2' := pm1_second t₂ ht₂ d₂ hd₂12 g hf₂
  have hno : ¬ (1 ≡ s [ZMOD d₁] ∧ (g : ℤ) ≡ 1 [ZMOD d₂]) ∧
      ¬ (11 ≡ s [ZMOD d₁] ∧ 11 * (g : ℤ) ≡ 1 [ZMOD d₂]) := by
    refine ⟨fun ⟨a, b⟩ => hjoint ⟨1, Or.inl (Int.ModEq.refl _), a, by rwa [one_mul]⟩,
      fun ⟨a, b⟩ => hjoint ⟨11, Or.inr (Int.ModEq.refl _), a, b⟩⟩
  have hcgd : Nat.gcd d₁ d₂ ∣ Nat.gcd (carLam g) m := by
    refine Nat.dvd_gcd ?_ ?_
    · exact dvd_trans (Nat.gcd_dvd_right d₁ d₂) (hd₂ ▸ Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_left d₁ d₂)
        (dvd_trans (hd₁ ▸ Nat.gcd_dvd_left _ _) (Nat.div_dvd_of_dvd hgm))
  have hc : (g : ℤ) ≡ s [ZMOD (Nat.gcd d₁ d₂ : ℕ)] := by
    refine zmod_inv_self _ (mem_div12 _ (dvd_trans (Nat.gcd_dvd_left d₁ d₂) hd₁12)) _ _ ?_
    have hdv : ((Nat.gcd d₁ d₂ : ℕ) : ℤ) ∣ r - 1 :=
      dvd_trans (Int.natCast_dvd_natCast.2 hcgd) C2
    rw [hrs] at hdv
    exact Int.modEq_iff_dvd.2 (by simpa using hdv.neg_right)
  have h3 : 3 ∣ d₂ → (g : ℤ) % 3 ≠ 0 := by
    intro h3 h0
    have h3g : 3 ∣ g := by omega
    have h3φ : 3 ∣ Nat.totient g :=
      dvd_trans h3 (dvd_trans (hd₂ ▸ Nat.gcd_dvd_left _ _) (carLam_dvd_totient g hgpos.ne'))
    have := Nat.dvd_gcd h3g h3φ
    rw [hcopφ.gcd_eq_one] at this
    omega
  have hgZ : (g : ℤ) % 2 = 1 := by omega
  have hm0 : m / g ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd hm hgm) hgpos
    omega
  rcases fin12 d₁ d₂ (mem_div12 _ hd₁12) (mem_div12 _ hd₂12) s g hgZ h3 hc h1' h2' hno with
    ⟨hA1, hA2, hA3, hA4, key⟩ | ⟨hB1, hB2, hB3, hB4, key⟩
  · obtain ⟨p, hp, hpm, hp12, hchoice⟩ := exists_prime_class m hm.ne' 7 (Or.inr rfl)
    have h3g : ¬ 3 ∣ g := fun h => h3 hA3 (by omega)
    have h3m : ¬ 3 ∣ m := by
      intro h3m
      have : 3 ∣ g * (m / g) := by rwa [Nat.mul_div_cancel' hgm]
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 this with h | h
      · exact h3g h
      · exact hA2 (hd₁ ▸ Nat.dvd_gcd h (by norm_num))
    obtain ⟨r', hr'm, hr'p, hcompat, hgcd', hdiv⟩ :=
      new_prog m hm r g hgdef hr p hp hpm hchoice (Or.inl ⟨h3m, h3g, hp12⟩)
    have hgc : Int.gcd r' ((p : ℤ) * (m : ℤ)) = p * g := by rw [← Nat.cast_mul]; exact hgcd'
    have hdvd : ((p * g : ℕ) : ℤ) ∣ r' := by
      rw [← hgcd']; exact Int.gcd_dvd_left r' _
    obtain ⟨s', hs'⟩ : ∃ s' : ℤ, r' / ((p * g : ℕ) : ℤ) = s' := ⟨_, rfl⟩
    have hr's' : r' = ((p * g : ℕ) : ℤ) * s' := by
      rw [← hs']; exact (Int.mul_ediv_cancel' hdvd).symm
    have hmg : (m : ℤ) = g * ((m / g : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hgm).symm
    have hps : (p : ℤ) * s' ≡ s [ZMOD (m / g : ℕ)] := by
      have e1 : (m : ℤ) ∣ r - r' := Int.modEq_iff_dvd.1 hr'm
      have e2 : r - r' = (g : ℤ) * (s - p * s') := by
        rw [hrs, hr's']; push_cast; ring
      rw [e2, hmg] at e1
      have hgne : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
      exact Int.modEq_iff_dvd.2 (Int.dvd_of_mul_dvd_mul_left hgne e1)
    have hd₁dvd : (d₁ : ℤ) ∣ ((m / g : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (hd₁ ▸ Nat.gcd_dvd_left _ _)
    have hp7 : (p : ℤ) ≡ 7 [ZMOD 12] := by unfold Int.ModEq; omega
    have hd₁12' : (d₁ : ℤ) ∣ 12 := by exact_mod_cast hd₁12
    have hps7 : 7 * s' ≡ s [ZMOD d₁] :=
      (((hp7.mul_right s').symm.of_dvd hd₁12')).trans (hps.of_dvd hd₁dvd)
    have hw : ((p * g : ℕ) : ℤ) ≡ 7 * g [ZMOD 6] := by
      push_cast
      exact ((hp7.mul_right (g : ℤ)).of_dvd (by norm_num))
    have hΛ : Nat.gcd (carLam (p * g)) 12 = 6 := by
      have hpg : Nat.Coprime p g := (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
        have := Nat.le_of_dvd hgpos h
        have := Nat.le_of_dvd hm hgm
        omega
      rw [carLam_mul_prime p g hp (by omega) hgpos.ne' hpg,
        gcd12_lcm _ _ (by omega) (carLam_pos g hgpos.ne').ne', hd₂]
      have hp1 : Nat.gcd (p - 1) 12 = 6 := by
        rw [Nat.gcd_comm, Nat.gcd_rec]
        have : (p - 1) % 12 = 6 := by omega
        rw [this]; decide
      rw [hp1]
      have hmem := mem_div12 d₂ hd₂12
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | (exfalso; omega)
    refine ⟨p, hp, hpm, Or.inl hp12, r', hr'm, hr'p, hcompat, ?_, ?_, ?_⟩
    · rw [hgc, hgdef]
    · rw [hgc, hgdef]; exact hdiv
    · unfold Mod12First Mod12Second
      rw [hgcd', hdiv, hs', hd₁, hΛ]
      rcases key s' ((p * g : ℕ) : ℤ) hps7 hw with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨1, Or.inl (Int.ModEq.refl _), ha, by simpa using hb⟩
      · exact ⟨11, Or.inr (Int.ModEq.refl _), ha, by simpa using hb⟩
  · obtain ⟨p, hp, hpm, hp12, hchoice⟩ := exists_prime_class m hm.ne' 5 (Or.inl rfl)
    have h4m : ¬ 4 ∣ m := by
      intro h4m
      have hc4 : Nat.Coprime 4 g := by
        have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 (Nat.odd_iff.2 hgodd))
        simpa using this
      have : 4 ∣ g * (m / g) := by rwa [Nat.mul_div_cancel' hgm]
      exact hB2 (hd₁ ▸ Nat.dvd_gcd (Nat.Coprime.dvd_of_dvd_mul_left hc4 this)
        (by norm_num))
    obtain ⟨r', hr'm, hr'p, hcompat, hgcd', hdiv⟩ :=
      new_prog m hm r g hgdef hr p hp hpm hchoice (Or.inr ⟨h4m, hp12⟩)
    have hgc : Int.gcd r' ((p : ℤ) * (m : ℤ)) = p * g := by rw [← Nat.cast_mul]; exact hgcd'
    have hdvd : ((p * g : ℕ) : ℤ) ∣ r' := by
      rw [← hgcd']; exact Int.gcd_dvd_left r' _
    obtain ⟨s', hs'⟩ : ∃ s' : ℤ, r' / ((p * g : ℕ) : ℤ) = s' := ⟨_, rfl⟩
    have hr's' : r' = ((p * g : ℕ) : ℤ) * s' := by
      rw [← hs']; exact (Int.mul_ediv_cancel' hdvd).symm
    have hmg : (m : ℤ) = g * ((m / g : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hgm).symm
    have hps : (p : ℤ) * s' ≡ s [ZMOD (m / g : ℕ)] := by
      have e1 : (m : ℤ) ∣ r - r' := Int.modEq_iff_dvd.1 hr'm
      have e2 : r - r' = (g : ℤ) * (s - p * s') := by
        rw [hrs, hr's']; push_cast; ring
      rw [e2, hmg] at e1
      have hgne : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
      exact Int.modEq_iff_dvd.2 (Int.dvd_of_mul_dvd_mul_left hgne e1)
    have hd₁dvd : (d₁ : ℤ) ∣ ((m / g : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (hd₁ ▸ Nat.gcd_dvd_left _ _)
    have hp7 : (p : ℤ) ≡ 5 [ZMOD 12] := by unfold Int.ModEq; omega
    have hd₁12' : (d₁ : ℤ) ∣ 12 := by exact_mod_cast hd₁12
    have hps7 : 5 * s' ≡ s [ZMOD d₁] :=
      (((hp7.mul_right s').symm.of_dvd hd₁12')).trans (hps.of_dvd hd₁dvd)
    have hw : ((p * g : ℕ) : ℤ) ≡ 5 * g [ZMOD 4] := by
      push_cast
      exact ((hp7.mul_right (g : ℤ)).of_dvd (by norm_num))
    have hΛ : Nat.gcd (carLam (p * g)) 12 = 4 := by
      have hpg : Nat.Coprime p g := (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
        have := Nat.le_of_dvd hgpos h
        have := Nat.le_of_dvd hm hgm
        omega
      rw [carLam_mul_prime p g hp (by omega) hgpos.ne' hpg,
        gcd12_lcm _ _ (by omega) (carLam_pos g hgpos.ne').ne', hd₂]
      have hp1 : Nat.gcd (p - 1) 12 = 4 := by
        rw [Nat.gcd_comm, Nat.gcd_rec]
        have : (p - 1) % 12 = 4 := by omega
        rw [this]; decide
      rw [hp1]
      have hmem := mem_div12 d₂ hd₂12
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | (exfalso; omega)
    refine ⟨p, hp, hpm, Or.inr hp12, r', hr'm, hr'p, hcompat, ?_, ?_, ?_⟩
    · rw [hgc, hgdef]
    · rw [hgc, hgdef]; exact hdiv
    · unfold Mod12First Mod12Second
      rw [hgcd', hdiv, hs', hd₁, hΛ]
      rcases key s' ((p * g : ℕ) : ℤ) hps7 hw with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨1, Or.inl (Int.ModEq.refl _), ha, by simpa using hb⟩
      · exact ⟨11, Or.inr (Int.ModEq.refl _), ha, by simpa using hb⟩
