/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186t_large`, Prove2Me theorem 0a0528c6-f967-5d26-9736-9d165440ec2a
  https://prove2.me/theorems/0a0528c6-f967-5d26-9736-9d165440ec2a
Submission f49788b6-b8f7-40fc-a289-ed138dbf62cf by vincentmele,
  submitted 2026-12-23 09:07 UTC, accepted 2026-12-23 09:09 UTC.
Statement by vincentmele, published 2026-12-23 09:05 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 09:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186t_large`;
  16 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_ABCarmichael_p186t_lsieve
import Theorems.Thm_ABCarmichael_p186t_split
import Theorems.Thm_ABCarmichael_p186t_coreblk
import Theorems.Thm_ABCarmichael_p186t_corebig

namespace ABCarmichael

private lemma p186t_large_Tcard (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun k => k % 6 = 1 ∨ k % 6 = 5)).card ≤ n / 3 + 1 := by
  have h : ((Finset.Icc 1 n).filter (fun k => k % 6 = 1 ∨ k % 6 = 5)).card ≤
      (Finset.range (n / 3 + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun k => k / 3)
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hk
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at ha hb
      simp only at hab
      omega
  simpa using h

private lemma p186t_large_primecount (Q : ℝ) (hQ : 0 ≤ Q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Q) : (S.card : ℝ) ≤ Q / 3 + 3 := by
  set n := ⌊Q⌋₊ with hn
  have hsub : S ⊆ ({2, 3} : Finset ℕ) ∪
      (Finset.Icc 1 n).filter (fun k => k % 6 = 1 ∨ k % 6 = 5) := by
    intro p hp
    obtain ⟨hpp, hpQ⟩ := hS p hp
    have hpn : p ≤ n := Nat.le_floor hpQ
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    by_cases h2 : p = 2
    · left; simp [h2]
    by_cases h3 : p = 3
    · left; simp [h3]
    right
    have hp1 := hpp.two_le
    have hn2 : ¬ 2 ∣ p := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).1 h).symm
    have hn3 : ¬ 3 ∣ p := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).1 h).symm
    refine ⟨⟨by omega, hpn⟩, ?_⟩
    omega
  have h1 : S.card ≤ 2 + (n / 3 + 1) := by
    calc S.card ≤ (({2, 3} : Finset ℕ) ∪
        (Finset.Icc 1 n).filter (fun k => k % 6 = 1 ∨ k % 6 = 5)).card := Finset.card_le_card hsub
      _ ≤ ({2, 3} : Finset ℕ).card + ((Finset.Icc 1 n).filter (fun k => k % 6 = 1 ∨ k % 6 = 5)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 + (n / 3 + 1) := by
          have := p186t_large_Tcard n
          have h2 : ({2, 3} : Finset ℕ).card ≤ 2 := Finset.card_le_two
          omega
  have h2 : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := 3)
    simpa using this
  have h3 : (n : ℝ) ≤ Q := Nat.floor_le hQ
  have h4 : (S.card : ℝ) ≤ 2 + ((n / 3 : ℕ) + 1 : ℝ) := by exact_mod_cast h1
  linarith

private lemma p186t_large_window (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    ∃ M N : ℕ, (∀ m : ℕ, a < m → (m : ℝ) ≤ a + u → M < m ∧ m ≤ M + N) ∧
      u - 1 < N ∧ (N : ℝ) < u + 1 := by
  have hM1 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
  have hM2 : a < ⌊a⌋₊ + 1 := Nat.lt_floor_add_one a
  have hM'1 : (⌊a + u⌋₊ : ℝ) ≤ a + u := Nat.floor_le (by linarith)
  have hM'2 : a + u < ⌊a + u⌋₊ + 1 := Nat.lt_floor_add_one _
  have hle : ⌊a⌋₊ ≤ ⌊a + u⌋₊ := Nat.floor_le_floor (by linarith)
  refine ⟨⌊a⌋₊, ⌊a + u⌋₊ - ⌊a⌋₊, ?_, ?_, ?_⟩
  · intro m h1 h2
    refine ⟨(Nat.floor_lt ha).2 h1, ?_⟩
    have : m ≤ ⌊a + u⌋₊ := Nat.le_floor h2
    omega
  · rw [Nat.cast_sub hle]; linarith
  · rw [Nat.cast_sub hle]; linarith

private lemma p186t_large_xlogx (x y : ℝ) (hx : 3 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have he : Real.exp 1 ≤ x := by
    have := Real.exp_one_lt_d9; linarith
  have h := Real.log_div_self_antitoneOn he (le_trans he hxy) hxy
  simp only at h
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have e1 : x / Real.log x = (Real.log x / x)⁻¹ := (inv_div _ _).symm
  have e2 : y / Real.log y = (Real.log y / y)⁻¹ := (inv_div _ _).symm
  rw [e1, e2]
  exact inv_anti₀ (div_pos hly hy0) h

private lemma p186t_large_combine (c a s B X : ℝ) (hc : 1 ≤ c) (ha : 0 ≤ a) (hs : 0 < s)
    (hX : X ≤ a + c * (1 / s)) (hB : 1 / s + a ≤ B) : X ≤ c * B := by
  have h1 : a ≤ c * a := by nlinarith
  have h2 : 0 ≤ 1 / s := by positivity
  nlinarith


private noncomputable def p186t_large_S1 (N : ℕ) (Q : ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree,
    1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q))

private lemma p186t_large_S1pos (N : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) : 0 < p186t_large_S1 N Q := by
  unfold p186t_large_S1
  have hQ0 : 0 ≤ Q := by linarith
  apply Finset.sum_pos
  · intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 (Finset.mem_filter.1 hd).1).1
    have h1 : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have h3 : (0 : ℝ) < (N : ℝ) + 3 / 2 * d * Q := by
      have : 0 < 3 / 2 * (d : ℝ) * Q := by positivity
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    positivity
  · refine ⟨1, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Nat.le_floor (by simpa using hQ)⟩, squarefree_one⟩

private lemma p186t_large_split_cmp (q : ℕ) (hq : 1 ≤ q) (N : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) :
    ((Nat.totient q : ℝ) / q) * p186t_large_S1 N Q ≤
      ∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d q),
        1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q)) := by
  have hQ0 : 0 ≤ Q := by linarith
  have h0 : ∀ d : ℕ, 0 ≤ (fun d : ℕ => 1 / ((N : ℝ) + 3 / 2 * d * Q)) d := by
    intro d
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    simp only
    positivity
  have hw : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      (fun d : ℕ => 1 / ((N : ℝ) + 3 / 2 * d * Q)) b ≤
        (fun d : ℕ => 1 / ((N : ℝ) + 3 / 2 * d * Q)) a := by
    intro a b ha hab
    simp only
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
    have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h4 : 0 < 3 / 2 * (a : ℝ) * Q := by positivity
    apply one_div_le_one_div_of_le (by linarith)
    have : (a : ℝ) * Q ≤ b * Q := by gcongr
    linarith
  have key := p186t_split q hq ⌊Q⌋₊ _ h0 hw
  have e : ∀ s : Finset ℕ, ∑ d ∈ s, (fun d : ℕ => 1 / ((N : ℝ) + 3 / 2 * d * Q)) d / Nat.totient d =
      ∑ d ∈ s, 1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q)) := by
    intro s
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only
    rw [div_div, mul_comm]
  rw [e, e] at key
  exact key

private lemma p186t_large_bigcount (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (Q : ℝ) (M N : ℕ) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime ∧ Q < p ∧ p % q = r ∧ M < p / q + 1 ∧ p / q + 1 ≤ M + N) :
    (B.card : ℝ) * ∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d q),
        1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q)) ≤ 1 := by
  have hinj : Set.InjOn (fun p => p / q + 1) (B : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨_, _, h1, _⟩ := hB a ha
    obtain ⟨_, _, h2, _⟩ := hB b hb
    simp only at hab
    have e1 := Nat.div_add_mod a q
    have e2 := Nat.div_add_mod b q
    have : a / q = b / q := by omega
    rw [h1] at e1
    rw [h2] at e2
    rw [this] at e1
    omega
  have hcard : (B.image (fun p => p / q + 1)).card = B.card := Finset.card_image_of_injOn hinj
  have hA : B.image (fun p => p / q + 1) ⊆ Finset.Ioc M (M + N) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨_, _, _, h1, h2⟩ := hB p hp
    exact Finset.mem_Ioc.2 ⟨h1, h2⟩
  have hs : ∀ m ∈ B.image (fun p => p / q + 1), ∀ p0 : ℕ, p0.Prime → (p0 : ℝ) ≤ Q → ¬ p0 ∣ q →
      ¬ (p0 : ℤ) ∣ ((r : ℤ) - q) + q * m := by
    intro m hm p0 hp0 hpQ _ hdvd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨hpp, hQp, hr, _, _⟩ := hB p hp
    have e1 := Nat.div_add_mod p q
    rw [hr] at e1
    generalize p / q = k at e1 hdvd
    have hz : ((r : ℤ) - q) + q * ((k + 1 : ℕ) : ℤ) = (p : ℤ) := by
      have : (q : ℤ) * k + r = p := by exact_mod_cast e1
      push_cast
      linarith
    rw [hz] at hdvd
    have h1 : p0 ∣ p := Int.natCast_dvd_natCast.1 hdvd
    have h2 : p0 = p := (Nat.prime_dvd_prime_iff_eq hp0 hpp).1 h1
    rw [h2] at hpQ
    linarith
  have := p186t_lsieve q hq ((r : ℤ) - q) Q M N _ hA hs
  rw [hcard] at this
  exact this

private lemma p186t_large_bigbound (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) (M N : ℕ)
    (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime ∧ Q < p ∧ p % q = r ∧ M < p / q + 1 ∧ p / q + 1 ≤ M + N) :
    (B.card : ℝ) ≤ ((q : ℝ) / Nat.totient q) * (1 / p186t_large_S1 N Q) := by
  have h1 := p186t_large_bigcount q hq r Q M N B hB
  have h2 := p186t_large_split_cmp q hq N Q hQ
  have h3 := p186t_large_S1pos N Q hQ
  have hphi : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : 0 < ((Nat.totient q : ℝ) / q) * p186t_large_S1 N Q := by positivity
  have h4 : (B.card : ℝ) * (((Nat.totient q : ℝ) / q) * p186t_large_S1 N Q) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) h1
  have e : ((q : ℝ) / Nat.totient q) * (1 / p186t_large_S1 N Q) =
      1 / (((Nat.totient q : ℝ) / q) * p186t_large_S1 N Q) := by
    field_simp
  rw [e, le_div_iff₀ hpos]
  exact h4


private lemma p186t_large_core2 (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (M N : ℕ) (Q u : ℝ) (hQ1 : 1 ≤ Q)
    (hQ : 1 / p186t_large_S1 N Q + Q / 3 + 3 ≤ 2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1))
    (hN3 : 3 ≤ (N : ℝ) - 1) (hNu : (N : ℝ) - 1 ≤ u) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % q = r ∧ M < p / q + 1 ∧ p / q + 1 ≤ M + N) :
    (P.card : ℝ) ≤ ((q : ℝ) / Nat.totient q) * (2 * u / Real.log u) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun p : ℕ => (p : ℝ) ≤ Q)
  have hsm : (((P.filter (fun p : ℕ => (p : ℝ) ≤ Q)).card : ℕ) : ℝ) ≤ Q / 3 + 3 := by
    apply p186t_large_primecount Q hQ0
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    exact ⟨(hP p hp1).1, hp2⟩
  have hbg : (((P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Q)).card : ℕ) : ℝ) ≤
      ((q : ℝ) / Nat.totient q) * (1 / p186t_large_S1 N Q) := by
    apply p186t_large_bigbound q hq r Q hQ1 M N
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨a1, a2, a3, a4⟩ := hP p hp1
    exact ⟨a1, not_le.1 hp2, a2, a3, a4⟩
  have hphi : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hc : 1 ≤ (q : ℝ) / Nat.totient q := by
    rw [le_div_iff₀ hphi, one_mul]
    exact_mod_cast Nat.totient_le q
  have hsum : (P.card : ℝ) = ((P.filter (fun p : ℕ => (p : ℝ) ≤ Q)).card : ℝ) +
      ((P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Q)).card : ℝ) := by
    rw [← hsplit]; push_cast; ring
  have hs := p186t_large_S1pos N Q hQ1
  have h1 : (P.card : ℝ) ≤ ((q : ℝ) / Nat.totient q) * (2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1)) := by
    apply p186t_large_combine ((q : ℝ) / Nat.totient q) (Q / 3 + 3) (p186t_large_S1 N Q) _ _ hc
      (by positivity) hs (by linarith) (by linarith)
  have h2 := p186t_large_xlogx ((N : ℝ) - 1) u hN3 hNu
  have h3 : 2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1) ≤ 2 * u / Real.log u := by
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  exact le_trans h1 (mul_le_mul_of_nonneg_left h3 (by linarith))

private lemma p186t_large_getQ (N : ℕ) (h : 200 ≤ N) :
    ∃ Q : ℝ, 1 ≤ Q ∧
      1 / p186t_large_S1 N Q + Q / 3 + 3 ≤ 2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1) := by
  rcases le_or_gt N 32399 with h2 | h2
  · exact p186t_coreblk N h h2
  · exact p186t_corebig N (by omega)

private lemma p186t_large_core (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (u a : ℝ) (hu : 200 < u) (ha : 0 ≤ a)
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % q = r ∧ a < ((p / q + 1 : ℕ) : ℝ) ∧
      ((p / q + 1 : ℕ) : ℝ) ≤ a + u) :
    (P.card : ℝ) ≤ ((q : ℝ) / Nat.totient q) * (2 * u / Real.log u) := by
  obtain ⟨M, N, hMN, h1, h2⟩ := p186t_large_window a u ha (by linarith)
  have hN200 : 200 ≤ N := by
    by_contra hcon
    have : (N : ℝ) ≤ 199 := by exact_mod_cast (by omega : N ≤ 199)
    linarith
  obtain ⟨Q, hQ1, hQ⟩ := p186t_large_getQ N hN200
  have hN' : (200 : ℝ) ≤ N := by exact_mod_cast hN200
  refine p186t_large_core2 q hq r M N Q u hQ1 hQ (by linarith) (by linarith) P ?_
  intro p hp
  obtain ⟨b1, b2, b3, b4⟩ := hP p hp
  exact ⟨b1, b2, hMN _ b3 b4⟩

private lemma p186t_large_mcast (q p r : ℕ) (hq : 0 < q) (hr : p % q = r) :
    ((p / q + 1 : ℕ) : ℝ) = ((p : ℝ) - r) / q + 1 := by
  have e1 := Nat.div_add_mod p q
  rw [hr] at e1
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have e2 : (p : ℝ) = q * ((p / q : ℕ) : ℝ) + r := by exact_mod_cast e1.symm
  push_cast [Nat.cast_add, Nat.cast_one]
  rw [e2]
  field_simp
  ring

private lemma p186t_large_modr (q : ℕ) (hq : 1 ≤ q) (j : ℤ) (p : ℕ) (h : (p : ℤ) ≡ j [ZMOD q]) :
    p % q = (j % (q : ℤ)).toNat := by
  have h1 : (p : ℤ) % q = j % q := h
  have h2 : (p : ℤ) % q = ((p % q : ℕ) : ℤ) := by push_cast; rfl
  rw [h2] at h1
  generalize j % (q : ℤ) = x at h1 ⊢
  omega

private theorem p186t_large (q : ℕ) (j : ℤ) (t z : ℝ) (hq : 1 ≤ q) (hqz : (q : ℝ) < z)
    (hj : IsCoprime j (q : ℤ)) (ht : 0 ≤ t) (hz : 200 * q < z) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log (z / q)) := by
  set r : ℕ := (j % (q : ℤ)).toNat with hr
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hrq : r < q := by
    have h0 : 0 ≤ j % (q : ℤ) := Int.emod_nonneg _ (by omega)
    have h1 : j % (q : ℤ) < q := Int.emod_lt_of_pos _ (by omega)
    omega
  have hrq' : (r : ℝ) < q := by exact_mod_cast hrq
  set P : Finset ℕ := (Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter
    (fun p => p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]) with hP
  have hset : {p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]} = (P : Set ℕ) := by
    refine Set.ext fun p => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h
      exact Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_Ioc.2 ⟨(Nat.floor_lt ht).2 h2, Nat.le_floor h3⟩, h1, h2, h3, h4⟩)
    · exact (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2
  rw [hset, Set.ncard_coe_finset]
  have hu : 200 < z / q := by rw [lt_div_iff₀ hq0]; linarith
  have ha : 0 ≤ ((t : ℝ) - r) / q + 1 := by
    have h : -1 ≤ ((t : ℝ) - r) / q := by rw [le_div_iff₀ hq0]; linarith
    linarith
  have hmain := p186t_large_core q hq r (z / q) (((t : ℝ) - r) / q + 1) hu ha P ?_
  · refine le_trans hmain (le_of_eq ?_)
    have hphi : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hl : Real.log (z / q) ≠ 0 := by
      have : 0 < Real.log (z / q) := Real.log_pos (by linarith)
      exact this.ne'
    have hq1 : (q : ℝ) ≠ 0 := hq0.ne'
    field_simp
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨c1, c2, c3, c4⟩ := hp2
    have hmod := p186t_large_modr q hq j p c4
    rw [← hr] at hmod
    refine ⟨c1, hmod, ?_, ?_⟩
    · rw [p186t_large_mcast q p r (by omega) hmod]
      have : ((t : ℝ) - r) / q < ((p : ℝ) - r) / q := by gcongr
      linarith
    · rw [p186t_large_mcast q p r (by omega) hmod]
      have : ((p : ℝ) - r) / q ≤ ((t : ℝ) - r) / q + z / q := by
        rw [← add_div]; gcongr; linarith
      linarith

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186t_large (q : ℕ) (j : ℤ) (t z : ℝ) (hq : 1 ≤ q) (hqz : (q : ℝ) < z)
    (hj : IsCoprime j (q : ℤ)) (ht : 0 ≤ t) (hz : 200 * q < z) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log (z / q)) :=
  ABCarmichael.p186t_large q j t z hq hqz hj ht hz
