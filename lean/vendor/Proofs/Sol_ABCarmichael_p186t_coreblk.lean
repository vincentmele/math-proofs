/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186t_coreblk`, Prove2Me theorem 2b677bad-57d1-5b69-83ca-5e6aaaedf508
  https://prove2.me/theorems/2b677bad-57d1-5b69-83ca-5e6aaaedf508
Submission 1f3f58ca-914a-4b5a-aad9-15fc517bd190 by vincentmele,
  submitted 2026-12-23 09:07 UTC, accepted 2026-12-23 09:08 UTC.
Statement by vincentmele, published 2026-12-23 09:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 09:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186t_coreblk`;
  19 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace ABCarmichael

/-- Boolean squarefree test (trial division by all k*k with 2 ≤ k ≤ d). -/
private def p186tSqf (d : ℕ) : Bool :=
  (List.range (d + 1)).all (fun k => decide (k < 2) || decide (d % (k * k) ≠ 0))

private lemma p186tSqf_sound {d : ℕ} (hd : 1 ≤ d) (h : p186tSqf d = true) : Squarefree d := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hxx
  have hx2 := hx.two_le
  have hxd : x ≤ d := Nat.le_of_dvd (by omega) (dvd_trans (Dvd.intro _ rfl) hxx)
  simp only [p186tSqf, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h x (by omega) with h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hxx)

/-- Boolean Euler totient. -/
private def p186tTot (d : ℕ) : ℕ := ((List.range d).filter (fun a => Nat.gcd d a == 1)).length

private lemma p186tTot_eq (d : ℕ) : p186tTot d = Nat.totient d := by
  unfold p186tTot
  rw [Nat.totient, Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range,
    Multiset.filter_coe, Multiset.coe_card]
  all_goals congr 1

private def p186tTab : List (ℕ × ℕ) := [(1, 1), (2, 1), (3, 2), (5, 4), (6, 2), (7, 6), (10, 4), (11, 10), (13, 12), (14, 6), (15, 8), (17, 16), (19, 18), (21, 12), (22, 10), (23, 22), (26, 12), (29, 28), (30, 8), (31, 30), (33, 20), (34, 16), (35, 24), (37, 36), (38, 18), (39, 24), (41, 40), (42, 12), (43, 42), (46, 22), (47, 46), (51, 32), (53, 52), (55, 40), (57, 36), (58, 28), (59, 58), (61, 60), (62, 30), (65, 48), (66, 20), (67, 66), (69, 44), (70, 24), (71, 70), (73, 72), (74, 36), (77, 60), (78, 24), (79, 78), (82, 40), (83, 82), (85, 64), (86, 42), (87, 56), (89, 88), (91, 72), (93, 60), (94, 46), (95, 72), (97, 96), (101, 100), (102, 32), (103, 102), (105, 48), (106, 52), (107, 106), (109, 108), (110, 40), (111, 72), (113, 112), (114, 36), (115, 88), (118, 58), (119, 96), (122, 60), (123, 80), (127, 126), (129, 84), (130, 48), (131, 130), (133, 108), (134, 66), (137, 136), (138, 44), (139, 138), (141, 92), (142, 70), (143, 120), (145, 112), (146, 72)]

private def p186tTabOK : Bool :=
  p186tTab.all (fun x => decide (1 ≤ x.1) && p186tSqf x.1 && decide (p186tTot x.1 = x.2)) &&
    decide (p186tTab.map Prod.fst).Nodup

private lemma p186tTabOK_true : p186tTabOK = true := by decide +kernel

private def p186tD : ℕ := 1000000000000

private def p186tT (Nb Q : ℕ) : ℕ :=
  ((p186tTab.filter (fun x => decide (x.1 ≤ Q))).map
    (fun x => 2 * p186tD / (x.2 * (2 * Nb + 3 * x.1 * Q)))).sum

private def p186tBlockOK (b : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (4 ≤ b.1) && decide (b.1 ≤ b.2.1) && decide (1 ≤ b.2.2.1) && decide (1 ≤ b.2.2.2) &&
  decide ((b.1 - 1) ^ 16 ≤ 2 ^ b.2.2.2) && decide (0 < p186tT b.2.1 b.2.2.1) &&
  decide (3 * p186tD * b.2.2.2 * 6931471808 + (b.2.2.1 + 9) * p186tT b.2.1 b.2.2.1 * b.2.2.2 * 6931471808 ≤
    6 * (b.1 - 1) * 16 * 10000000000 * p186tT b.2.1 b.2.2.1)

private def p186tCovers : ℕ → List (ℕ × ℕ × ℕ × ℕ) → ℕ → Bool
  | a, [], b => decide (b < a)
  | a, x :: xs, b => decide (x.1 = a) && p186tCovers (x.2.1 + 1) xs b

private lemma p186tCovers_sound : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (a b : ℕ), p186tCovers a l b = true →
    ∀ N, a ≤ N → N ≤ b → ∃ x ∈ l, x.1 ≤ N ∧ N ≤ x.2.1 := by
  intro l
  induction l with
  | nil => intro a b h N h1 h2; simp [p186tCovers] at h; omega
  | cons x xs ih =>
    intro a b h N h1 h2
    simp only [p186tCovers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hN : N ≤ x.2.1
    · exact ⟨x, List.mem_cons_self, by omega, hN⟩
    · obtain ⟨y, hy, hy1, hy2⟩ := ih (x.2.1 + 1) b h.2 N (by omega) h2
      exact ⟨y, List.mem_cons_of_mem _ hy, hy1, hy2⟩

private def p186tBlocks : List (ℕ × ℕ × ℕ × ℕ) := [(200, 208, 7, 123),(209, 217, 7, 124),(218, 226, 7, 125),(227, 235, 7, 126),(236, 244, 7, 127),(245, 255, 7, 127),(256, 267, 10, 128),(268, 281, 11, 129),(282, 294, 11, 131),(295, 308, 11, 132),(309, 323, 11, 133),(324, 341, 15, 134),(342, 362, 15, 135),(363, 387, 15, 136),(388, 414, 15, 138),(415, 443, 15, 140),(444, 477, 15, 141),(478, 514, 15, 143),(515, 553, 15, 145),(554, 599, 15, 146),(600, 648, 15, 148),(649, 699, 15, 150),(700, 752, 15, 152),(753, 812, 15, 153),(813, 874, 15, 155),(875, 936, 15, 157),(937, 1008, 22, 158),(1009, 1084, 22, 160),(1085, 1164, 23, 162),(1165, 1256, 23, 163),(1257, 1352, 23, 165),(1353, 1451, 23, 167),(1452, 1551, 23, 169),(1552, 1666, 30, 170),(1667, 1788, 35, 172),(1789, 1932, 35, 173),(1933, 2088, 35, 175),(2089, 2256, 35, 177),(2257, 2440, 42, 179),(2441, 2643, 42, 181),(2644, 2884, 42, 182),(2885, 3151, 42, 184),(3152, 3447, 42, 186),(3448, 3750, 42, 189),(3751, 4103, 43, 190),(4104, 4461, 43, 193),(4462, 4870, 43, 194),(4871, 5309, 47, 196),(5310, 5779, 47, 198),(5780, 6277, 47, 200),(6278, 6799, 47, 202),(6800, 7355, 70, 204),(7356, 7955, 70, 206),(7956, 8598, 70, 208),(8599, 9283, 70, 210),(9284, 10068, 78, 211),(10069, 10913, 78, 213),(10914, 11819, 79, 215),(11820, 12784, 87, 217),(12785, 13814, 87, 219),(13815, 14906, 87, 221),(14907, 16132, 87, 222),(16133, 17432, 95, 224),(17433, 18825, 115, 226),(18826, 20319, 115, 228),(20320, 22019, 115, 229),(22020, 23841, 115, 231),(23842, 25780, 115, 233),(25781, 27828, 115, 235),(27829, 29979, 123, 237),(29980, 32383, 143, 238),(32384, 32399, 146, 240)]

private lemma p186tBlocks_ok : p186tBlocks.all p186tBlockOK = true ∧ p186tCovers 200 p186tBlocks 32399 = true := by
  constructor <;> decide +kernel

private lemma p186t_list_le (c : ℝ) (g : ℕ → ℝ) (f : ℕ × ℕ → ℕ) :
    ∀ l : List (ℕ × ℕ), (l.map Prod.fst).Nodup → (∀ x ∈ l, (f x : ℝ) ≤ c * g x.1) →
      (((l.map f).sum : ℕ) : ℝ) ≤ c * ∑ d ∈ (l.map Prod.fst).toFinset, g d := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons x xs ih =>
    intro hnd h
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hnd.1), mul_add]
    have h1 := h x List.mem_cons_self
    have h2 := ih hnd.2 (fun y hy => h y (List.mem_cons_of_mem _ hy))
    linarith

private lemma p186tT_sound (Nb Q : ℕ) :
    (p186tT Nb Q : ℝ) ≤ (p186tD : ℝ) * ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
      1 / ((Nat.totient d : ℝ) * ((Nb : ℝ) + 3 / 2 * d * Q)) := by
  have hok := p186tTabOK_true
  simp only [p186tTabOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hall, hnd⟩ := hok
  set g : ℕ → ℝ := fun d => 1 / ((Nat.totient d : ℝ) * ((Nb : ℝ) + 3 / 2 * d * Q)) with hg
  set l := p186tTab.filter (fun x => decide (x.1 ≤ Q)) with hl
  have hsub : l.Sublist p186tTab := List.filter_sublist
  have hnd' : (l.map Prod.fst).Nodup := hnd.sublist (hsub.map _)
  have hmem : ∀ x ∈ l, x ∈ p186tTab ∧ x.1 ≤ Q := by
    intro x hx
    rw [hl, List.mem_filter] at hx
    exact ⟨hx.1, by simpa using hx.2⟩
  have hD : (0 : ℝ) < p186tD := by norm_num [p186tD]
  have hterm : ∀ x ∈ l, ((2 * p186tD / (x.2 * (2 * Nb + 3 * x.1 * Q)) : ℕ) : ℝ) ≤ (p186tD : ℝ) * g x.1 := by
    intro x hx
    obtain ⟨hxt, -⟩ := hmem x hx
    obtain ⟨⟨h1, -⟩, htot⟩ := (by simpa using hall x hxt :
      (1 ≤ x.1 ∧ p186tSqf x.1 = true) ∧ p186tTot x.1 = x.2)
    rw [p186tTot_eq] at htot
    refine (Nat.cast_div_le).trans (le_of_eq ?_)
    rw [hg]
    simp only
    rw [← htot]
    have hphi : (0 : ℝ) < Nat.totient x.1 := by exact_mod_cast Nat.totient_pos.mpr h1
    push_cast
    first
    | (field_simp; ring)
    | field_simp
  have h1 := p186t_list_le (p186tD : ℝ) g (fun x => 2 * p186tD / (x.2 * (2 * Nb + 3 * x.1 * Q))) l hnd' hterm
  have hsubset : (l.map Prod.fst).toFinset ⊆ (Finset.Icc 1 Q).filter Squarefree := by
    intro d hd
    rw [List.mem_toFinset, List.mem_map] at hd
    obtain ⟨x, hx, rfl⟩ := hd
    obtain ⟨hxt, hxQ⟩ := hmem x hx
    obtain ⟨⟨h1, hsq⟩, -⟩ := (by simpa using hall x hxt :
      (1 ≤ x.1 ∧ p186tSqf x.1 = true) ∧ p186tTot x.1 = x.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hxQ⟩, p186tSqf_sound h1 hsq⟩
  have h2 : ∑ d ∈ (l.map Prod.fst).toFinset, g d ≤ ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, g d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun d _ _ => by rw [hg]; positivity)
  have h3 : (p186tT Nb Q : ℝ) = (((l.map (fun x => 2 * p186tD / (x.2 * (2 * Nb + 3 * x.1 * Q)))).sum : ℕ) : ℝ) := rfl
  rw [h3]
  calc _ ≤ _ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hD.le

private lemma p186t_x_div_log_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have he : Real.exp 1 ≤ a := by have := Real.exp_one_lt_d9; linarith
  have h := Real.log_div_self_antitoneOn he (show Real.exp 1 ≤ b by linarith) hab
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  simp only at h
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
  rw [div_le_div_iff₀ hla hlb]
  linarith

private lemma p186tBlock_sound (b : ℕ × ℕ × ℕ × ℕ) (hb : p186tBlockOK b = true) (N : ℕ) (h1 : b.1 ≤ N)
    (h2 : N ≤ b.2.1) :
    1 / (∑ d ∈ (Finset.Icc 1 ⌊((b.2.2.1 : ℕ) : ℝ)⌋₊).filter Squarefree,
        1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * ((b.2.2.1 : ℕ) : ℝ)))) +
      ((b.2.2.1 : ℕ) : ℝ) / 3 + 3 ≤ 2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1) := by
  obtain ⟨Na, Nb, Q, k⟩ := b
  simp only [p186tBlockOK, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hNa, hNab⟩, hQ⟩, hk⟩, hpow⟩, hT0⟩, hineq⟩ := hb
  simp only at h1 h2 ⊢
  rw [Nat.floor_natCast]
  set T := p186tT Nb Q with hTdef
  set S := ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
        1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * (Q : ℝ))) with hSdef
  have hD : (0 : ℝ) < p186tD := by norm_num [p186tD]
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT0
  -- S ≥ S(Nb) ≥ T / D
  have hSNb : ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
        1 / ((Nat.totient d : ℝ) * ((Nb : ℝ) + 3 / 2 * d * (Q : ℝ))) ≤ S := by
    apply Finset.sum_le_sum
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hphi : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hNN : (N : ℝ) ≤ Nb := by exact_mod_cast h2
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ hphi.le
    linarith
  have hTS : (T : ℝ) / p186tD ≤ S := by
    have h0 := p186tT_sound Nb Q
    rw [← hTdef] at h0
    have h1 := mul_le_mul_of_nonneg_left hSNb hD.le
    rw [div_le_iff₀ hD]
    linarith
  have hSpos : 0 < S := lt_of_lt_of_le (div_pos hTpos hD) hTS
  have hinv : 1 / S ≤ (p186tD : ℝ) / T := by
    rw [div_le_div_iff₀ hSpos hTpos]
    rw [div_le_iff₀ hD] at hTS
    linarith
  -- logarithm of Na - 1
  have hNa1 : ((Na - 1 : ℕ) : ℝ) = (Na : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hpowR : ((Na : ℝ) - 1) ^ 16 ≤ (2 : ℝ) ^ k := by
    rw [← hNa1]; exact_mod_cast hpow
  have hNa3 : (3 : ℝ) ≤ (Na : ℝ) - 1 := by
    have : (4 : ℝ) ≤ Na := by exact_mod_cast hNa
    linarith
  have hlog : 16 * Real.log ((Na : ℝ) - 1) ≤ k * 0.6931471808 := by
    have := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at this
    have h2l := Real.log_two_lt_d9
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast at this
    nlinarith
  have hlpos : 0 < Real.log ((Na : ℝ) - 1) := Real.log_pos (by linarith)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  -- the certified inequality
  have hineqR : (3 : ℝ) * p186tD * k * 6931471808 + (Q + 9) * T * k * 6931471808 ≤
      6 * ((Na : ℝ) - 1) * 16 * 10000000000 * T := by
    rw [← hNa1]; exact_mod_cast hineq
  have hmid : (p186tD : ℝ) / T + (Q : ℝ) / 3 + 3 ≤ 2 * ((Na : ℝ) - 1) / Real.log ((Na : ℝ) - 1) := by
    have e1 : (p186tD : ℝ) / T + (Q : ℝ) / 3 + 3 =
        ((3 : ℝ) * p186tD * k * 6931471808 + (Q + 9) * T * k * 6931471808) / (3 * T * k * 6931471808) := by
      field_simp; ring
    rw [e1, div_le_div_iff₀ (by positivity) hlpos]
    have : (3 * p186tD * k * 6931471808 + (Q + 9) * T * k * 6931471808) * Real.log ((Na : ℝ) - 1) ≤
        (6 * ((Na : ℝ) - 1) * 16 * 10000000000 * T) * Real.log ((Na : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hineqR hlpos.le
    have h16 : (6 * ((Na : ℝ) - 1) * 16 * 10000000000 * T) * Real.log ((Na : ℝ) - 1) ≤
        2 * ((Na : ℝ) - 1) * (3 * T * k * 6931471808) := by
      have hpos : 0 ≤ 6 * ((Na : ℝ) - 1) * 10000000000 * T := by positivity
      nlinarith
    linarith
  have hmono : 2 * ((Na : ℝ) - 1) / Real.log ((Na : ℝ) - 1) ≤ 2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1) := by
    have hNN : (Na : ℝ) ≤ N := by exact_mod_cast h1
    have := p186t_x_div_log_mono hNa3 (by linarith : (Na : ℝ) - 1 ≤ (N : ℝ) - 1)
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  linarith

private theorem p186t_coreblk (N : ℕ) (h1 : 200 ≤ N) (h2 : N ≤ 32399) :
    ∃ Q : ℝ, 1 ≤ Q ∧
      1 / (∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree,
        1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q))) + Q / 3 + 3 ≤
      2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1) := by
  obtain ⟨hall, hcov⟩ := p186tBlocks_ok
  obtain ⟨b, hb, hb1, hb2⟩ := p186tCovers_sound _ _ _ hcov N h1 h2
  have hok : p186tBlockOK b = true := List.all_eq_true.mp hall b hb
  refine ⟨((b.2.2.1 : ℕ) : ℝ), ?_, p186tBlock_sound b hok N hb1 hb2⟩
  have : 1 ≤ b.2.2.1 := by
    simp only [p186tBlockOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.1.2
  exact_mod_cast this

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186t_coreblk (N : ℕ) (h1 : 200 ≤ N) (h2 : N ≤ 32399) :
    ∃ Q : ℝ, 1 ≤ Q ∧
      1 / (∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree,
        1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q))) + Q / 3 + 3 ≤
      2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1) :=
  ABCarmichael.p186t_coreblk N h1 h2
