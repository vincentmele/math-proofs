import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWRes1
import PWNec

namespace PomeranceWagstaffBases

open PomeranceWagstaff in
theorem necessity :
    ∀ a r m n : ℕ, 2 ≤ a → 0 < m → n ≡ r [MOD m] → IsPseudoprime a n → PWConditions a r m := by
  intro a r m n ha hm hnr hn
  obtain ⟨hH, hG⟩ := PW2a.necessity ha hm hnr hn
  show CondH a r m ∧ CondG a r m ∧ CondJacobi a r m
  refine ⟨hH, hG, fun hev => ?_⟩
  have hnev : Even n := by
    have h2 : 2 ∣ Nat.gcd n m := by rw [hnr.gcd_eq]; exact even_iff_two_dvd.mp hev
    exact even_iff_two_dvd.mpr (h2.trans (Nat.gcd_dvd_left n m))
  have hn0 : n ≠ 0 := by have := hn.1; omega
  refine ⟨n, by have := hn.1; omega, hnr, ?_⟩
  obtain ⟨hd, hcop⟩ := PW2a.cp_dvd_self (a := 2 * a) hn0
  exact PW5.jac_divisor_one ha hn hnev _ hd hcop

end PomeranceWagstaffBases
