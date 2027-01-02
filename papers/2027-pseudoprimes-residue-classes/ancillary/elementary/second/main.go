// Coverage counts of the Lean base predicates of lean/exist/ (stages 2a and 3), for 2 <= a <= 10^5.
// Each predicate is transcribed literally from PWExist3Statement.lean (namespace PW3):
//   OddCovered a  := ∃ b e, 2 ≤ b ∧ 0 < e ∧ b^e = a ∧ b % 12 ≠ 0
//   R1Good a      := ∃ b e, 2 ≤ b ∧ 0 < e ∧ b^e = a ∧ ((b%12 ∉ {0,3,8,11}) ∨ (Even e ∧ b%12 ∉ {0,1,4,9}))
//   EvenCovered a := (∃ c, a = 3c²) ∨ (R1Good a ∧ ¬(∃ c, a = 5c²) ∧ ¬(∃ c, a = 15c²))
//   sqfPart a     := ∏_{p ∣ a, v_p(a) odd} p
//   BaseCondition a := (s = 1 ∨ s = 2 ∨ (s prime ∧ s % 8 = 1)) ∧ ∀ q prime, q odd, q ∣ a, q ∤ s → jacobiSym s q = 1
// Residue arithmetic only (factorisation by trial division, Legendre symbols); no pseudoprime is searched for or tested.
// Written for the review of the formal statements; it does not reuse the other programs.
package main

import (
	"fmt"
	"os"
)

const N = 100000

func ipow(b, e int) (int, bool) { // b^e, false on exceeding N
	r := 1
	for i := 0; i < e; i++ {
		r *= b
		if r > N {
			return r, false
		}
	}
	return r, true
}

// all representations a = b^e with b >= 2, e >= 1
func reps(a int) [][2]int {
	var out [][2]int
	for e := 1; e <= 17; e++ {
		// integer e-th root by search around float estimate, exact check
		for b := 2; ; b++ {
			v, ok := ipow(b, e)
			if !ok || v > a {
				break
			}
			if v == a {
				out = append(out, [2]int{b, e})
				break
			}
			if e == 1 {
				// b^1 = a only at b = a: jump
				b = a - 1
			}
		}
	}
	return out
}

func inSet(x int, s []int) bool {
	for _, y := range s {
		if x == y {
			return true
		}
	}
	return false
}

type pred struct {
	first12 []int // bad residues for the first disjunct
	second  bool  // use the second disjunct
}

func r1good(a int, pr pred) bool {
	for _, be := range reps(a) {
		b, e := be[0], be[1]
		if !inSet(b%12, pr.first12) {
			return true
		}
		if pr.second && e%2 == 0 && !inSet(b%12, []int{0, 1, 4, 9}) {
			return true
		}
	}
	return false
}

func oddCovered(a int) bool {
	for _, be := range reps(a) {
		if be[0]%12 != 0 {
			return true
		}
	}
	return false
}

func isSq(x int) bool {
	if x < 0 {
		return false
	}
	r := 0
	for r*r < x {
		r++
	}
	return r*r == x
}

func kSq(a, k int) bool { return a%k == 0 && isSq(a/k) } // ∃ c, a = k c²

func factor(a int) map[int]int {
	f := map[int]int{}
	for p := 2; p*p <= a; p++ {
		for a%p == 0 {
			f[p]++
			a /= p
		}
	}
	if a > 1 {
		f[a]++
	}
	return f
}

func isPrime(n int) bool {
	if n < 2 {
		return false
	}
	for p := 2; p*p <= n; p++ {
		if n%p == 0 {
			return false
		}
	}
	return true
}

func powmod(b, e, m int) int {
	r := 1 % m
	b %= m
	for e > 0 {
		if e&1 == 1 {
			r = r * b % m
		}
		b = b * b % m
		e >>= 1
	}
	return r
}

// Legendre symbol (s/q) for an odd prime q, by Euler's criterion
func legendre(s, q int) int {
	s %= q
	if s == 0 {
		return 0
	}
	if powmod(s, (q-1)/2, q) == 1 {
		return 1
	}
	return -1
}

// Jacobi symbol by the reciprocity algorithm (independent route, used as a cross-check)
func jacobi(a, n int) int {
	a %= n
	t := 1
	for a != 0 {
		for a%2 == 0 {
			a /= 2
			r := n % 8
			if r == 3 || r == 5 {
				t = -t
			}
		}
		a, n = n, a
		if a%4 == 3 && n%4 == 3 {
			t = -t
		}
		a %= n
	}
	if n == 1 {
		return t
	}
	return 0
}

var jacMismatch int

func baseCondition(a int, withJacobi bool) bool {
	f := factor(a)
	s := 1
	for p, v := range f {
		if v%2 == 1 {
			s *= p
		}
	}
	if !(s == 1 || s == 2 || (isPrime(s) && s%8 == 1)) {
		return false
	}
	if !withJacobi {
		return true
	}
	for q := range f {
		if q%2 == 1 && s%q != 0 {
			l := legendre(s, q)
			if l != jacobi(s, q) {
				jacMismatch++
			}
			if l != 1 {
				return false
			}
		}
	}
	return true
}

func main() {
	lit := pred{first12: []int{0, 3, 8, 11}, second: true}
	firstOnly := pred{first12: []int{0, 3, 8, 11}, second: false}
	wrong := pred{first12: []int{0, 3, 8}, second: true} // must-fail control: 11 dropped from the bad set
	var nOdd, nR1, nR1first, nR1wrong, nEven, nOddEven, nB, nBR1, nBnoJ, nSqf3, nSqf515, nRest, nRestBad, n12 int
	var nOdd12 int
	var evenNotOdd []int
	var b200 []int
	mismatchFirst := 0
	for a := 2; a <= N; a++ {
		oc := oddCovered(a)
		r1 := r1good(a, lit)
		r1f := r1good(a, firstOnly)
		r1w := r1good(a, wrong)
		s3 := kSq(a, 3)
		s5 := kSq(a, 5)
		s15 := kSq(a, 15)
		ec := s3 || (r1 && !s5 && !s15)
		bc := baseCondition(a, true)
		if oc {
			nOdd++
		}
		if a%12 == 0 {
			n12++
			if oc {
				nOdd12++
			}
		}
		if r1 {
			nR1++
		}
		if r1f {
			nR1first++
		}
		if r1 != r1f {
			mismatchFirst++
		}
		if r1w {
			nR1wrong++
		}
		if ec {
			nEven++
		}
		if oc && ec {
			nOddEven++
		}
		if ec && !oc {
			evenNotOdd = append(evenNotOdd, a)
		}
		if bc {
			nB++
			if r1 {
				nBR1++
			}
			if a <= 200 {
				b200 = append(b200, a)
			}
		}
		if baseCondition(a, false) && a <= 200 {
			nBnoJ++
		}
		if s3 {
			nSqf3++
		} else if s5 || s15 {
			nSqf515++
		} else {
			nRest++
			if !r1 {
				nRestBad++
			}
		}
		// R1Good implies OddCovered (both disjuncts exclude b ≡ 0 mod 12)
		if r1 && !oc {
			fmt.Println("R1Good without OddCovered at", a)
		}
		// BaseCondition and R1Good imply EvenCovered (BaseCondition excludes sqf 5, 15)
		if bc && r1 && !ec {
			fmt.Println("BaseCondition ∧ R1Good without EvenCovered at", a)
		}
	}
	fmt.Printf("bases 2..%d: %d\n", N, N-1)
	fmt.Printf("OddCovered: %d   (12 | a: %d, of which OddCovered: %d; 12 ∤ a: %d)\n", nOdd, n12, nOdd12, N-1-n12)
	fmt.Printf("R1Good (literal): %d; first disjunct only: %d; bases where they differ: %d\n", nR1, nR1first, mismatchFirst)
	fmt.Printf("control (must differ): R1Good with 11 dropped from the bad set: %d\n", nR1wrong)
	fmt.Printf("sqf(a) = 3 (a = 3c²): %d; sqf(a) in {5,15}: %d; rest: %d; R1-bad among the rest: %d; R1-good among the rest: %d\n",
		nSqf3, nSqf515, nRest, nRestBad, nRest-nRestBad)
	fmt.Printf("EvenCovered: %d\n", nEven)
	fmt.Printf("OddCovered ∧ EvenCovered: %d   (EvenCovered but not OddCovered: %d; first: %v)\n", nOddEven, len(evenNotOdd), first(evenNotOdd, 12))
	fmt.Printf("BaseCondition: %d; BaseCondition ∧ R1Good: %d\n", nB, nBR1)
	fmt.Printf("positive control: BaseCondition up to 200 (%d): %v\n", len(b200), b200)
	fmt.Printf("must-fail control: BaseCondition without its Jacobi clause up to 200: %d\n", nBnoJ)
	fmt.Printf("Legendre (Euler) vs Jacobi (reciprocity) mismatches: %d\n", jacMismatch)
	// spot values used by the Lean controls
	for _, a := range []int{2, 3, 5, 11, 12, 15, 16, 144} {
		fmt.Printf("a=%d: OddCovered %v, R1Good %v, EvenCovered %v, BaseCondition %v\n", a, oddCovered(a), r1good(a, lit),
			kSq(a, 3) || (r1good(a, lit) && !kSq(a, 5) && !kSq(a, 15)), baseCondition(a, true))
	}
	if jacMismatch != 0 {
		os.Exit(1)
	}
}

func first(x []int, k int) []int {
	if len(x) < k {
		return x
	}
	return x[:k]
}
