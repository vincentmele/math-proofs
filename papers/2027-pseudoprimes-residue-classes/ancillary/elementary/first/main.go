// Independent checks of the residue claims of Lemmas 7.10 to 7.12 and Remark 7.13 of the paper.
// Written from the paper and a working note only; the programs of the formalisation were not opened.
//
// Only residue conditions and cyclotomic values are computed. No pseudoprime, Carmichael
// number or candidate n is searched for, enumerated or tested, and no a^n mod n is computed over
// a range. Factorisations below are of cyclotomic values Phi_k(b) < 10^12 by trial division, and the
// checks on their prime factors are residue checks (p mod k, b mod p).
package main

import (
	"fmt"
	"math/big"
	"os"
	"sort"
	"strings"
)

var fails int

func check(name string, ok bool, detail string) {
	st := "PASS"
	if !ok {
		st = "FAIL"
		fails++
	}
	fmt.Printf("[%s] %s: %s\n", st, name, detail)
}

// control: a test that is expected to find a counterexample
func control(name string, found int, detail string) {
	st := "CONTROL FAILS AS IT MUST"
	if found == 0 {
		st = "CONTROL DID NOT FAIL (BAD)"
		fails++
	}
	fmt.Printf("[%s] %s: %d violations; %s\n", st, name, found, detail)
}

func mod(a, m int64) int64 {
	r := a % m
	if r < 0 {
		r += m
	}
	return r
}

func gcd(a, b int64) int64 {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// Jacobi symbol (a/n), n odd positive.
func jacobi(a, n int64) int {
	if n <= 0 || n%2 == 0 {
		panic("jacobi: n must be odd positive")
	}
	a = mod(a, n)
	res := 1
	for a != 0 {
		for a%2 == 0 {
			a /= 2
			r := n % 8
			if r == 3 || r == 5 {
				res = -res
			}
		}
		a, n = n, a
		if mod(a, 4) == 3 && mod(n, 4) == 3 {
			res = -res
		}
		a = mod(a, n)
	}
	if n == 1 {
		return res
	}
	return 0
}

func isPrime(n int64) bool {
	if n < 2 {
		return false
	}
	for d := int64(2); d*d <= n; d++ {
		if n%d == 0 {
			return false
		}
	}
	return true
}

func factor(n int64) map[int64]int {
	f := map[int64]int{}
	for d := int64(2); d*d <= n; d++ {
		for n%d == 0 {
			f[d]++
			n /= d
		}
	}
	if n > 1 {
		f[n]++
	}
	return f
}

// ---------- cyclotomic polynomials (exact, big coefficients) ----------

type poly []*big.Int // index = degree

func polyXnMinus1(n int) poly {
	p := make(poly, n+1)
	for i := range p {
		p[i] = big.NewInt(0)
	}
	p[0].SetInt64(-1)
	p[n].SetInt64(1)
	return p
}

// exact division by a monic polynomial
func polyDivMonic(a, b poly) poly {
	r := make(poly, len(a))
	for i := range a {
		r[i] = new(big.Int).Set(a[i])
	}
	db := len(b) - 1
	if b[db].Cmp(big.NewInt(1)) != 0 {
		panic("not monic")
	}
	q := make(poly, len(a)-db)
	for i := range q {
		q[i] = big.NewInt(0)
	}
	for i := len(a) - 1; i >= db; i-- {
		c := new(big.Int).Set(r[i])
		q[i-db] = c
		if c.Sign() != 0 {
			for j := 0; j <= db; j++ {
				t := new(big.Int).Mul(c, b[j])
				r[i-db+j].Sub(r[i-db+j], t)
			}
		}
	}
	for i := 0; i < db; i++ {
		if r[i].Sign() != 0 {
			panic("inexact division")
		}
	}
	return q
}

var cyc = map[int]poly{}

func phi(n int) poly {
	if p, ok := cyc[n]; ok {
		return p
	}
	p := polyXnMinus1(n)
	for d := 1; d < n; d++ {
		if n%d == 0 {
			p = polyDivMonic(p, phi(d))
		}
	}
	cyc[n] = p
	return p
}

func evalMod(p poly, b, m int64) int64 {
	M := big.NewInt(m)
	acc := int64(0)
	bb := mod(b, m)
	for i := len(p) - 1; i >= 0; i-- {
		c := new(big.Int).Mod(p[i], M).Int64()
		acc = mod(acc*bb+c, m)
	}
	return acc
}

func evalBig(p poly, b int64) *big.Int {
	acc := big.NewInt(0)
	B := big.NewInt(b)
	for i := len(p) - 1; i >= 0; i-- {
		acc.Mul(acc, B)
		acc.Add(acc, p[i])
	}
	return acc
}

func polyEq(a, b poly) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Cmp(b[i]) != 0 {
			return false
		}
	}
	return true
}

// p(-x)
func polyNegX(p poly) poly {
	r := make(poly, len(p))
	for i := range p {
		r[i] = new(big.Int).Set(p[i])
		if i%2 == 1 {
			r[i].Neg(r[i])
		}
	}
	return r
}

// p(x^k)
func polyCompPow(p poly, k int) poly {
	r := make(poly, (len(p)-1)*k+1)
	for i := range r {
		r[i] = big.NewInt(0)
	}
	for i := range p {
		r[i*k].Set(p[i])
	}
	return r
}

// direct geometric sum 1 + b + ... + b^(k-1) mod m (independent of the polynomial code)
func geomMod(b int64, k int, m int64) int64 {
	acc, pw := int64(0), int64(1)
	bb := mod(b, m)
	for i := 0; i < k; i++ {
		acc = mod(acc+pw, m)
		pw = mod(pw*bb, m)
	}
	return acc
}

func chi12(n int64) int {
	r := mod(n, 12)
	switch r {
	case 1, 11:
		return 1
	case 5, 7:
		return -1
	}
	return 0
}

var badSet = map[int64]bool{0: true, 3: true, 8: true, 11: true}

func good(b int64) bool    { return !badSet[mod(b, 12)] }
func negGood(b int64) bool { return !badSet[mod(-b, 12)] }

func primesIn(lo, hi int64) []int64 {
	var ps []int64
	for p := lo; p <= hi; p++ {
		if isPrime(p) {
			ps = append(ps, p)
		}
	}
	return ps
}

// ---------- Part A: cyclotomic residues ----------

func partA() {
	fmt.Println("== Part A: Lemma C, the table, the negative claims (cyclotomic values mod 12, 15)")

	// A0: Jacobi implementation against square tables for primes < 400
	{
		bad, tot := 0, 0
		for _, p := range primesIn(3, 400) {
			sq := map[int64]bool{}
			for x := int64(1); x < p; x++ {
				sq[x*x%p] = true
			}
			for a := int64(0); a < p; a++ {
				want := -1
				if a == 0 {
					want = 0
				} else if sq[a] {
					want = 1
				}
				tot++
				if jacobi(a, p) != want {
					bad++
				}
				if jacobi(a-3*p, p) != want {
					bad++
				}
			}
		}
		check("A0 Jacobi vs square tables", bad == 0, fmt.Sprintf("%d (a,p) pairs, p < 400 prime, plus a-3p; %d mismatches", tot, bad))
		// multiplicativity in n on composite odd n
		bad2, tot2 := 0, 0
		for n := int64(3); n < 600; n += 2 {
			f := factor(n)
			for a := int64(-30); a <= 30; a++ {
				w := 1
				for p, e := range f {
					for i := 0; i < e; i++ {
						w *= jacobi(a, p)
					}
				}
				tot2++
				if jacobi(a, n) != w {
					bad2++
				}
			}
		}
		check("A0' Jacobi multiplicative in n", bad2 == 0, fmt.Sprintf("%d pairs (a in [-30,30], odd n < 600); %d mismatches", tot2, bad2))
	}

	primesK := primesIn(5, 97)

	// A1: Lemma C for prime k >= 5 by the direct geometric sum, b in [-600, 600]
	{
		bad, tot := 0, 0
		dep := map[[2]int64]int64{}
		depBad := 0
		for b := int64(-600); b <= 600; b++ {
			for _, k := range primesK {
				v4 := geomMod(b, int(k), 4)
				v3 := geomMod(b, int(k), 3)
				var w4, w3 int64
				switch mod(b, 4) {
				case 0:
					w4 = 1
				case 1:
					w4 = mod(k, 4)
				case 2:
					w4 = 3
				case 3:
					w4 = 1
				}
				switch mod(b, 3) {
				case 0:
					w3 = 1
				case 1:
					w3 = mod(k, 3)
				case 2:
					w3 = 1
				}
				tot++
				if v4 != w4 || v3 != w3 {
					bad++
				}
				key := [2]int64{mod(b, 12), mod(k, 12)}
				v12 := geomMod(b, int(k), 12)
				if old, ok := dep[key]; ok && old != v12 {
					depBad++
				}
				dep[key] = v12
				// cross-check the polynomial route
				if v12 != evalMod(phi(int(k)), b, 12) {
					bad++
				}
			}
		}
		check("A1 Lemma C (prime k in [5,97], b in [-600,600])", bad == 0, fmt.Sprintf("%d pairs, %d mismatches", tot, bad))
		check("A1' Phi_k(b) mod 12 depends only on (b mod 12, k mod 12)", depBad == 0, fmt.Sprintf("%d classes seen, %d inconsistencies", len(dep), depBad))
		// control: k = 2 (Lemma C assumes k >= 5 prime): Phi_2(b) = b+1 must break the mod-4 rule at b = 3 mod 4
		cbad := 0
		for b := int64(-600); b <= 600; b++ {
			v4 := geomMod(b, 2, 4)
			if mod(b, 4) == 3 && v4 != 1 {
				cbad++
			}
		}
		control("A1c Lemma C's rule at k = 2", cbad, "b = 3 mod 4 gives Phi_2(b) = 0 mod 4, not 1")

		// A2: the table
		type row struct {
			ks  []int64
			val string
		}
		expected := func(b12 int64) (map[int64]bool, string) {
			b4, b3 := b12%4, b12%3
			switch {
			case b4 == 2 && (b3 == 0 || b3 == 2):
				return map[int64]bool{1: true, 5: true, 7: true, 11: true}, "7"
			case b4 == 2 && b3 == 1:
				return map[int64]bool{1: true, 7: true}, "7"
			case b4 == 1 && (b3 == 0 || b3 == 2):
				return map[int64]bool{7: true, 11: true}, "7"
			case b4 == 1 && b3 == 1:
				return map[int64]bool{5: true, 7: true}, "k"
			case (b4 == 0 || b4 == 3) && b3 == 1:
				return map[int64]bool{5: true, 11: true}, "5"
			}
			return map[int64]bool{}, "-"
		}
		tbad := 0
		var lines []string
		for b12 := int64(0); b12 < 12; b12++ {
			exp, val := expected(b12)
			got := map[int64]bool{}
			vals := []string{}
			for _, k12 := range []int64{1, 5, 7, 11} {
				v, ok := dep[[2]int64{b12, k12}]
				if !ok {
					tbad++
					continue
				}
				if chi12(v) == -1 {
					got[k12] = true
					vals = append(vals, fmt.Sprintf("k=%d:%d", k12, v))
					want := val
					if (val == "k" && v != k12) || (val != "k" && fmt.Sprint(v) != want) {
						tbad++
					}
				}
			}
			for k := range exp {
				if !got[k] {
					tbad++
				}
			}
			for k := range got {
				if !exp[k] {
					tbad++
				}
			}
			isGood := len(got) > 0
			if isGood != good(b12) {
				tbad++
			}
			lines = append(lines, fmt.Sprintf("b=%2d mod 12 good=%v chi12=-1 at %v", b12, isGood, vals))
		}
		for _, l := range lines {
			fmt.Println("    " + l)
		}
		check("A2 table of section 2.2 and 'good iff b mod 12 not in {0,3,8,11}'", tbad == 0, fmt.Sprintf("12 classes of b x 4 classes of k; %d disagreements", tbad))
		// control: a wrong table (swap the classes for b = 1 mod 4, b = 0,2 mod 3 to k = 1 mod 4) must disagree
		cw := 0
		for _, b12 := range []int64{9, 5} { // 9: (1 mod 4, 0 mod 3), 5: (1 mod 4, 2 mod 3)
			for _, k12 := range []int64{1, 5} { // k = 1 mod 4
				if chi12(dep[[2]int64{b12, k12}]) != -1 {
					cw++
				}
			}
		}
		control("A2c wrong table (k = 1 mod 4 for b = 1 mod 4, b != 1 mod 3)", cw, "those k give Phi_k(b) = 1 mod 12")
	}

	// A3: bad b, odd d >= 3: Phi_d(b) = 1 mod 12
	{
		tot, bad := 0, 0
		for b := int64(-600); b <= 600; b++ {
			if !badSet[mod(b, 12)] {
				continue
			}
			for d := 3; d <= 199; d += 2 {
				tot++
				if evalMod(phi(d), b, 12) != 1 {
					bad++
				}
			}
		}
		check("A3 Phi_d(b) = 1 mod 12 for b mod 12 in {0,3,8,11}, odd d in [3,199]", bad == 0, fmt.Sprintf("%d pairs (b in [-600,600]); %d exceptions", tot, bad))
		// exact cross-check for small |b|, d
		xb := 0
		xt := 0
		for b := int64(-24); b <= 24; b++ {
			for d := 1; d <= 60; d++ {
				e := evalBig(phi(d), b)
				for _, m := range []int64{12, 15, 60} {
					xt++
					if new(big.Int).Mod(e, big.NewInt(m)).Int64() != evalMod(phi(d), b, m) {
						xb++
					}
				}
			}
		}
		check("A3x modular Horner vs exact big-integer values", xb == 0, fmt.Sprintf("%d (b,d,m) triples, |b|<=24, d<=60, m in {12,15,60}; %d mismatches", xt, xb))
		// controls: good b must give exceptions; bad b with even d must give exceptions
		c1, c2 := 0, 0
		for b := int64(-600); b <= 600; b++ {
			for d := 3; d <= 61; d += 2 {
				if !badSet[mod(b, 12)] && evalMod(phi(d), b, 12) != 1 {
					c1++
				}
			}
			for d := 6; d <= 62; d += 4 { // d = 2*odd
				if badSet[mod(b, 12)] && evalMod(phi(d), b, 12) != 1 {
					c2++
				}
			}
		}
		control("A3c1 same claim for good b", c1, "odd d <= 61")
		control("A3c2 same claim for bad b and d = 2 * odd", c2, "d in {6,10,...,62}")
	}

	// A4: 5 | b, b != 1 mod 3, odd d >= 3: Phi_d(b) = 1 mod 15
	{
		tot, bad := 0, 0
		for b := int64(-600); b <= 600; b++ {
			if mod(b, 5) != 0 || mod(b, 3) == 1 {
				continue
			}
			for d := 3; d <= 199; d += 2 {
				tot++
				if evalMod(phi(d), b, 15) != 1 {
					bad++
				}
			}
		}
		check("A4 Phi_d(b) = 1 mod 15 for 5|b, b != 1 mod 3, odd d in [3,199]", bad == 0, fmt.Sprintf("%d pairs; %d exceptions", tot, bad))
		c1, c2 := 0, 0
		for b := int64(-600); b <= 600; b++ {
			for d := 3; d <= 61; d += 2 {
				if mod(b, 5) == 0 && mod(b, 3) == 1 && evalMod(phi(d), b, 15) != 1 {
					c1++
				}
				if mod(b, 5) != 0 && mod(b, 3) != 1 && evalMod(phi(d), b, 15) != 1 {
					c2++
				}
			}
		}
		control("A4c1 same claim with 5|b, b = 1 mod 3", c1, "")
		control("A4c2 same claim with 5 not dividing b", c2, fmt.Sprintf("e.g. Phi_5(7) mod 15 = %d", evalMod(phi(5), 7, 15)))
		// which b mod 60 can occur for sqf(a) = 5 and does some Phi_k(b) hit 3 mod 4 (so 31 mod 60)?
		hit := map[int64]bool{}
		for b := int64(5); b <= 600; b += 5 {
			if mod(b, 3) == 1 {
				continue
			}
			for _, k := range primesIn(5, 61) {
				hit[evalMod(phi(int(k)), b, 60)] = true
			}
		}
		keys := []int64{}
		for k := range hit {
			keys = append(keys, k)
		}
		sort.Slice(keys, func(i, j int) bool { return keys[i] < keys[j] })
		fmt.Printf("    (info) classes mod 60 of Phi_k(b), 5|b, b != 1 mod 3, prime k in [5,61]: %v\n", keys)
	}

	// A5: polynomial identities
	{
		bad, tot := 0, 0
		for d := 3; d <= 199; d += 2 {
			tot++
			if !polyEq(phi(2*d), polyNegX(phi(d))) {
				bad++
			}
		}
		for n := 4; n <= 400; n += 4 { // n = 2^t d with t >= 2: Phi_n(x) = Phi_{n/2}(x^2)
			tot++
			if !polyEq(phi(n), polyCompPow(phi(n/2), 2)) {
				bad++
			}
		}
		check("A5 Phi_2d(x) = Phi_d(-x) (odd d in [3,199]) and Phi_n(x) = Phi_{n/2}(x^2) (4 | n <= 400)", bad == 0, fmt.Sprintf("%d identities; %d failures", tot, bad))
		c := 0
		if !polyEq(phi(2), polyNegX(phi(1))) {
			c++
		}
		for d := 2; d <= 40; d += 2 {
			if !polyEq(phi(2*d), polyNegX(phi(d))) {
				c++
			}
		}
		control("A5c Phi_2d(x) = Phi_d(-x) for d = 1 and even d", c, "")
		sq := map[int64]bool{}
		for x := int64(0); x < 12; x++ {
			sq[mod(-x*x, 12)] = true
		}
		okSq := true
		for v := range sq {
			if !badSet[v] {
				okSq = false
			}
		}
		check("A6 -(square) mod 12 lies in {0,3,8,11}", okSq, fmt.Sprintf("-(x^2) mod 12 takes %d values", len(sq)))
	}

	// A7: Lemma Z+ and Lemma 7.9' on small cases, residue checks only, V = Phi_sk(b) < 10^12
	{
		nf, nv, bad, foundP := 0, 0, 0, 0
		for b := int64(2); b <= 60; b++ {
			for _, k := range primesIn(5, 41) {
				for _, s := range []int{1, 2} {
					if s == 1 && mod(b-1, k) == 0 {
						continue
					}
					if s == 2 && mod(b+1, k) == 0 {
						continue
					}
					V := evalBig(phi(s*int(k)), b)
					if V.Cmp(big.NewInt(1000000000000)) > 0 {
						continue
					}
					v := V.Int64()
					nv++
					f := factor(v)
					has57 := false
					for p := range f {
						nf++
						// ord_b(p) = s*k  <=>  p | b^{sk}-1 (true as p | Phi_sk(b) | b^{sk}-1) and
						// b mod p not of order dividing a proper divisor: for s=1: b != 1 mod p;
						// for s=2: b != 1, b != -1 mod p, and b^k = -1 (p | Phi_k(-b) | (-b)^k - 1, k odd).
						okp := mod(p-1, int64(s)*k) == 0 && mod(b, p) != 1
						if s == 2 {
							okp = okp && mod(b+1, p) != 0
						}
						if !okp {
							bad++
						}
						if mod(p, 12) == 5 || mod(p, 12) == 7 {
							has57 = true
						}
					}
					if chi12(v) == -1 && !has57 {
						bad++
					}
					if chi12(v) == -1 {
						foundP++
					}
				}
			}
		}
		check("A7 Lemma Z+ (p = 1 mod sk, b != +-1 mod p) and Euclid step (chi12(V) = -1 gives p = 5,7 mod 12)", bad == 0,
			fmt.Sprintf("%d values V = Phi_sk(b) < 10^12 (b in [2,60], prime k in [5,41], s in {1,2}, k not dividing b-+1), %d prime factors; %d with chi12(V) = -1; %d failures", nv, nf, foundP, bad))
		// control: k | b - 1 (Lemma Z+ excludes it): p = k divides Phi_k(b) with b = 1 mod p
		c := 0
		for _, bk := range [][2]int64{{11, 5}, {31, 5}, {8, 7}, {27, 13}} {
			v := evalBig(phi(int(bk[1])), bk[0]).Int64()
			if v%bk[1] == 0 && mod(bk[0], bk[1]) == 1 {
				c++
			}
		}
		control("A7c Lemma Z+ without k not dividing b-1", c, "b in {11,31,8,27}: k | Phi_k(b) and b = 1 mod k")
	}
}

// ---------- Part B: coverage counts a in [2, 10^5] ----------

const AMAX = 100000

func sqfPart(a int64) int64 {
	f := factor(a)
	s := int64(1)
	for p, e := range f {
		if e%2 == 1 {
			s *= p
		}
	}
	return s
}

func inB(a int64) bool {
	s := sqfPart(a)
	if !(s == 1 || s == 2 || (isPrime(s) && s%8 == 1)) {
		return false
	}
	for q := range factor(a) {
		if q == 2 || s%q == 0 {
			continue
		}
		if jacobi(s, q) != 1 {
			return false
		}
	}
	return true
}

func inBnoJacobi(a int64) bool {
	s := sqfPart(a)
	return s == 1 || s == 2 || (isPrime(s) && s%8 == 1)
}

func isCube(a int64) bool {
	for c := int64(1); c*c*c <= a; c++ {
		if c*c*c == a {
			return true
		}
	}
	return false
}

func partB() {
	fmt.Println("== Part B: coverage counts, a in [2, 100000]")
	// enumerate all representations a = b^e, b >= 2, e >= 1 (no primitive roots needed)
	oddCov := make([]bool, AMAX+1)
	r1good := make([]bool, AMAX+1)
	for b := int64(2); b <= AMAX; b++ {
		pw := b
		for e := 1; pw <= AMAX; e++ {
			if mod(b, 12) != 0 {
				oddCov[pw] = true
			}
			if good(b) || (e%2 == 0 && negGood(b)) {
				r1good[pw] = true
			}
			if pw > AMAX/b {
				break
			}
			pw *= b
		}
	}
	// second route: the primitive root b0
	prim := func(a int64) (int64, int) {
		best, be := a, 1
		for e := 2; e <= 17; e++ {
			r := int64(1)
			for {
				x := r + 1
				v := int64(1)
				over := false
				for i := 0; i < e; i++ {
					v *= x
					if v > a {
						over = true
						break
					}
				}
				if over {
					break
				}
				r = x
			}
			v := int64(1)
			for i := 0; i < e; i++ {
				v *= r
			}
			if v == a && r >= 2 {
				best, be = r, e
			}
		}
		return best, be
	}
	n := 0
	notOdd := 0
	var notOddList []int64
	oddMismatch := 0
	sq3, sq515, r1bad := 0, 0, 0
	var r1badList []int64
	nB, nBreach, nBnoJ200 := 0, 0, 0
	var B200 []int64
	var Bnot []int64
	impl := 0
	cubesNotOdd, cubesR1bad, cubesBnot := 0, 0, 0
	var cubesNotOddList, cubesR1badList, cubesBnotList []int64
	for a := int64(2); a <= AMAX; a++ {
		n++
		b0, _ := prim(a)
		if (mod(b0, 12) != 0) != oddCov[a] {
			oddMismatch++
		}
		if !oddCov[a] {
			notOdd++
			if len(notOddList) < 12 {
				notOddList = append(notOddList, a)
			}
			if isCube(a) {
				cubesNotOdd++
				cubesNotOddList = append(cubesNotOddList, a)
			}
		}
		if r1good[a] && !oddCov[a] {
			impl++
		}
		s := sqfPart(a)
		switch {
		case s == 3:
			sq3++
		case s == 5 || s == 15:
			sq515++
		default:
			if !r1good[a] {
				r1bad++
				if len(r1badList) < 16 {
					r1badList = append(r1badList, a)
				}
				if isCube(a) {
					cubesR1bad++
					if len(cubesR1badList) < 12 {
						cubesR1badList = append(cubesR1badList, a)
					}
				}
			}
		}
		if inB(a) {
			nB++
			if a <= 200 {
				B200 = append(B200, a)
			}
			if r1good[a] {
				nBreach++
			} else {
				if len(Bnot) < 16 {
					Bnot = append(Bnot, a)
				}
				if isCube(a) {
					cubesBnot++
					cubesBnotList = append(cubesBnotList, a)
				}
			}
		}
		if a <= 200 && inBnoJacobi(a) {
			nBnoJ200++
		}
	}
	fmt.Printf("    denominator: %d bases\n", n)
	check("B1 odd classes: not reached (no root b with 12 not dividing b) = 8,300", notOdd == 8300, fmt.Sprintf("%d; first %v", notOdd, notOddList))
	check("B1' enumeration of roots agrees with the primitive-root criterion b0 != 0 mod 12", oddMismatch == 0, fmt.Sprintf("%d mismatches", oddMismatch))
	check("B2 sqf(a) = 3: 182 bases; sqf(a) in {5,15}: 222", sq3 == 182 && sq515 == 222, fmt.Sprintf("%d and %d", sq3, sq515))
	check("B3 (R1)-bad among sqf(a) not in {3,5,15} = 32,957", r1bad == 32957, fmt.Sprintf("%d; first %v", r1bad, r1badList))
	check("B4 (R1)-good implies odd-covered", impl == 0, fmt.Sprintf("%d counterexamples", impl))
	want200 := []int64{2, 4, 8, 9, 16, 17, 25, 32, 36, 41, 49, 64, 68, 73, 81, 89, 97, 98, 100, 113, 121, 128, 137, 144, 164, 169, 193, 196}
	same := len(B200) == len(want200)
	if same {
		for i := range want200 {
			if B200[i] != want200[i] {
				same = false
			}
		}
	}
	check("B5 positive control: B up to 200 equals 269's list of 28", same, fmt.Sprintf("%d elements: %v", len(B200), B200))
	fmt.Printf("    (control) B without the Jacobi clause, up to 200: %d elements (note: 34)\n", nBnoJ200)
	if nBnoJ200 == len(B200) {
		fails++
		fmt.Println("[CONTROL DID NOT FAIL (BAD)] B5c")
	} else {
		fmt.Println("[CONTROL FAILS AS IT MUST] B5c dropping the Jacobi clause changes the list")
	}
	check("B6 |B cap [2,10^5]| = 4,115; (R1)-good in B = 3,477; not reached 638", nB == 4115 && nBreach == 3477 && nB-nBreach == 638,
		fmt.Sprintf("%d, %d, %d; first not reached %v", nB, nBreach, nB-nBreach, Bnot))
	fmt.Printf("    (extra) perfect cubes, for which 269's Lemma 7.9 with l = 3 is Dirichlet-only: among the odd-not-reached %d %v; among the (R1)-bad %d (first %v); among B not reached %d %v\n",
		cubesNotOdd, cubesNotOddList, cubesR1bad, cubesR1badList, cubesBnot, cubesBnotList)
	// controls for B: hand examples that must not be covered / covered
	c := 0
	if r1good[11] {
		c++
	}
	if oddCov[12] || oddCov[144] {
		c++
	}
	if !oddCov[2] || !r1good[2] {
		c++
	}
	check("B7 hand examples: 11 (R1)-bad, 12 and 144 odd-not-reached, 2 covered", c == 0, "")
	// must-fail control: a predicate that forgets 11 in the bad set must call some (R1)-bad base good
	badAlt := map[int64]bool{0: true, 3: true, 8: true}
	goodAlt := func(b int64) bool { return !badAlt[mod(b, 12)] }
	negGoodAlt := func(b int64) bool { return !badAlt[mod(-b, 12)] }
	r1alt := make([]bool, AMAX+1)
	for b := int64(2); b <= AMAX; b++ {
		pw := b
		for e := 1; pw <= AMAX; e++ {
			if goodAlt(b) || (e%2 == 0 && negGoodAlt(b)) {
				r1alt[pw] = true
			}
			if pw > AMAX/b {
				break
			}
			pw *= b
		}
	}
	alt := 0
	for a := int64(2); a <= AMAX; a++ {
		if !r1good[a] && r1alt[a] {
			alt++
		}
	}
	control("B8 (R1)-good with 11 dropped from the bad set", alt, "bases (R1)-bad that the wrong predicate calls good")
}

// ---------- Part C: the forcing classes ----------

func ordMod(a, n int64) int64 { // order of a modulo a tiny n (n <= 6 here), by iteration
	if n == 1 {
		return 1
	}
	x := mod(a, n)
	for k := int64(1); k <= n; k++ {
		if x == 1 {
			return k
		}
		x = mod(x*a, n)
	}
	return 0
}

func largestCoprime(n, a int64) int64 {
	r := n
	for p := range factor(a) {
		for r%p == 0 {
			r /= p
		}
	}
	return r
}

func partC() {
	fmt.Println("== Part C: the two forcing classes (residue conditions)")
	// a = 11, 14 mod 24
	{
		a, r, m := int64(11), int64(14), int64(24)
		g := gcd(r, m)
		ga := largestCoprime(g, a)
		l := ordMod(a, ga)
		h := gcd(l, m)
		i := mod(r-1, h) == 0
		ii := a%(g/ga) == 0
		// (iii): k = 14, k_{2a} = 7
		k := int64(14)
		k2a := largestCoprime(k, 2*a)
		iii := mod(k-r, m) == 0 && jacobi(a, k2a) == 1
		// (iii*): u in {1, 11}, beta = 7
		okStar := false
		for _, u := range []int64{1, 11} {
			G := g * u
			if gcd(u, m/g) != 1 {
				continue
			}
			// (G1) v_11(G) <= 1
			if G%121 == 0 {
				continue
			}
			lu := ordMod(a, largestCoprime(G, a))
			if lu%2 == 0 || gcd(G, lu) != 1 {
				continue
			}
			for beta := int64(1); beta < 1000; beta++ {
				if gcd(beta, 2*a) != 1 {
					continue
				}
				if mod(beta*u-r/g, m/g) == 0 && mod(beta*G-1, lu) == 0 && jacobi(a, beta) == 1 {
					okStar = true
					break
				}
			}
		}
		check("C1 a = 11, 14 mod 24: g=2, g_a=2, l=1, h=1, (i), (ii), (iii) with k=14, (iii*)", g == 2 && ga == 2 && l == 1 && h == 1 && i && ii && iii && okStar,
			fmt.Sprintf("g=%d g_a=%d l=%d h=%d (i)=%v (ii)=%v (iii)=%v (iii*)=%v", g, ga, l, h, i, ii, iii, okStar))
		// residue consequences for every n = 14 mod 24 (n mod 24*12 covers n/2 mod 12 and n mod 3)
		bad := 0
		tot := 0
		for n := int64(14); n < 14+24*36; n += 24 {
			tot++
			if (n-1)%2 == 0 || mod(n-1, 3) != 1 || n%3 == 0 || mod(n/2, 12) != 7 {
				bad++
			}
			for _, eps := range []int64{0, 1} { // N' = n / (2*11^eps) mod 12 = 7 * 11^-eps
				Np := int64(7)
				if eps == 1 {
					Np = mod(7*11, 12) // 11^-1 = 11 mod 12
				}
				if chi12(Np) != -1 {
					bad++
				}
			}
		}
		check("C2 n = 14 mod 24: n-1 odd, n-1 = 1 mod 3, 3 not | n, n/2 = 7 mod 12, N' = 5 or 7 mod 12", bad == 0, fmt.Sprintf("%d residues of n mod 864; %d failures", tot, bad))
		// control: 2 mod 24 gives n/2 = 1 mod 12 (no forcing)
		cc := 0
		for n := int64(2); n < 2+24*36; n += 24 {
			if mod(n/2, 12) == 1 {
				cc++
			}
		}
		control("C2c class 2 mod 24 does not force (n/2 = 1 mod 12)", cc, "")
		// refinements: r = 14 mod 24, r = 2 mod l' for l' in F; (i) and (iii*) with beta = 7 mod 12, 1 mod l', nonresidue mod 11
		for _, F := range [][]int64{{5}, {5, 7}, {5, 7, 13}, {7, 17, 19, 23}} {
			M := int64(24)
			for _, p := range F {
				M *= p
			}
			var rr int64
			for x := int64(14); ; x += 24 {
				ok := true
				for _, p := range F {
					if mod(x, p) != 2 {
						ok = false
					}
				}
				if ok {
					rr = x
					break
				}
			}
			g := gcd(rr, M)
			ga := largestCoprime(g, a)
			l := ordMod(a, ga)
			h := gcd(l, M)
			okI := mod(rr-1, h) == 0
			found := int64(0)
			for beta := int64(1); beta < 100*M; beta += 2 {
				if gcd(beta, 2*a) != 1 {
					continue
				}
				if mod(beta-rr/g, M/g) == 0 && jacobi(a, beta) == 1 {
					found = beta
					break
				}
			}
			nonres := found > 0 && jacobi(found, 11) == -1
			check(fmt.Sprintf("C3 refinement of 14 mod 24 by F=%v (r=%d mod %d)", F, rr, M), g == 2 && okI && found > 0 && nonres,
				fmt.Sprintf("g=%d (i)=%v beta=%d (11/beta)=1, (beta/11)=%d", g, okI, found, jacobi(found, 11)))
		}
		// 11 in F: r = 2 mod 11 breaks (iii*) (beta = 1 mod 11 forces (11/beta) = -1), r = 4 mod 11 keeps it
		for _, r11 := range []int64{2, 4} {
			M := int64(24 * 5 * 11)
			var rr int64
			for x := int64(14); ; x += 24 {
				if mod(x, 5) == 2 && mod(x, 11) == r11 {
					rr = x
					break
				}
			}
			g := gcd(rr, M)
			found := int64(0)
			for beta := int64(1); beta < 100*M; beta += 2 {
				if gcd(beta, 2*a) != 1 {
					continue
				}
				if mod(beta-rr/g, M/g) == 0 && jacobi(a, beta) == 1 {
					found = beta
					break
				}
			}
			n1 := mod(rr-1, 11)
			if r11 == 2 {
				cnt := 0
				if found == 0 {
					cnt = 1
				}
				control("C3'c F={5,11} with r = 2 mod 11: (iii*) fails", cnt, fmt.Sprintf("r=%d mod %d, g=%d", rr, M, g))
			} else {
				check("C3' F={5,11} with r = 4 mod 11 instead: g=2, (iii*) holds, n-1 = 3 mod 11", g == 2 && found > 0 && n1 == 3,
					fmt.Sprintf("r=%d mod %d beta=%d n-1 mod 11=%d", rr, M, found, n1))
			}
		}
		// control: 30 mod 72 fails (i) for a = 11
		g2 := gcd(30, 72)
		l2 := ordMod(11, largestCoprime(g2, 11))
		h2 := gcd(l2, 72)
		cf := 0
		if mod(30-1, h2) != 0 {
			cf = 1
		}
		control("C3c 30 mod 72 for a = 11 violates (i)", cf, fmt.Sprintf("g=%d l=%d h=%d", g2, l2, h2))
	}
	// a = 12, 15 mod 36
	{
		a, r, m := int64(12), int64(15), int64(36)
		g := gcd(r, m)
		ga := largestCoprime(g, a)
		l := ordMod(a, ga)
		h := gcd(l, m)
		okI := mod(r-1, h) == 0
		okII := a%(g/ga) == 0
		check("C4 a = 12, 15 mod 36: g=3, g_a=1, l=1, h=1, (i), (ii), g/g_a = 3 | 12", g == 3 && ga == 1 && l == 1 && h == 1 && okI && okII,
			fmt.Sprintf("g=%d g_a=%d l=%d h=%d", g, ga, l, h))
		bad, tot := 0, 0
		for n := int64(15); n < 15+36*48; n += 36 {
			tot++
			q := n / 3
			if n%9 == 0 && false {
				bad++
			}
			if mod(n, 4) != 3 || mod(n-1, 36) != 14 || mod(q, 12) != 5 || gcd(q, 6) != 1 {
				bad++
			}
			// v2(n-1) = 1 and 3 does not divide n-1
			if (n-1)%4 == 0 || (n-1)%3 == 0 {
				bad++
			}
		}
		check("C5 n = 15 mod 36: n = 3 mod 4, n-1 = 14 mod 36 (v2 = 1, 3 not | n-1), n/3 = 5 mod 12", bad == 0, fmt.Sprintf("%d residues; %d failures", tot, bad))
		// (12/p) = -1 for p = 5 mod 12, +1 check for p = 7 mod 12 is not claimed; residue check over primes < 20000
		b5, n5, n7, b7 := 0, 0, 0, 0
		n111, pos111 := 0, 0
		for _, p := range primesIn(5, 20000) {
			switch mod(p, 12) {
			case 5:
				n5++
				if jacobi(12, p) != -1 {
					b5++
				}
			case 7:
				// (12/p) = -1 here too; allowed, since then v2(l_12(p)) = v2(p-1) = 1 <= 1
				n7++
				if jacobi(12, p) != -1 {
					b7++
				}
			case 1, 11:
				n111++
				if jacobi(12, p) != -1 {
					pos111++
				}
			}
		}
		// refinements of 15 mod 36 by r = 2 mod l' keep g = 3, g_a = 1, (i), (ii), n/3 = 5 mod 12
		for _, F := range [][]int64{{5}, {5, 7}, {5, 7, 11, 13}} {
			M := int64(36)
			for _, p := range F {
				M *= p
			}
			var rr int64
			for x := int64(15); ; x += 36 {
				ok := true
				for _, p := range F {
					if mod(x, p) != 2 {
						ok = false
					}
				}
				if ok {
					rr = x
					break
				}
			}
			g := gcd(rr, M)
			ga := largestCoprime(g, a)
			l := ordMod(a, ga)
			h := gcd(l, M)
			okR := g == 3 && ga == 1 && mod(rr-1, h) == 0 && a%(g/ga) == 0 && mod(rr/3, 12) == 5
			for _, p := range F {
				if mod(rr-1, p) == 0 {
					okR = false
				}
			}
			check(fmt.Sprintf("C7 refinement of 15 mod 36 (a=12) by F=%v", F), okR, fmt.Sprintf("r=%d mod %d g=%d", rr, M, g))
		}
		check("C6 (12/p) = -1 for every prime p = 5 mod 12 below 20000", b5 == 0, fmt.Sprintf("%d primes; %d exceptions", n5, b5))
		fmt.Printf("    (info) (12/p) = -1 also for the %d primes p = 7 mod 12 below 20000 (%d exceptions): consistent, v2(p-1) = 1\n", n7, b7)
		control("C6c the claim (12/p) = -1 for p = 1, 11 mod 12", pos111, fmt.Sprintf("%d primes p = 1, 11 mod 12", n111))
	}
}

// ---------- Part D: the groups mod 60 ----------

func chi54exp(u int64) int { // chi_{5,4}(u) = i^k with 2^k = u mod 5 (2 generates (Z/5)^*)
	x := int64(1)
	for k := 0; k < 4; k++ {
		if x == mod(u, 5) {
			return k
		}
		x = x * 2 % 5
	}
	return -1
}

func partD() {
	fmt.Println("== Part D: ker chi_a / H modulo 60 for sqf(a) = 5 and 15")
	units := []int64{}
	for u := int64(1); u < 60; u++ {
		if gcd(u, 60) == 1 {
			units = append(units, u)
		}
	}
	for _, s := range []int64{5, 15} {
		chia := func(u int64) int { return jacobi(s, u) } // u odd positive < 60, prime to s
		R1 := func(u int64) bool { return (mod(u, 3) == 1) == (mod(u, 4) == 1) }
		R2 := func(u int64) bool { return (mod(u, 5) == 1) == (mod(u, 4) == 1) }
		var ker, H []int64
		for _, u := range units {
			if chia(u) == 1 {
				ker = append(ker, u)
				if R1(u) && R2(u) {
					H = append(H, u)
				}
			}
		}
		inH := map[int64]bool{}
		for _, u := range H {
			inH[u] = true
		}
		// H a subgroup?
		sub := true
		for _, x := range H {
			for _, y := range H {
				if !inH[x*y%60] {
					sub = false
				}
			}
		}
		// quotient structure: orders of elements of ker modulo H
		maxOrd := 0
		for _, u := range ker {
			x := u
			o := 1
			for !inH[x] {
				x = x * u % 60
				o++
			}
			if o > maxOrd {
				maxOrd = o
			}
		}
		q := len(ker) / len(H)
		kind := "other"
		if q == 4 && maxOrd == 2 {
			kind = "Klein four"
		} else if q == 4 && maxOrd == 4 {
			kind = "cyclic of order 4"
		}
		want := "Klein four"
		if s == 15 {
			want = "cyclic of order 4"
		}
		check(fmt.Sprintf("D1 sqf(a)=%d: |ker chi_a|=%d, H=%v subgroup=%v, quotient %s", s, len(ker), H, sub, kind), sub && kind == want, "note: "+want)
		// psi = (./3) chi_{5,4}: exponent of i
		psiExp := func(u int64) int {
			e := chi54exp(u)
			if jacobi(u, 3) == -1 {
				e += 2
			}
			return e % 4
		}
		trivH := true
		for _, u := range H {
			if psiExp(u) != 0 {
				trivH = false
			}
		}
		if s == 5 {
			check("D2 psi = (./3)chi_{5,4} trivial on H; psi(19) = psi(11) = -1 (T7 = 19, T11 = 11 mod 60)", trivH && psiExp(19) == 2 && psiExp(11) == 2,
				fmt.Sprintf("psi exponents (i^e): 19 -> %d, 11 -> %d, 29 -> %d", psiExp(19), psiExp(11), psiExp(29)))
			// T7 and T11 classes
			t7, t11 := []int64{}, []int64{}
			for _, u := range units {
				if mod(u, 12) == 7 && mod(u, 5) == 4 {
					t7 = append(t7, u)
				}
				if mod(u, 12) == 11 && mod(u, 5) == 1 {
					t11 = append(t11, u)
				}
			}
			check("D3 sqf 5: T7 = {19}, T11 = {11} mod 60", len(t7) == 1 && t7[0] == 19 && len(t11) == 1 && t11[0] == 11, fmt.Sprintf("%v %v", t7, t11))
			// every u = 1 mod 15 has psi = 1
			ok := true
			for _, u := range units {
				if mod(u, 15) == 1 && psiExp(u) != 0 {
					ok = false
				}
			}
			check("D4 psi(u) = 1 for every unit u = 1 mod 15", ok, "so psi is trivial on every Phi_d(b) of A4")
			// the coset of 31 (= 1 mod 15, 3 mod 4): which (R1),(R2) fail?
			fmt.Printf("    (info) u = 31: chi_a=%d (R1)=%v (R2)=%v, i.e. the coset of T7*T11 = 209 = %d mod 60: (R1)=%v (R2)=%v\n",
				chia(31), R1(31), R2(31), 209%60, R1(29), R2(29))
		} else {
			// sqf 15: every unit u = 1 mod 15 in ker chi_a is = 1 mod 4 (so = 1 mod 60)
			only := []int64{}
			for _, u := range ker {
				if mod(u, 15) == 1 {
					only = append(only, u)
				}
			}
			check("D5 sqf 15: the units = 1 mod 15 in ker chi_a", len(only) == 1 && only[0] == 1, fmt.Sprintf("%v", only))
		}
	}
}

// ---------- Part E: the worked example ----------

func partE() {
	fmt.Println("== Part E: the worked example (a = 2, class 15 mod 36)")
	ok := isPrime(8191) && isPrime(8219) && 8191%12 == 7 && 8219%12 == 11 && (8191*8219)%12 == 5
	least := int64(0)
	for p := int64(8192); ; p++ {
		if p%12 == 11 && isPrime(p) {
			least = p
			break
		}
	}
	check("E1 8191, 8219 prime; = 7, 11 mod 12; D = 5 mod 12; 8219 least prime = 11 mod 12 above 8191", ok && least == 8219, fmt.Sprintf("least = %d", least))
	f := factor(8218)
	keys := []string{}
	for p, e := range f {
		keys = append(keys, fmt.Sprintf("%d^%d", p, e))
	}
	sort.Strings(keys)
	// whatever l_2(8219) is, it divides 8218; so l* divides lcm(2,13,8218) = 2*7*13*587
	L := int64(2 * 7 * 13 * 587)
	gs := int64(3) * 8191 * 8219
	check("E2 h* = gcd(l*,36) = 2 and gcd(l*, g*) = 1 for every divisor structure of l_2(8219) | 8218",
		gcd(8218, 36) == 2 && gcd(L, gs) == 1 && 13*8218 == 106834 && jacobi(2, 8219) == -1,
		fmt.Sprintf("8218 = %s; (2/8219) = %d so l_2(8219) is even; gcd(8218,36)=%d; gcd(106834, g*)=%d", strings.Join(keys, "*"), jacobi(2, 8219), gcd(8218, 36), gcd(L, gs)))
	fmt.Println("    (not computed) l_2(8219) itself: not needed for h* or gcd(l*, g*); l_2(8191) = 13 because 8191 = 2^13 - 1, 13 prime, 2 != 1 mod 8191")
}

func main() {
	partA()
	partB()
	partC()
	partD()
	partE()
	fmt.Printf("== total failures (checks failed or controls that did not fail): %d\n", fails)
	if fails != 0 {
		os.Exit(1)
	}
}
