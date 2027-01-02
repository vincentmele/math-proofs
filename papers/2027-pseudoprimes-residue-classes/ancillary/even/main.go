// Even classes: residue and identity checks for Proposition 4.1*, Lemma R*, Lemma 18+*,
// condition (iii*) and the base-3 obstruction. No pseudoprime or Carmichael number is enumerated:
// every check is on residue classes, Jacobi symbols, multiplicative orders of a fixed base modulo
// small primes, or on named integers (286, 130, 26).
//
// Usage: even <check>   with check in {symbols, tau, lemma32, lemmaR, identities, census, auxprimes, all}
package main

import (
	"fmt"
	"math/big"
	"os"
	"sort"
)

// ---------- elementary number theory ----------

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

func lcm(a, b int64) int64 { return a / gcd(a, b) * b }

// crt: x = a1 mod m1, x = a2 mod m2; returns (x mod lcm, lcm, ok)
func crt(a1, m1, a2, m2 int64) (int64, int64, bool) {
	g := gcd(m1, m2)
	if mod(a1-a2, g) != 0 {
		return 0, 0, false
	}
	l := m1 / g * m2
	m2g := m2 / g
	t := int64(0)
	if m2g > 1 {
		t = mod(mod((a2-a1)/g, m2g)*inv(mod(m1/g, m2g), m2g), m2g)
	}
	return mod(a1+m1*t, l), l, true
}

func mod(a, m int64) int64 {
	r := a % m
	if r < 0 {
		r += m
	}
	return r
}

func powmod(b, e, m int64) int64 {
	if m == 1 {
		return 0
	}
	r := int64(1)
	b = mod(b, m)
	for e > 0 {
		if e&1 == 1 {
			r = r * b % m
		}
		b = b * b % m
		e >>= 1
	}
	return r
}

func inv(a, m int64) int64 {
	// extended Euclid; assumes gcd(a,m)=1
	a = mod(a, m)
	if m == 1 {
		return 0
	}
	t, newt := int64(0), int64(1)
	r, newr := m, a
	for newr != 0 {
		q := r / newr
		t, newt = newt, t-q*newt
		r, newr = newr, r-q*newr
	}
	if r != 1 {
		panic(fmt.Sprintf("no inverse of %d mod %d", a, m))
	}
	return mod(t, m)
}

// jacobi(a, n) for odd n > 0.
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
		if a%4 == 3 && n%4 == 3 {
			res = -res
		}
		a = a % n
	}
	if n == 1 {
		return res
	}
	return 0
}

func factor(n int64) map[int64]int {
	f := map[int64]int{}
	for p := int64(2); p*p <= n; p++ {
		for n%p == 0 {
			f[p]++
			n /= p
		}
	}
	if n > 1 {
		f[n]++
	}
	return f
}

func primesOf(n int64) []int64 {
	f := factor(n)
	ps := []int64{}
	for p := range f {
		ps = append(ps, p)
	}
	sort.Slice(ps, func(i, j int) bool { return ps[i] < ps[j] })
	return ps
}

func sqf(n int64) int64 {
	f := factor(n)
	s := int64(1)
	for p, e := range f {
		if e%2 == 1 {
			s *= p
		}
	}
	return s
}

func isSquare(n int64) bool { return sqf(n) == 1 }

func isPrime(n int64) bool {
	if n < 2 {
		return false
	}
	for p := int64(2); p*p <= n; p++ {
		if n%p == 0 {
			return false
		}
	}
	return true
}

// multiplicative order of a modulo n (gcd(a,n)=1), n>=1
func ord(a, n int64) int64 {
	if n == 1 {
		return 1
	}
	// lambda via factorisation
	lam := int64(1)
	for p, e := range factor(n) {
		var l int64
		pe := int64(1)
		for i := 0; i < e; i++ {
			pe *= p
		}
		if p == 2 {
			if e == 1 {
				l = 1
			} else if e == 2 {
				l = 2
			} else {
				l = pe / 4
			}
		} else {
			l = pe / p * (p - 1)
		}
		lam = lcm(lam, l)
	}
	o := lam
	for p := range factor(lam) {
		for o%p == 0 && powmod(a, o/p, n) == 1 {
			o /= p
		}
	}
	if powmod(a, o, n) != 1 {
		panic("ord")
	}
	return o
}

// largest divisor of n coprime to a
func coprimePart(n, a int64) int64 {
	for {
		d := gcd(n, a)
		if d == 1 {
			return n
		}
		n /= d
	}
}

// chi_a(c): (a/c) for c odd positive coprime to a (the Kronecker character mod 4a).
func chi(a, c int64) int {
	if isSquare(a) {
		return 1
	}
	return jacobi(a, c)
}

// ---------- check 1: symbols (periodicity of (a/.) mod 4a, evenness) ----------

func checkSymbols() {
	fmt.Println("[1] Jacobi symbol (a/n) for odd n>0: periodic mod 4a, and (a/n)=1 for n = -1 mod 4a")
	bad := 0
	tested := 0
	for a := int64(2); a <= 200; a++ {
		for c := int64(1); c < 4*a; c += 2 {
			if gcd(c, a) != 1 {
				continue
			}
			j0 := jacobi(a, c)
			for t := int64(1); t <= 6; t++ {
				tested++
				if jacobi(a, c+4*a*t) != j0 {
					bad++
				}
			}
		}
		if jacobi(a, 4*a-1) != 1 {
			bad++
			fmt.Println("  chi(-1) != 1 for a =", a)
		}
	}
	fmt.Printf("  a<=200: %d comparisons, %d failures (must be 0)\n", tested, bad)
	// control that must fail: period 2a instead of 4a
	ctl := 0
	for a := int64(2); a <= 200; a++ {
		if isSquare(a) {
			continue
		}
		for c := int64(1); c < 2*a; c += 2 {
			if gcd(c, a) != 1 {
				continue
			}
			if jacobi(a, c) != jacobi(a, c+2*a) {
				ctl++
			}
		}
	}
	fmt.Printf("  control (period 2a instead of 4a): %d mismatches (must be > 0)\n", ctl)
}

// ---------- check 2: tau_N (the odd lift of m^{-1} mod N/2) ----------

func tauN(m, N int64) int64 {
	// N odd: m^{-1} mod N. N = 2 mod 4: the odd residue mod N that is m^{-1} mod N/2.
	if N%2 == 1 {
		return inv(m, N)
	}
	if N%4 != 2 {
		panic("tauN: 4 | N")
	}
	h := N / 2
	t := inv(m, h)
	if t%2 == 0 {
		t += h
	}
	return mod(t, N)
}

func checkTau() {
	fmt.Println("[2] tau_N for m even: Y = tau_N (mod N) iff mY = 1 (mod N/(N,2)) for odd Y; compatibility N1|N2")
	bad, tested, comp := 0, 0, 0
	ctlHits := 0
	for m := int64(2); m <= 60; m += 2 {
		mo := m
		for mo%2 == 0 {
			mo /= 2
		}
		var Ns []int64
		for N := int64(1); N <= 600; N++ {
			if N%4 == 0 || gcd(N/gcd(N, 2), m) != 1 {
				continue
			}
			Ns = append(Ns, N)
		}
		for _, N := range Ns {
			t := tauN(m, N)
			h := N / gcd(N, 2)
			for Y := int64(1); Y < N || (N == 1 && Y == 1); Y += 2 {
				tested++
				lhs := mod(Y, N) == t
				rhs := mod(m*Y, h) == 1%h
				if lhs != rhs {
					bad++
				}
				if N == 1 {
					break
				}
			}
			// control: even lift (only when N even) never matches an odd Y
			if N%2 == 0 {
				te := inv(m, N/2)
				if te%2 == 1 {
					te += N / 2
				}
				for Y := int64(1); Y < N; Y += 2 {
					if mod(Y, N) == mod(te, N) {
						ctlHits++
					}
				}
			}
		}
		for _, N1 := range Ns {
			for _, N2 := range Ns {
				if N2%N1 == 0 && N2 <= 600 {
					comp++
					if mod(tauN(m, N2), N1) != tauN(m, N1) {
						bad++
					}
				}
			}
		}
	}
	fmt.Printf("  m even <= 60, N <= 600, 4 not | N: %d residue tests, %d compatibility tests, %d failures (must be 0)\n", tested, comp, bad)
	fmt.Printf("  control (even lift): %d odd Y match (must be 0, i.e. the even lift is never hit by an odd product)\n", ctlHits)
}

// ---------- check 3: Lemma 3.2* residue claim ----------

func sieve(n int) []bool {
	c := make([]bool, n+1)
	c[0], c[1] = true, true
	for i := 2; i*i <= n; i++ {
		if !c[i] {
			for j := i * i; j <= n; j += i {
				c[j] = true
			}
		}
	}
	return c
}

func checkLemma32() {
	fmt.Println("[3] Lemma 3.2*: every prime q = -1 (mod 8m) has (m/q) = 1; m <= 400, q < 4*10^6")
	const Q = 4000000
	comp := sieve(Q)
	bad, tested := 0, 0
	for m := int64(1); m <= 400; m++ {
		for q := 8*m - 1; q < Q; q += 8 * m {
			if comp[q] || q <= m {
				continue
			}
			tested++
			if jacobi(m, q) != 1 {
				bad++
			}
		}
	}
	fmt.Printf("  %d pairs (m,q), %d with (m/q) != 1 (must be 0)\n", tested, bad)
	// control: for m = 2 m' (m' odd), primes q = -1 mod 4m' (Larsen's class for m', no condition mod 8)
	ctl, ctlT := 0, 0
	for m := int64(2); m <= 400; m += 4 { // m = 2 mod 4, so m = 2 m' with m' odd
		mp := m / 2
		for q := 4*mp - 1; q < Q; q += 4 * mp {
			if comp[q] || q <= m {
				continue
			}
			ctlT++
			if jacobi(m, q) != 1 {
				ctl++
			}
		}
	}
	fmt.Printf("  control (m = 2 mod 4, primes q = -1 mod 4(m/2) only): %d of %d have (m/q) = -1 (must be > 0)\n", ctl, ctlT)
}

// ---------- check 4: Lemma R* ----------

type rres struct {
	pairs, alphas, ok, viol, violOK int
	needK3                          int
}

func checkLemmaR() {
	fmt.Println("[4] Lemma R*: for 4a | q, a unit alpha with chi(alpha)=1 and (1),(2) is a product of k in {2,3} units")
	fmt.Println("    a_i = 3 mod 4, a_i != 1 mod every odd prime of q, chi(a_i) = 1; violators of (1) or (2) are")
	fmt.Println("    products of no k <= 4 such units (control that must fail). a = 2..40, q <= 1440.")
	var R rres
	exc := map[int64]bool{5: true, 15: true}
	for a := int64(2); a <= 40; a++ {
		for q := 4 * a; q <= 1440; q += 4 * a {
			R.pairs++
			oddp := []int64{}
			for _, p := range primesOf(q) {
				if p != 2 {
					oddp = append(oddp, p)
				}
			}
			good := make([]bool, q)
			units := []int64{}
			for x := int64(1); x < q; x++ {
				if gcd(x, q) != 1 {
					continue
				}
				units = append(units, x)
				if x%4 != 3 {
					continue
				}
				okx := true
				for _, p := range oddp {
					if x%p == 1 {
						okx = false
						break
					}
				}
				if !okx || chi(a, x) != 1 {
					continue
				}
				good[x] = true
			}
			G := []int64{}
			for x := int64(0); x < q; x++ {
				if good[x] {
					G = append(G, x)
				}
			}
			S2 := make([]bool, q)
			for _, x := range G {
				for _, y := range G {
					S2[x*y%q] = true
				}
			}
			S3 := make([]bool, q)
			for z := int64(0); z < q; z++ {
				if S2[z] {
					for _, x := range G {
						S3[z*x%q] = true
					}
				}
			}
			S4 := make([]bool, q)
			for z := int64(0); z < q; z++ {
				if S3[z] {
					for _, x := range G {
						S4[z*x%q] = true
					}
				}
			}
			s := sqf(a)
			for _, al := range units {
				if chi(a, al) != 1 {
					continue
				}
				c1 := true
				if q%3 == 0 {
					c1 = (al%3 == 1) == (al%4 == 1)
				}
				c2 := true
				if exc[s] {
					c2 = (al%5 == 1 || al%5 == 4) && ((al%5 == 1) == (al%4 == 1))
				}
				if c1 && c2 {
					R.alphas++
					var hit bool
					if al%4 == 1 {
						hit = S2[al]
					} else {
						hit = S3[al]
						if hit {
							R.needK3++
						}
					}
					if hit {
						R.ok++
					} else {
						fmt.Printf("  FAIL a=%d q=%d alpha=%d\n", a, q, al)
					}
				} else {
					R.viol++
					if S2[al] || S3[al] || S4[al] {
						R.violOK++
						fmt.Printf("  control broke: a=%d q=%d alpha=%d is a product\n", a, q, al)
					}
				}
			}
		}
	}
	fmt.Printf("  %d pairs (a,q); %d classes alpha meeting chi=1,(1),(2): %d decomposed with the predicted k (%d with k=3) (must be all)\n",
		R.pairs, R.alphas, R.ok, R.needK3)
	fmt.Printf("  control: %d classes with chi=1 violating (1) or (2); %d are products of k<=4 such units (must be 0)\n", R.viol, R.violOK)
	// control 2: without the chi condition on the factors, the exceptional bases decompose everything
	// that meets (1) -> shows (2) is caused by chi(a_i)=1 (must be > 0)
	cnt := 0
	for _, a := range []int64{5, 15, 20} {
		q := 4 * a * 3
		oddp := []int64{}
		for _, p := range primesOf(q) {
			if p != 2 {
				oddp = append(oddp, p)
			}
		}
		good := make([]bool, q)
		G := []int64{}
		for x := int64(1); x < q; x++ {
			if gcd(x, q) != 1 || x%4 != 3 {
				continue
			}
			okx := true
			for _, p := range oddp {
				if x%p == 1 {
					okx = false
				}
			}
			if okx {
				good[x] = true
				G = append(G, x)
			}
		}
		for al := int64(1); al < q; al++ {
			if gcd(al, q) != 1 || chi(a, al) != 1 || (al%3 == 1) != (al%4 == 1) {
				continue
			}
			if (al%5 == 1) == (al%4 == 1) {
				continue // meets (2)
			}
			for _, x := range G {
				y := al * inv(x, q) % q
				if al%4 == 1 && good[y] {
					cnt++
					break
				}
				if al%4 == 3 {
					found := false
					for _, z := range G {
						w := al * inv(x*z%q, q) % q
						if good[w] {
							found = true
							break
						}
					}
					if found {
						cnt++
						break
					}
				}
			}
		}
	}
	fmt.Printf("  control 2 (a in {5,15,20}, q=12a, factors without chi(a_i)=1): %d violators of (2) decompose (must be > 0)\n", cnt)
}

// ---------- check 5: identities for the base-3 obstruction ----------

func checkIdentities() {
	fmt.Println("[5] identities and symbols for the class 26 mod 104, base 3")
	// order of 3 mod 13 and mod 26
	fmt.Printf("  ord_13(3) = %d, ord_26(3) = %d, (3/13) = %d\n", ord(3, 13), ord(3, 26), jacobi(3, 13))
	// (3/p) = 1 iff p = +-1 mod 12, primes 5 <= p < 10^6
	cs := sieve(1000000)
	bad, n := 0, 0
	for p := 5; p < 1000000; p++ {
		if cs[p] {
			continue
		}
		n++
		want := 1
		if p%12 == 5 || p%12 == 7 {
			want = -1
		}
		if jacobi(3, int64(p)) != want {
			bad++
		}
	}
	fmt.Printf("  (3/p) = 1 iff p = +-1 (mod 12): %d primes 5 <= p < 10^6, %d exceptions (must be 0)\n", n, bad)
	// odd l_3(p) implies (3/p) = 1: check on primes p < 10^5
	bad2, n2 := 0, 0
	for p := 5; p < 100000; p++ {
		if cs[p] {
			continue
		}
		o := ord(3, int64(p))
		if o%2 == 1 {
			n2++
			if jacobi(3, int64(p)) != 1 {
				bad2++
			}
		}
	}
	fmt.Printf("  primes p < 10^5 with l_3(p) odd: %d, of which %d have (3/p) != 1 (must be 0)\n", n2, bad2)
	for _, nn := range []int64{286, 130, 26, 338, 182} {
		b := new(big.Int).Exp(big.NewInt(3), big.NewInt(nn), big.NewInt(nn))
		fmt.Printf("  n = %d: 3^n mod n = %s (pseudoprime iff 3, n composite); n mod 52 = %d, n mod 104 = %d, n mod 312 = %d\n",
			nn, b.String(), nn%52, nn%104, nn%312)
	}
	fmt.Println("  factorisation 286 =", factor(286))
}

// ---------- check 6: census of even classes, PW (iii) vs (iii*) ----------

// PW conditions (i), (ii)
func pwI(a, r, m int64) (bool, int64, int64) {
	g := gcd(r, m)
	ga := coprimePart(g, a)
	h := gcd(ord(a, ga), m)
	return mod(r-1, h) == 0, g, ga
}

func pwII(a, g, ga int64) bool { return a%(g/ga) == 0 }

// PW (iii) by search over k = r + j m, 0 <= j < J (k > 0)
func pwIII(a, r, m int64, J int) bool {
	for j := int64(0); j < int64(J); j++ {
		k := r + j*m
		if k <= 0 {
			continue
		}
		k2a := coprimePart(k, 2*a)
		if chi(a, k2a) == 1 {
			return true
		}
	}
	return false
}

// (iii*): exists u (primes | 2a, coprime to m/g) with G = g u meeting (G1)-(G3) and a lift with chi = 1.
func starIII(a, r, m int64) (bool, int64) {
	g := gcd(r, m)
	mg := m / g
	// primes of 2a
	ps := primesOf(2 * a)
	// bound on the exponent of each prime p in G: p | a -> v_p(a); p = 2, a odd -> v_2(a-1)
	maxe := map[int64]int{}
	for _, p := range ps {
		if a%p == 0 {
			e := 0
			t := a
			for t%p == 0 {
				t /= p
				e++
			}
			maxe[p] = e
		} else { // p = 2, a odd
			e := 0
			t := a - 1
			for t%2 == 0 {
				t /= 2
				e++
			}
			maxe[p] = e
		}
	}
	vg := map[int64]int{}
	for _, p := range ps {
		t := g
		for t%p == 0 {
			t /= p
			vg[p]++
		}
	}
	// enumerate u
	us := []int64{1}
	for _, p := range ps {
		if gcd(p, mg) != 1 {
			continue
		}
		nu := []int64{}
		for _, u := range us {
			nu = append(nu, u) // e = 0
			pp := p
			for e := 1; vg[p]+e <= maxe[p]; e++ {
				nu = append(nu, u*pp)
				pp *= p
			}
		}
		us = nu
	}
	rg := mod(r/g, mg) // r/g is a unit mod m/g
	if mg == 1 {
		rg = 0
	}
	for _, u := range us {
		G := g * u
		// (G1): exponents of primes of a within v_p(a) -- ensured for p | a when vg[p] <= maxe[p]
		okG1 := true
		for _, p := range ps {
			if a%p == 0 && vg[p] > maxe[p] {
				okG1 = false
			}
		}
		if !okG1 {
			continue
		}
		Ga := coprimePart(G, a)
		l := ord(a, Ga)
		if l%2 == 0 { // (G2)
			continue
		}
		if gcd(G, l) != 1 { // (G3)
			continue
		}
		q0 := lcm(mg, l)
		// alpha0 mod q0 by CRT: alpha0 = rg * u^{-1} mod mg, alpha0 = G^{-1} mod l (compatible by (i))
		var t1 int64
		if mg > 1 {
			t1 = mod(rg*inv(u, mg), mg)
		}
		t2 := int64(0)
		if l > 1 {
			t2 = inv(G, l)
		}
		al0, q0c, okc := crt(t1, mg, t2, l)
		if !okc {
			continue // incompatible (only if (i) fails)
		}
		if q0c != q0 {
			panic("crt modulus")
		}
		q1 := lcm(q0, 4*a)
		for b := al0; b < q1; b += q0 {
			if b%2 == 0 || gcd(b, q1) != 1 {
				continue
			}
			if chi(a, b) == 1 {
				return true, u
			}
		}
	}
	return false, 0
}

func checkCensus() {
	fmt.Println("[6] census of even classes r mod m (m <= M): PW (i)-(iii) [(iii) by search j < 4096] vs (i)+(iii*)")
	for _, cfg := range []struct {
		a int64
		M int64
	}{{2, 300}, {3, 300}, {5, 200}, {6, 200}, {7, 300}, {10, 150}, {11, 150}, {13, 150}, {15, 150}, {18, 200}, {21, 200}, {29, 150}, {45, 150}} {
		a, M := cfg.a, cfg.M
		even, pw, st, disPW, disStar := 0, 0, 0, 0, 0
		examples := []string{}
		for m := int64(2); m <= M; m += 2 {
			for r := int64(0); r < m; r += 2 { // g even needs r even and m even
				g := gcd(r, m)
				if g%2 != 0 {
					continue
				}
				even++
				okI, _, ga := pwI(a, r, m)
				okII := pwII(a, g, ga)
				okIII := okI && okII && pwIII(a, r, m, 4096)
				okS, _ := starIII(a, r, m)
				okS = okS && okI
				if okI && okII && okIII {
					pw++
				}
				if okS {
					st++
				}
				if okI && okII && okIII && !okS {
					disPW++
					if len(examples) < 6 {
						examples = append(examples, fmt.Sprintf("%d mod %d", r, m))
					}
				}
				if okS && !(okI && okII && okIII) {
					disStar++
				}
			}
		}
		fmt.Printf("  a=%2d m<=%d: even classes %d; PW-admissible %d; (iii*)-admissible %d; PW but not (iii*) %d; (iii*) but not PW %d (must be 0)\n",
			a, M, even, pw, st, disPW, disStar)
		if len(examples) > 0 {
			fmt.Println("        first PW-admissible classes failing (iii*):", examples)
		}
	}
	// the named base-3 pseudoprime 286 lies in an (iii*)-admissible class for every even m <= 1000 (necessity, must pass);
	// the non-pseudoprime 130 = 26 mod 104 is flagged at m = 104 (control, must fail).
	bad := 0
	for m := int64(2); m <= 1000; m += 2 {
		r := int64(286) % m
		if gcd(r, m)%2 != 0 {
			continue
		}
		okI, _, _ := pwI(3, r, m)
		okS, _ := starIII(3, r, m)
		if !(okI && okS) {
			bad++
		}
	}
	okS130, _ := starIII(3, 130%104, 104)
	fmt.Printf("  286 (base-3 pseudoprime): classes mod even m <= 1000 failing (i)+(iii*): %d (must be 0)\n", bad)
	fmt.Printf("  130 mod 104 (= 26 mod 104): (iii*) holds? %v (must be false)\n", okS130)
}

// ---------- check 7: auxiliary primes of Lemma A* (types T7 and T11-1) ----------

func lOddCoprime15(a, p int64) (int64, bool) {
	l := ord(a, p)
	return l, l%2 == 1 && l%3 != 0 && l%5 != 0
}

func checkAux() {
	fmt.Println("[7] least auxiliary primes p > 100: T7 (p=7 mod 12, p!=1 mod 9, p!=1 mod 5, chi(p)=1, l_a(p) odd, prime to 15)")
	fmt.Println("    and, for sqf(a) in {5,15}, T11-1 (p=11 mod 12, p=1 mod 5, p!=1 mod 25, chi(p)=1, l_a(p) odd, prime to 15)")
	const P = 2000000
	cs := sieve(P)
	for a := int64(2); a <= 60; a++ {
		t7 := int64(0)
		for p := int64(101); p < P; p++ {
			if cs[p] || p%12 != 7 || p%9 == 1 || p%5 == 1 || a%p == 0 {
				continue
			}
			if chi(a, p) != 1 {
				continue
			}
			if _, ok := lOddCoprime15(a, p); ok {
				t7 = p
				break
			}
		}
		t11 := int64(0)
		s := sqf(a)
		if s == 5 || s == 15 {
			for p := int64(101); p < P; p++ {
				if cs[p] || p%12 != 11 || p%5 != 1 || p%25 == 1 || a%p == 0 {
					continue
				}
				if chi(a, p) != 1 {
					continue
				}
				if _, ok := lOddCoprime15(a, p); ok {
					t11 = p
					break
				}
			}
		}
		tag := ""
		if s == 3 {
			tag = "  (sqf(a)=3: none expected below 2*10^6; control that must fail)"
		}
		if s == 5 || s == 15 {
			fmt.Printf("  a=%2d sqf=%2d T7=%d T11-1=%d%s\n", a, s, t7, t11, tag)
		} else {
			fmt.Printf("  a=%2d sqf=%2d T7=%d%s\n", a, s, t7, tag)
		}
	}
}

func main() {
	if len(os.Args) < 2 {
		fmt.Println("usage: even {symbols|tau|lemma32|lemmaR|identities|census|auxprimes|all}")
		return
	}
	c := os.Args[1]
	run := func(name string, f func()) {
		if c == name || c == "all" {
			f()
		}
	}
	run("symbols", checkSymbols)
	run("tau", checkTau)
	run("lemma32", checkLemma32)
	run("lemmaR", checkLemmaR)
	run("identities", checkIdentities)
	run("census", checkCensus)
	run("auxprimes", checkAux)
}
