// Square-target multipliers for (a, b), a = +-1, b in E = {-s^2, -3s^2 : s odd}.
//
// A *square-admissible* multiplier for (a, b) is Definition 1.2 of the paper with condition (iii)
// ("b P^{-1} has odd order modulo M_P") replaced by (iii') "b P^{-1} is a square modulo M_P".
//
// Modes:
//
//	construct -smax S   run the construction of the proof of Proposition 9.16, for every odd s <= S, for
//	                    b = -s^2 and b = -3s^2 and a = +-1; one line per (a, b) on stdout:
//	                    "a b P case W c tries", and the corrupted multipliers (must-fail control)
//	                    to the file given by -corrupt.
//	least -bmax B -rmax R
//	                    the least square-admissible multiplier among single primes < R and products
//	                    of two primes < R, for b in E with |b| <= B; flag whether it is also
//	                    admissible in the odd-order sense of the paper. One line per (a, b):
//	                    "a b Psq oddorder(0/1) Podd".
//
// Primality of the large candidates is a probable-prime test (math/big ProbablyPrime(32)); the
// PARI/GP checker check-sqmult.gp re-proves primality with isprime and re-checks every condition.
// All arithmetic on the candidates is in math/big or in int64 well below 2^62 (trial division),
// so no 128-bit product occurs.
package main

import (
	"flag"
	"fmt"
	"math/big"
	"os"
	"sort"
)

// ---------- small number theory (int64) ----------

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

func mod(a, m int64) int64 {
	r := a % m
	if r < 0 {
		r += m
	}
	return r
}

// jacobi computes the Jacobi symbol (a/n) for odd n > 0 (a any sign).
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

var smallPrimes []int64

func sieve(n int) {
	comp := make([]bool, n+1)
	for i := 2; i <= n; i++ {
		if !comp[i] {
			smallPrimes = append(smallPrimes, int64(i))
			for j := i * i; j <= n; j += i {
				comp[j] = true
			}
		}
	}
}

// factor returns the distinct prime factors of n (n >= 1) by trial division; n < (max small prime)^2.
func factor(n int64) []int64 {
	var fs []int64
	for _, p := range smallPrimes {
		if p*p > n {
			break
		}
		if n%p == 0 {
			fs = append(fs, p)
			for n%p == 0 {
				n /= p
			}
		}
	}
	if n > 1 {
		last := smallPrimes[len(smallPrimes)-1]
		if n > last*last {
			panic(fmt.Sprintf("factor: cofactor %d too large for trial division", n))
		}
		fs = append(fs, n)
	}
	return fs
}

func isPrime(n int64) bool {
	if n < 2 {
		return false
	}
	return big.NewInt(n).ProbablyPrime(32)
}

func squarefree(n int64) bool {
	for _, p := range factor(n) {
		if n%(p*p) == 0 {
			return false
		}
	}
	return true
}

// crt combines x = r1 mod m1 and x = r2 mod m2 for coprime m1, m2 (math/big, then back to int64).
func crt(r1, m1, r2, m2 int64) (int64, int64) {
	if gcd(m1, m2) != 1 {
		panic("crt: moduli not coprime")
	}
	M1, M2 := big.NewInt(m1), big.NewInt(m2)
	inv := new(big.Int).ModInverse(M1, M2) // m1^{-1} mod m2
	t := new(big.Int).Sub(big.NewInt(r2), big.NewInt(r1))
	t.Mul(t, inv)
	t.Mod(t, M2)
	x := new(big.Int).Mul(t, M1)
	x.Add(x, big.NewInt(r1))
	m := new(big.Int).Mul(M1, M2)
	x.Mod(x, m)
	if !x.IsInt64() || !m.IsInt64() || m.Int64() > (1<<52) {
		panic("crt: modulus too large")
	}
	return x.Int64(), m.Int64()
}

func oddPrimesOf(n int64) []int64 {
	var r []int64
	for _, p := range factor(n) {
		if p != 2 {
			r = append(r, p)
		}
	}
	return r
}

// ---------- the definition (square-admissible, and odd-order admissible) ----------

// inE: t < 0 and the squarefree part of |t| is 1 or 3 (t odd).
func inE(t *big.Int) bool {
	if t.Sign() >= 0 {
		return false
	}
	u := new(big.Int).Neg(t)
	if isSquareBig(u) {
		return true
	}
	if new(big.Int).Mod(u, big.NewInt(3)).Sign() == 0 {
		return isSquareBig(new(big.Int).Div(u, big.NewInt(3)))
	}
	return false
}

func isSquareBig(u *big.Int) bool {
	r := new(big.Int).Sqrt(u)
	return new(big.Int).Mul(r, r).Cmp(u) == 0
}

func lcm(a, b int64) int64 { return a / gcd(a, b) * b }

// mP returns M_P = lcm{(r-a)/2 : r | P prime}, 1 for P = 1.
func mP(a int64, P int64) int64 {
	if P == 1 {
		return 1
	}
	M := int64(1)
	for _, r := range factor(P) {
		M = lcm(M, (r-a)/2)
	}
	return M
}

// target returns b P^{-1} mod M as an int64 in [0, M) (M > 1, gcd(M, bP) = 1).
func target(b, P, M int64) int64 {
	inv := new(big.Int).ModInverse(big.NewInt(mod(P, M)), big.NewInt(M))
	t := new(big.Int).Mul(big.NewInt(mod(b, M)), inv)
	t.Mod(t, big.NewInt(M))
	return t.Int64()
}

// baseConds checks (i), (ii), (iv) and that P is a positive odd squarefree integer.
func baseConds(a, b, P int64) bool {
	if P < 1 || P%2 == 0 || !squarefree(P) {
		return false
	}
	if P > 1 {
		for _, r := range factor(P) {
			if b%r == 0 || mod(r-a, 4) != 2 {
				return false
			}
		}
	}
	M := mP(a, P)
	if gcd(M, b) != 1 || gcd(M, P) != 1 {
		return false
	}
	bP := new(big.Int).Mul(big.NewInt(b), big.NewInt(P))
	return !inE(bP)
}

// squareAdm: base conditions and b P^{-1} a square mod M (QR modulo every prime of the odd M).
func squareAdm(a, b, P int64) bool {
	if !baseConds(a, b, P) {
		return false
	}
	M := mP(a, P)
	if M == 1 {
		return true
	}
	u := target(b, P, M)
	for _, l := range factor(M) {
		if jacobi(u, l) != 1 {
			return false
		}
	}
	return true
}

// oddAdm: base conditions and b P^{-1} of odd order mod M: u^{odd part of lambda(M)} = 1.
func oddAdm(a, b, P int64) bool {
	if !baseConds(a, b, P) {
		return false
	}
	M := mP(a, P)
	if M == 1 {
		return true
	}
	// lambda(M) for odd M: lcm of l^{e-1}(l-1)
	lam := int64(1)
	m := M
	for _, l := range factor(M) {
		pe := int64(1)
		for m%l == 0 {
			m /= l
			pe *= l
		}
		lam = lcm(lam, pe/l*(l-1))
	}
	for lam%2 == 0 {
		lam /= 2
	}
	u := big.NewInt(target(b, P, M))
	return new(big.Int).Exp(u, big.NewInt(lam), big.NewInt(M)).Cmp(big.NewInt(1)) == 0
}

// ---------- the construction of the proof of Proposition 9.16 ----------

// splitAll reports whether every prime l | n has jacobi(v, l) = 1 (n odd >= 1).
func splitAll(n, v int64) bool {
	for _, l := range factor(n) {
		if jacobi(v, l) != 1 {
			return false
		}
	}
	return true
}

type result struct {
	a, b, P   int64
	kase      string
	W, c      int64
	tries     int64
	corrupt   int64 // a prime in the same class mod W that fails the split condition (0 if none sought)
	v         int64
	parityOK  bool
	predicted bool
}

// lastPrime searches p = c + kW > lo, p prime, with every prime of (p - sigma)/2 split for v.
// It also returns the first prime of the class that fails the split condition (the corrupt control).
func lastPrime(c, W, lo, sigma, v int64) (int64, int64, int64) {
	var corrupt int64
	tries := int64(0)
	for k := int64(0); ; k++ {
		p := c + k*W
		if p <= lo || !isPrime(p) {
			continue
		}
		tries++
		if splitAll((p-sigma)/2, v) {
			// make sure the control exists: continue along the class to the first failing prime
			for k2 := k + 1; corrupt == 0; k2++ {
				q := c + k2*W
				if isPrime(q) && !splitAll((q-sigma)/2, v) {
					corrupt = q
				}
			}
			return p, tries, corrupt
		}
		if corrupt == 0 {
			corrupt = p
		}
		if tries > 2000000 {
			panic("lastPrime: no prime found")
		}
	}
}

func prodOf(xs []int64) int64 {
	r := int64(1)
	for _, x := range xs {
		r *= x
	}
	return r
}

func without3(xs []int64) []int64 {
	var r []int64
	for _, x := range xs {
		if x != 3 {
			r = append(r, x)
		}
	}
	return r
}

// caseA: a = -1, b = -s^2: a prime r = 1 mod 4, r >= 5, r != 0, -1 modulo every prime of s.
func caseA(s int64) result {
	b := -s * s
	S := oddPrimesOf(s)
	for r := int64(5); ; r += 4 {
		if !isPrime(r) {
			continue
		}
		ok := true
		for _, l := range S {
			if r%l == 0 || r%l == l-1 {
				ok = false
				break
			}
		}
		if ok {
			return result{a: -1, b: b, P: r, kase: "A", W: 4, c: 1, v: 1, parityOK: true, predicted: true}
		}
	}
}

// caseB: a = 1, b = -s^2: v = -1, W = 8 rad(s), c = 3 mod 8, c = -1 mod l | s.
func caseB(s int64) result {
	b := -s * s
	S := oddPrimesOf(s)
	c, W := int64(3), int64(8)
	for _, l := range S {
		c, W = crt(c, W, l-1, l)
	}
	n := (c - 1) / 2
	v := int64(-1)
	par := jacobi(v, n) == 1
	pred := n%4 == 1
	p, tries, bad := lastPrime(c, W, W, 1, v)
	return result{a: 1, b: b, P: p, kase: "B", W: W, c: c, tries: tries, corrupt: bad, v: v, parityOK: par, predicted: pred}
}

// caseC: a = -1, b = -3s^2: v = 3, W = 24 rad(s'), c = 1 mod 8, 1 mod 3, 1 mod l | s, l != 3.
func caseC(s int64) result {
	b := -3 * s * s
	S := without3(oddPrimesOf(s))
	c, W := int64(1), int64(24)
	for _, l := range S {
		c, W = crt(c, W, 1, l)
	}
	n := (c + 1) / 2
	v := int64(3)
	par := jacobi(v, n) == 1
	pred := n%12 == 1
	p, tries, bad := lastPrime(c, W, W, -1, v)
	return result{a: -1, b: b, P: p, kase: "C", W: W, c: c, tries: tries, corrupt: bad, v: v, parityOK: par, predicted: pred}
}

// caseD: a = 1, b = -3s^2: two primes. p1 = 11 mod 12 prime, p1 != 0, 1 mod l | s (l != 3);
// L = primes of (p1 - 1)/2; v = -3 p1; W = 24 p1 rad(s') prod(L); c = 3 mod 8, 2 mod 3, -1 mod l | s,
// (c/l) = (-3/l) and c != 0, 1 mod l in L, and c mod p1 chosen so that jacobi(v, (c-1)/2) = 1.
func caseD(s int64) result {
	b := -3 * s * s
	S := without3(oddPrimesOf(s))
	var p1 int64
	for r := int64(11); ; r += 12 {
		if !isPrime(r) {
			continue
		}
		ok := true
		for _, l := range S {
			if r%l == 0 || r%l == 1 {
				ok = false
				break
			}
		}
		if ok {
			p1 = r
			break
		}
	}
	L := factor((p1 - 1) / 2)
	for _, l := range L {
		if l < 5 || l == p1 {
			panic("caseD: unexpected prime in (p1-1)/2")
		}
		for _, t := range S {
			if t == l {
				panic("caseD: prime of (p1-1)/2 divides s")
			}
		}
	}
	v := -3 * p1
	c0, W0 := crt(3, 8, 2, 3)
	for _, l := range S {
		c0, W0 = crt(c0, W0, l-1, l)
	}
	for _, l := range L {
		want := jacobi(-3, l)
		var cl int64
		for x := int64(2); x < l; x++ {
			if jacobi(x, l) == want {
				cl = x
				break
			}
		}
		c0, W0 = crt(c0, W0, cl, l)
	}
	var c, W int64
	found := false
	pred := true
	for c1 := int64(2); c1 < p1; c1++ {
		cc, WW := crt(c0, W0, c1, p1)
		n := (cc - 1) / 2
		if jacobi(v, n) == 1 {
			c, W, found = cc, WW, true
			// predicted (proof of Proposition 9.16, case (1, -3s^2)): jacobi(v, n) = -legendre(n mod p1, p1)
			pred = jacobi(n, p1) == -1
			break
		}
	}
	if !found {
		panic("caseD: no residue at p1 gives the parity")
	}
	p2, tries, bad := lastPrime(c, W, W, 1, v)
	return result{a: 1, b: b, P: p1 * p2, kase: "D", W: W, c: c, tries: tries, corrupt: bad, v: v, parityOK: true, predicted: pred}
}

// ---------- least multipliers ----------

func leastMode(bmax, rmax int64) {
	var Es []int64
	for t := int64(-1); t >= -bmax; t -= 2 {
		if inE(big.NewInt(t)) {
			Es = append(Es, t)
		}
	}
	var pr []int64
	for _, p := range smallPrimes {
		if p > 2 && p < rmax {
			pr = append(pr, p)
		}
	}
	for _, a := range []int64{1, -1} {
		for _, b := range Es {
			var cand []int64
			for _, r := range pr {
				if mod(r-a, 4) == 2 && b%r != 0 {
					cand = append(cand, r)
				}
			}
			var Ps []int64
			Ps = append(Ps, cand...)
			for i := 0; i < len(cand); i++ {
				for j := i + 1; j < len(cand); j++ {
					Ps = append(Ps, cand[i]*cand[j])
				}
			}
			sort.Slice(Ps, func(i, j int) bool { return Ps[i] < Ps[j] })
			var psq, pod int64
			for _, P := range Ps {
				if psq == 0 && squareAdm(a, b, P) {
					psq = P
				}
				if pod == 0 && oddAdm(a, b, P) {
					pod = P
				}
				if psq != 0 && pod != 0 {
					break
				}
			}
			od := 0
			if psq != 0 && oddAdm(a, b, psq) {
				od = 1
			}
			fmt.Printf("%d %d %d %d %d\n", a, b, psq, od, pod)
		}
	}
}

func main() {
	mode := flag.String("mode", "construct", "construct or least")
	smax := flag.Int64("smax", 101, "largest odd s (construct)")
	bmax := flag.Int64("bmax", 1000, "largest |b| (least)")
	rmax := flag.Int64("rmax", 400, "primes below rmax (least)")
	corrupt := flag.String("corrupt", "", "file for the corrupted multipliers (construct)")
	selftest := flag.Bool("selftest", false, "cross-check jacobi against math/big and exit")
	flag.Parse()
	sieve(3000000)

	if *selftest {
		bad := 0
		for a := int64(-500); a <= 500; a++ {
			for n := int64(1); n <= 999; n += 2 {
				if jacobi(a, n) != big.Jacobi(big.NewInt(a), big.NewInt(n)) {
					bad++
				}
			}
		}
		// control that must fail: a deliberately wrong symbol (ignore the 2-rule) disagrees somewhere
		wrong := 0
		for n := int64(3); n <= 999; n += 2 {
			if jacobi(2, n) != 1 {
				wrong++
			}
		}
		fmt.Printf("selftest: jacobi mismatches vs math/big over 1001 x 500 pairs: %d; control (2/n) != 1 for %d odd n <= 999 (must be > 0)\n", bad, wrong)
		return
	}

	if *mode == "least" {
		leastMode(*bmax, *rmax)
		return
	}

	var cf *os.File
	if *corrupt != "" {
		var err error
		cf, err = os.Create(*corrupt)
		if err != nil {
			panic(err)
		}
		defer cf.Close()
	}
	nbad := 0
	for s := int64(1); s <= *smax; s += 2 {
		for _, f := range []func(int64) result{caseB, caseA, caseD, caseC} {
			r := f(s)
			okSq := squareAdm(r.a, r.b, r.P)
			okOdd := oddAdm(r.a, r.b, r.P)
			if !okSq || !r.parityOK || !r.predicted {
				nbad++
			}
			o := 0
			if okOdd {
				o = 1
			}
			fmt.Printf("%d %d %d %s %d %d %d %d %d\n", r.a, r.b, r.P, r.kase, r.W, r.c, r.tries, b2i(okSq), o)
			if cf != nil && r.corrupt != 0 {
				P := r.corrupt
				if r.kase == "D" {
					// the corrupted two-prime multiplier: p1 times the failing prime of the class
					p1 := r.P / lastFactor(r.P)
					P = p1 * r.corrupt
				}
				fmt.Fprintf(cf, "%d %d %d %s\n", r.a, r.b, P, r.kase)
			}
		}
	}
	fmt.Fprintf(os.Stderr, "construct: s <= %d, %d constructions failed a self-check (must be 0)\n", *smax, nbad)
}

func b2i(x bool) int {
	if x {
		return 1
	}
	return 0
}

func lastFactor(P int64) int64 {
	f := factor(P)
	return f[len(f)-1]
}
