// Checks added with the review repairs of the paper (31 Dec 2026; numbering of its first version: Theorem 6.1
// and Lemma 5.8 are Theorem 8.1 and Lemma 7.8 of the paper).
//
//   [C1] Theorem 6.1, Step 1, the example 15 mod 36 for a = 2 with p0 = 223, p0' = 227: every condition of Step 1
//        recomputed from the manuscript's text, and the old pair (31, 23) as a control that must fail.
//   [B1] a prime of even exponent in G that divides none of 48, q, 8 sqf(G)
//        (so not the old W of Lemma 5.8, Step 3), and divides the repaired W.
//   [RZ] the 32 even pseudoprimes that Rotkiewicz and Ziemak (Fibonacci Quart. 33 (1995) 123-125) list as products
//        of primes, typed from the paper: factors prime, 2^n = 2 (mod n) by math/big, and conditions (i)-(iii) of
//        Pomerance-Wagstaff for a = 2 recomputed from the definitions for every 2 <= m <= 1000. Controls: n + 2, and
//        three classes known to fail one condition each (0 mod 6: (i); 4 mod 8: (ii); 6 mod 16: (iii)).
//
// Only named integers, residues and orders: no enumeration of pseudoprimes.
package main

import (
	"fmt"
	"math/big"
	"os"
)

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

// factor by trial division (small n only).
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

func powmod(b, e, m int64) int64 {
	r := new(big.Int).Exp(big.NewInt(b), big.NewInt(e), big.NewInt(m))
	return r.Int64()
}

// carmichael lambda of n by factorisation.
func carLambda(n int64) int64 {
	l := int64(1)
	for p, e := range factor(n) {
		var t int64
		if p == 2 {
			switch {
			case e == 1:
				t = 1
			case e == 2:
				t = 2
			default:
				t = int64(1) << uint(e-2)
			}
		} else {
			t = p - 1
			for i := 1; i < e; i++ {
				t *= p
			}
		}
		l = lcm(l, t)
	}
	return l
}

// ord returns the multiplicative order of a modulo n (gcd(a, n) = 1, n >= 1).
func ord(a, n int64) int64 {
	if n == 1 {
		return 1
	}
	if gcd(a, n) != 1 {
		panic(fmt.Sprintf("ord: gcd(%d,%d) != 1", a, n))
	}
	o := carLambda(n)
	for p := range factor(o) {
		for o%p == 0 && powmod(a%n, o/p, n) == 1 {
			o /= p
		}
	}
	return o
}

// slowOrd: by repeated multiplication (control for ord).
func slowOrd(a, n int64) int64 {
	if n == 1 {
		return 1
	}
	x := a % n
	for k := int64(1); ; k++ {
		if x == 1 {
			return k
		}
		x = x * (a % n) % n
	}
}

// jacobi symbol (a/n), n odd positive.
func jacobi(a, n int64) int {
	if n <= 0 || n%2 == 0 {
		panic("jacobi: n must be odd positive")
	}
	a %= n
	if a < 0 {
		a += n
	}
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

func inv(a, m int64) int64 {
	r := new(big.Int).ModInverse(big.NewInt(((a%m)+m)%m), big.NewInt(m))
	if r == nil {
		panic(fmt.Sprintf("inv: %d not a unit mod %d", a, m))
	}
	return r.Int64()
}

func oddPart(n int64) int64 {
	for n%2 == 0 && n > 0 {
		n /= 2
	}
	return n
}

func v2(n int64) int {
	k := 0
	for n%2 == 0 && n > 0 {
		n /= 2
		k++
	}
	return k
}

// crt2: x = a1 mod m1, x = a2 mod m2 (compatible), result mod lcm.
func crt2(a1, m1, a2, m2 int64) (int64, int64, bool) {
	L := lcm(m1, m2)
	for x := ((a1 % m1) + m1) % m1; x < L; x += m1 {
		if ((x-a2)%m2+m2)%m2 == 0 {
			return x, L, true
		}
	}
	return 0, L, false
}

var fails int

func check(label string, ok bool) {
	s := "ok"
	if !ok {
		s = "FAIL"
		fails++
	}
	fmt.Printf("  %-74s %s\n", label, s)
}

// ---------------------------------------------------------------------------------------------------------------
// [C1]

// step1 checks the conditions of Step 1 of Theorem 6.1 for a = 2, class r mod m, with given p0 (and p0p for p0').
// It returns the number of conditions that fail.
func step1(a, r, m, p0, p0p int64, verbose bool) int {
	bad := 0
	ck := func(label string, ok bool) {
		if !ok {
			bad++
		}
		if verbose {
			check(label, ok)
		}
	}
	g := gcd(r, m)
	ga := g
	for gcd(ga, a) != 1 {
		ga /= gcd(ga, a)
	}
	l := ord(a, ga)
	h := gcd(l, m)
	q := lcm(m/g, l)
	alpha, _, okc := crt2((r/g)%(m/g), m/g, inv(g, l), l)
	if verbose {
		fmt.Printf("  data: g=%d g_a=%d l=l_a(g_a)=%d h=%d q=%d alpha=%d (mod q), alpha mod 12 = %d\n", g, ga, l, h, q, alpha, alpha%12)
	}
	ck("(i): h | r-1", (r-1)%h == 0)
	ck("conditions for alpha agree modulo gcd(m/g, l)", okc)
	d := gcd(q, 12)
	ck("d = gcd(q,12) = 12 and alpha = 5 (mod 12) (both p0 and p0' needed)", d == 12 && alpha%12 == 5)
	// S: primes >= 5 dividing m g.
	S := []int64{}
	for p := range factor(m * g) {
		if p >= 5 {
			S = append(S, p)
		}
	}
	W := 36 * a
	for _, p := range S {
		W = lcm(W, p)
	}
	ell := int64(3)
	if verbose {
		fmt.Printf("  S=%v W=lcm(36a, prod S)=%d\n", S, W)
	}
	ck("Lemma 5.9 hypothesis: 4 a ell^2 | W (ell = 3)", W%(4*a*ell*ell) == 0)
	// c must be a unit mod W with c = 7 mod 36, c = 2 mod each l' in S; p0 = c mod W means p0 itself satisfies these.
	c := p0 % W
	ck("p0 is prime", isPrime(p0))
	ck("c := p0 mod W is a unit mod W", gcd(c, W) == 1)
	ck("c = 7 (mod 36)", c%36 == 7)
	cS := true
	for _, p := range S {
		if c%p != 2 {
			cS = false
		}
	}
	ck("c = 2 modulo every l' in S", cS)
	ck("Lemma 5.9: c = 1 (mod 3), c != 1 (mod 9)", c%3 == 1 && c%9 != 1)
	ck("p0 > m g l", p0 > m*g*l)
	lp0 := ord(a, p0)
	if verbose {
		fmt.Printf("  l_a(p0) = %d (slow order: %d); a^((p0-1)/3) mod p0 = %d\n", lp0, slowOrd(a, p0), powmod(a, (p0-1)/3, p0))
	}
	ck("ord agrees with slow order", lp0 == slowOrd(a, p0))
	ck("3 does not divide l_a(p0)", lp0%3 != 0)
	ck("p0 does not divide a", a%p0 != 0)
	ck("p0 = 7 (mod 12)", p0%12 == 7)
	ck("v_2(p0-1) = 1", v2(p0-1) == 1)
	ck("gcd(l_a(p0), m g) | 2", 2%gcd(lp0, m*g) == 0)
	// p0'
	ck("p0' is prime", isPrime(p0p))
	ck("p0' = 11 (mod 12)", p0p%12 == 11)
	ck("p0' > p0", p0p > p0)
	ck("p0' does not divide a", a%p0p != 0)
	ck("p0' != 1 (mod p0)", p0p%p0 != 1)
	cS2 := true
	for _, p := range S {
		if p0p%p == 1 {
			cS2 = false
		}
	}
	ck("p0' != 1 modulo every l' in S", cS2)
	lp0p := ord(a, p0p)
	if verbose {
		fmt.Printf("  l_a(p0') = %d (slow order: %d)\n", lp0p, slowOrd(a, p0p))
	}
	ck("ord agrees with slow order (p0')", lp0p == slowOrd(a, p0p))
	ck("gcd(l_a(p0'), m g p0) | 2", 2%gcd(lp0p, m*g*p0) == 0)
	D := p0 * p0p
	ck("D = p0 p0' = alpha (mod 12)", D%12 == alpha%12)
	// the new class r* mod mD with r* = r mod m, D | r*.
	rs, mD, okr := crt2(r, m, 0, D)
	ck("r* exists", okr)
	gs := gcd(rs, mD)
	gsa := gs
	for gcd(gsa, a) != 1 {
		gsa /= gcd(gsa, a)
	}
	ls := ord(a, gsa)
	hs := gcd(ls, mD)
	if verbose {
		fmt.Printf("  D=%d r*=%d (mod %d) g*=%d m*/g*=%d l*=l_a(g*_a)=%d (lcm(l, l_a(D)) = %d) h*=%d gcd(l*,m)=%d\n",
			D, rs, mD, gs, mD/gs, ls, lcm(l, ord(a, D)), hs, gcd(ls, m))
	}
	ck("g* = g D, odd and squarefree", gs == g*D && gs%2 == 1 && func() bool {
		for _, e := range factor(gs) {
			if e > 1 {
				return false
			}
		}
		return true
	}())
	ck("m*/g* = m/g", mD/gs == m/g)
	ck("l* = lcm(l, l_a(D)) and gcd(l*, g*) = 1", ls == lcm(l, ord(a, D)) && gcd(ls, gs) == 1)
	ck("h* = gcd(l*, m) divides lcm(h,2) and r*-1", hs == gcd(ls, m) && lcm(h, 2)%hs == 0 && (rs-1)%hs == 0)
	qs := lcm(mD/gs, ls)
	alphas, _, oka := crt2((rs/gs)%(mD/gs), mD/gs, inv(gs, ls), ls)
	ck("alpha* exists", oka)
	ck("gcd(q*, 12) = 12", gcd(qs, 12) == 12)
	ck("alpha* = alpha D^-1 (mod q) and alpha* = 1 (mod 12)", (alphas-alpha*inv(D, q))%q == 0 && alphas%12 == 1)
	if verbose {
		fmt.Printf("  q*=%d alpha*=%d (mod q*), alpha* mod 12 = %d\n", qs, alphas, alphas%12)
	}
	ck("Korselt incompatibility: 3 | p0 - 1", (p0-1)%3 == 0)
	return bad
}

// ---------------------------------------------------------------------------------------------------------------
// [RZ]

// pw returns whether class r mod m satisfies (i), (ii), (iii) for base a = 2, from the definitions.
// k0 > 0 is tried first as the witness of (iii); then r + j m, j < 4096.
func pw2(r, m int64, k0 *big.Int) (bool, bool, bool) {
	g := gcd(r, m)
	if g == 0 {
		g = m
	}
	ga := oddPart(g)
	l := ord(2, ga)
	h := gcd(l, m)
	ci := (r-1)%h == 0
	cii := v2(g) <= 1
	ciii := true
	if g%2 == 0 {
		ciii = false
		if k0 != nil {
			ko := new(big.Int).Set(k0)
			for ko.Bit(0) == 0 {
				ko.Rsh(ko, 1)
			}
			if big.Jacobi(big.NewInt(2), ko) == 1 && new(big.Int).Mod(k0, big.NewInt(m)).Int64() == r {
				ciii = true
			}
		}
		for j := int64(0); j < 4096 && !ciii; j++ {
			k := r + j*m
			if k < 1 {
				continue
			}
			if jacobi(2, oddPart(k)) == 1 {
				ciii = true
			}
		}
	}
	return ci, cii, ciii
}

func isBase2Psp(n *big.Int) bool {
	two := big.NewInt(2)
	return new(big.Int).Exp(two, n, n).Cmp(new(big.Int).Mod(two, n)) == 0
}

func main() {
	// self-test of ord and jacobi against slow versions.
	selfBad := 0
	for n := int64(1); n <= 3000; n += 2 {
		if gcd(2, n) == 1 && ord(2, n) != slowOrd(2, n) {
			selfBad++
		}
		if n%3 != 0 && ord(3, n) != slowOrd(3, n) {
			selfBad++
		}
		for a := int64(0); a < 30; a++ {
			// slow Jacobi by factorisation and Euler's criterion
			s := 1
			for p, e := range factor(n) {
				if n == 1 {
					break
				}
				lp := powmod(((a%p)+p)%p, (p-1)/2, p)
				var t int
				switch {
				case a%p == 0:
					t = 0
				case lp == 1:
					t = 1
				default:
					t = -1
				}
				for i := 0; i < e; i++ {
					s *= t
				}
			}
			if jacobi(a, n) != s {
				selfBad++
			}
		}
	}
	fmt.Printf("[self] ord (bases 2, 3) and jacobi vs slow versions, odd n <= 3000: %d mismatches\n", selfBad)
	if selfBad != 0 {
		fails++
	}

	fmt.Println("[C1] Theorem 6.1, Step 1, class 15 mod 36, a = 2, with p0 = 223 and p0' = 227")
	b := step1(2, 15, 36, 223, 227, true)
	fmt.Printf("[C1] conditions failing for (223, 227): %d\n", b)
	if b != 0 {
		fails++
	}
	bOld := step1(2, 15, 36, 31, 23, false)
	fmt.Printf("[C1] control, the old pair (31, 23): %d conditions fail (must be > 0)\n", bOld)
	if bOld == 0 {
		fails++
	}

	fmt.Println("[B1] primes of even exponent in G outside 48, q, 8 sqf(G) (old W of Lemma 5.8) and inside the repaired W")
	type b1case struct {
		a, G, qmod int64 // qmod: m/g (= 1 for class 0 mod g)
		thm        string
	}
	for _, cs := range []b1case{{3, 2 * 121, 1, "7.1"}, {2, 2 * 3511 * 3511, 1, "7.1"}, {2, 1093 * 1093, 1, "6.3"}} {
		G := cs.G
		Ga := G
		for gcd(Ga, cs.a) != 1 {
			Ga /= gcd(Ga, cs.a)
		}
		l := ord(cs.a, Ga)
		var q int64
		if cs.thm == "7.1" {
			q = lcm(lcm(cs.qmod, l), 4*cs.a)
		} else {
			q = lcm(lcm(cs.qmod, l), 4) // q~ = lcm(q, 4)
		}
		sq := int64(1)
		rad := int64(1)
		for p, e := range factor(G) {
			rad *= p
			if e%2 == 1 {
				sq *= p
			}
		}
		oldW := lcm(lcm(48, q), 8*sq)
		newW := lcm(oldW, rad)
		fmt.Printf("  a=%d G=%d (Thm %s): l_a(G_a)=%d q=%d sqf(G)=%d rad(G)=%d\n", cs.a, G, cs.thm, l, q, sq, rad)
		for p, e := range factor(G) {
			if p == 2 || e%2 == 1 {
				continue
			}
			check(fmt.Sprintf("p=%d, v_p(G)=%d: p does not divide lcm(48,q,8 sqf(G)) = %d", p, e, oldW), oldW%p != 0)
			check(fmt.Sprintf("p=%d divides the repaired lcm(48,q,8 sqf(G),rad(G)) = %d", p, newW), newW%p == 0)
		}
	}
	// (iii*) data of 0 mod 242, a = 3: u = 1, beta = 13 with beta = G^-1 (mod l) and (3/13) = 1.
	check("0 mod 242, a=3: beta = 13 = 242^-1 (mod 5) and (3/13) = 1",
		13%5 == inv(242, 5) && jacobi(3, 13) == 1)

	fmt.Println("[RZ] the 32 even pseudoprimes listed by Rotkiewicz-Ziemak as products of primes")
	evens := [][]int64{
		{2, 73, 1103},                                         // Lehmer
		{2, 23, 31, 151}, {2, 23, 31, 1801}, {2, 23, 31, 100801}, // Beeger
		{2, 73, 1103, 2089}, {2, 233, 1103, 2089, 178481}, // Maciag (both)
		{2, 178481, 154565233}, {2, 1087, 164511353}, // McDaniel
		// their own 24
		{2, 311, 79903}, {2, 1319, 288313}, {2, 4721, 459463}, {2, 7, 359, 601}, {2, 23, 271, 631},
		{2, 31, 233, 631}, {2, 127, 199, 3191}, {2, 127, 599, 1289}, {2, 73, 631, 3191}, {2, 7, 191, 153649},
		{2, 47, 311, 68449}, {2, 7, 79, 7555991}, {2, 151, 383, 201961}, {2, 73, 271, 2940521},
		{2, 89, 337, 11492353}, {2, 23, 31, 151, 991}, {2, 73, 631, 991, 3191},
		{2, 233, 1103, 2089, 12007, 178481}, {2, 233, 1103, 2089, 178481, 458897},
		{2, 233, 1103, 2089, 178481, 88039999}, {2, 233, 1103, 2089, 12007, 178481, 458897},
		{2, 233, 1103, 2089, 12007, 178481, 88039999}, {2, 233, 1103, 2089, 178481, 458897, 88039999},
		{2, 233, 1103, 2089, 12007, 178481, 458897, 88039999},
	}
	// Maciag's second as 2(2^23-1)(2^29-1)/47.
	m2 := new(big.Int).Lsh(big.NewInt(1), 23)
	m2.Sub(m2, big.NewInt(1))
	t29 := new(big.Int).Lsh(big.NewInt(1), 29)
	t29.Sub(t29, big.NewInt(1))
	m2.Mul(m2, t29)
	m2.Mul(m2, big.NewInt(2))
	m2.Div(m2, big.NewInt(47))
	n2 := big.NewInt(1)
	for _, p := range evens[5] {
		n2.Mul(n2, big.NewInt(p))
	}
	check(fmt.Sprintf("Maciag's second 2*233*1103*2089*178481 = 2(2^23-1)(2^29-1)/47 = %s", n2.String()), n2.Cmp(m2) == 0)
	const M = 1000
	okPsp, okPrime, okAll, ctrlNotPsp, ctrlBad := 0, 0, 0, 0, 0
	for i, fs := range evens {
		n := big.NewInt(1)
		allPrime := true
		for _, p := range fs {
			if !isPrime(p) {
				allPrime = false
			}
			n.Mul(n, big.NewInt(p))
		}
		if allPrime {
			okPrime++
		}
		psp := isBase2Psp(n)
		if psp {
			okPsp++
		}
		classesBad := 0
		for m := int64(2); m <= M; m++ {
			r := new(big.Int).Mod(n, big.NewInt(m)).Int64()
			a, bb, c := pw2(r, m, n)
			if !(a && bb && c) {
				classesBad++
			}
		}
		if classesBad == 0 {
			okAll++
		}
		// control: n + 2
		nc := new(big.Int).Add(n, big.NewInt(2))
		if !isBase2Psp(nc) {
			ctrlNotPsp++
		}
		cb := 0
		for m := int64(2); m <= M; m++ {
			r := new(big.Int).Mod(nc, big.NewInt(m)).Int64()
			a, bb, c := pw2(r, m, nil)
			if !(a && bb && c) {
				cb++
			}
		}
		if cb > 0 {
			ctrlBad++
		}
		fmt.Printf("  %2d %-48s n=%-34s primes=%v psp=%v bad classes m<=%d: %d | n+2: psp=%v, bad classes %d\n",
			i+1, fmt.Sprint(fs), n.String(), allPrime, psp, M, classesBad, isBase2Psp(nc), cb)
	}
	fmt.Printf("[RZ] %d numbers; factors all prime: %d; base-2 pseudoprimes: %d; in classes satisfying (i)-(iii) for every m<=%d: %d\n",
		len(evens), okPrime, okPsp, M, okAll)
	fmt.Printf("[RZ] control n+2: not base-2 pseudoprimes: %d of %d; with some class m<=%d failing (i)-(iii): %d of %d\n",
		ctrlNotPsp, len(evens), M, ctrlBad, len(evens))
	if okPrime != 32 || okPsp != 32 || okAll != 32 || ctrlNotPsp != 32 {
		fails++
	}
	// classes that must fail one condition each.
	for _, cs := range []struct {
		r, m int64
		which string
	}{{0, 6, "(i)"}, {4, 8, "(ii)"}, {6, 16, "(iii)"}} {
		a, bb, c := pw2(cs.r, cs.m, nil)
		fmt.Printf("  control class %d mod %d: (i)=%v (ii)=%v (iii)=%v (expected to fail %s)\n", cs.r, cs.m, a, bb, c, cs.which)
		exp := map[string]bool{"(i)": !a, "(ii)": !bb, "(iii)": !c}
		if !exp[cs.which] {
			fails++
		}
	}
	fmt.Printf("[summary] failures: %d\n", fails)
	if fails != 0 {
		os.Exit(1)
	}
}
