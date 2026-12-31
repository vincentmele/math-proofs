// sec96: independent checks of Section 9.6 (Lucas–Carmichael numbers in progressions). Written for a review; shares no
// code with the programs of lucas-carmichael/ (lcsieve, lcverify, census, construct.gp).
//
// R1  Lemma 9.23 (the reduction at 3 and 4), algebra only, for every LC-compatible r mod m with 2 <= m <= Mmax:
//     the class a mod q for P0 = 1, the obstructions F3, F4, every sub-claim of the proof, the primes p3, p4
//     chosen as the proof prescribes, and the conclusion of Lemma 9.23 checked from the definitions (C1 for g' = g P0,
//     existence of the class a' mod q' tested directly on the two congruences, a' = 1 mod 3 if 3 | q', a' = 1 mod 4
//     if 4 | q').
//     Controls that must fail: (c1) without Lemma 9.23, the obstructed classes are counted (> 0); (c2) on every class
//     that satisfies C1 and C2 but not C3, F3 occurs with 3 | g, and adding any prime p = 2 mod 3 breaks C1; (c3) with
//     p3 = -1 mod 9 allowed (p3 = 17 mod 36), the class a' fails to exist for some class; (c4) with p4 = 7 mod 8 in
//     place of 3 mod 8, the class fails to exist or a' = 3 mod 4 for some class.
// R2  Lemma 9.21 (residues, k = 2) for every q <= Qmax and every unit a mod q with a = 1 mod (q, 12): the proof's
//     construction, checked; control: brute force for q <= 60 shows no pair a1, a2 exists when the hypothesis fails.
// R3  Necessity (Prop. 9.17) with this program's own compatibility test, on the list lc1e11.txt of LC numbers, for every
//     2 <= m <= Mnec; and Cor. 9.20: every listed n is an odd-order witness (t = 1) for n mod m, m <= Mwit, checked from
//     the witness definition (Def. 9.18) with this program's own code. Control: the same witness test with the sign of
//     the first congruence flipped (t = +M^{-1} mod lam+(M)) must reject.
//
// Usage: sec96 -lc lc1e11.txt -Mmax 2000 -Qmax 400 -Mnec 2000 -Mwit 200
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
)

func gcd(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func mulmod(a, b, m uint64) uint64 {
	hi, lo := bits.Mul64(a%m, b%m)
	_, r := bits.Div64(hi, lo, m)
	return r
}

func powmod(a, e, m uint64) uint64 {
	if m == 1 {
		return 0
	}
	r := uint64(1)
	a %= m
	for e > 0 {
		if e&1 == 1 {
			r = mulmod(r, a, m)
		}
		a = mulmod(a, a, m)
		e >>= 1
	}
	return r
}

// deterministic Miller-Rabin for 64-bit n
func isPrime(n uint64) bool {
	if n < 2 {
		return false
	}
	small := []uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}
	for _, p := range small {
		if n%p == 0 {
			return n == p
		}
	}
	d, s := n-1, 0
	for d&1 == 0 {
		d >>= 1
		s++
	}
	for _, a := range small {
		x := powmod(a, d, n)
		if x == 1 || x == n-1 {
			continue
		}
		comp := true
		for i := 1; i < s; i++ {
			x = mulmod(x, x, n)
			if x == n-1 {
				comp = false
				break
			}
		}
		if comp {
			return false
		}
	}
	return true
}

// inverse of a modulo m (m >= 1), by extended Euclid with signed 128-free arithmetic for m < 2^62
func inv(a, m uint64) (uint64, bool) {
	if m == 1 {
		return 0, true
	}
	var t0, t1 int64 = 0, 1
	var r0, r1 int64 = int64(m), int64(a % m)
	for r1 != 0 {
		q := r0 / r1
		t0, t1 = t1, t0-q*t1
		r0, r1 = r1, r0-q*r1
	}
	if r0 != 1 {
		return 0, false
	}
	if t0 < 0 {
		t0 += int64(m)
	}
	return uint64(t0), true
}

// trial-division factorisation (n small)
func primesOf(n uint64) []uint64 {
	var ps []uint64
	for p := uint64(2); p*p <= n; p++ {
		if n%p == 0 {
			ps = append(ps, p)
			for n%p == 0 {
				n /= p
			}
		}
	}
	if n > 1 {
		ps = append(ps, n)
	}
	return ps
}

func squarefree(n uint64) bool {
	for p := uint64(2); p*p <= n; p++ {
		if n%(p*p) == 0 {
			return false
		}
	}
	return true
}

// own LC-compatibility test: 0 compatible; 1, 2, 3 the first of C1, C2, C3 that fails
func compat(r, m uint64) int {
	g := gcd(r, m) // gcd(0, m) = m
	if g%2 == 0 || !squarefree(g) {
		return 1
	}
	ps := primesOf(g)
	for _, p := range ps {
		for _, l := range ps {
			if (p+1)%l == 0 {
				return 1
			}
		}
	}
	// h = gcd(lam+(g), m) = lcm over p | g of gcd(p+1, m)
	h := uint64(1)
	for _, p := range ps {
		d := gcd(p+1, m)
		h = h / gcd(h, d) * d
	}
	if (r+1)%h != 0 {
		return 2
	}
	if g%3 == 0 && m%9 == 0 && r%9 != 3 {
		return 3
	}
	return 0
}

// ---------- R1: Lemma 9.23 ----------

type lr struct {
	m, r, g, mg uint64
	gps         []uint64
}

// gcd(D, lam+(primes)) = lcm over p of gcd(D, p+1)
func gcdLam(D uint64, primes []uint64) uint64 {
	h := uint64(1)
	for _, p := range primes {
		d := gcd(D, p+1)
		h = h / gcd(h, d) * d
	}
	return h
}

// a' mod n (n in {3, 4}) for the class of g' = g*P0, when n | q'; returns (value, n | q', consistent)
func prodMod(ps []uint64, n uint64) uint64 {
	v := uint64(1) % n
	for _, p := range ps {
		v = mulmod(v, p%n, n)
	}
	return v
}

func classMod(x lr, P0s []uint64, gpr []uint64, n uint64) (uint64, bool, bool) {
	P0 := prodMod(P0s, n)
	gprime := mulmod(x.g%n, P0, n)
	inMG := x.mg%n == 0
	inLam := false
	for _, p := range gpr {
		if (p+1)%n == 0 {
			inLam = true
		}
	}
	if !inMG && !inLam {
		return 0, false, true
	}
	var v1, v2 uint64
	ok := true
	if inMG {
		ip, _ := inv(P0%n, n)
		v1 = mulmod((x.r/x.g)%n, ip, n)
	}
	if inLam {
		ig, okg := inv(gprime%n, n)
		if !okg {
			return 0, true, false
		}
		v2 = (n - ig) % n
	}
	if inMG && inLam && v1 != v2 {
		ok = false
	}
	if inMG {
		return v1, true, ok
	}
	return v2, true, ok
}

// least prime p > lo with p = c mod L and not excluded
func primeIn(lo, c, L uint64, excl func(uint64) bool) uint64 {
	p := c % L
	if p <= lo {
		p += ((lo-p)/L + 1) * L
	}
	for ; ; p += L {
		if !excl(p) && isPrime(p) {
			return p
		}
	}
}

// CRT for coprime moduli, small
func crt(a1, m1, a2, m2 uint64) (uint64, uint64) {
	if m1 == 1 {
		return a2 % m2, m2
	}
	if m2 == 1 {
		return a1 % m1, m1
	}
	im, _ := inv(m1%m2, m2)
	k := mulmod((a2+m2-a1%m2)%m2, im, m2)
	M := m1 * m2
	return (a1 + mulmod(m1, k, M)) % M, M
}

type r1stats struct {
	classes, f3, f4, both, p0sizes1, p0sizes2 int
	subclaimFail, concFail                    int
	ctlNoR, ctlC3total, ctlC3ok, ctlP3bad, ctlP4bad, ctlC3broken int
	maxP4                                     uint64
	failures                                  []string
}

// c1 check for a list of primes
func c1ok(ps []uint64) bool {
	seen := map[uint64]bool{}
	for _, p := range ps {
		if p == 2 || seen[p] {
			return false
		}
		seen[p] = true
	}
	for _, p := range ps {
		for _, l := range ps {
			if (p+1)%l == 0 {
				return false
			}
		}
	}
	return true
}

// the class a' mod q' for g' = g * prod(P0s) exists: the two congruences a' = (r/g) P0^{-1} (mod m/g) and
// a' g' = -1 (mod lam+(g')) agree modulo d = gcd(m/g, lam+(g')); tested directly
func classExists(x lr, P0s, gpr []uint64) bool {
	d := gcdLam(x.mg, gpr)
	if d == 1 {
		return true
	}
	P0 := prodMod(P0s, d)
	gp := mulmod(x.g%d, P0, d)
	ip, ok1 := inv(P0, d)
	ig, ok2 := inv(gp, d)
	if !ok1 || !ok2 {
		return false
	}
	return mulmod((x.r/x.g)%d, ip, d) == (d-ig)%d
}

func runR1(Mmax uint64) r1stats {
	var st r1stats
	fail := func(s string) {
		if len(st.failures) < 20 {
			st.failures = append(st.failures, s)
		}
	}
	for m := uint64(2); m <= Mmax; m++ {
		mps := primesOf(m)
		Lbig := uint64(1) // product of the primes >= 5 of m
		for _, l := range mps {
			if l >= 5 {
				Lbig *= l
			}
		}
		for r := uint64(0); r < m; r++ {
			c := compat(r, m)
			g := gcd(r, m)
			x := lr{m: m, r: r, g: g, mg: m / g}
			if c == 3 {
				// control c2: C1, C2 hold, C3 fails: F3 must occur, with 3 | g
				st.ctlC3total++
				x.gps = primesOf(g)
				a3, in3, _ := classMod(x, nil, x.gps, 3)
				if g%3 == 0 && in3 && a3 == 2 {
					st.ctlC3ok++
				}
				if g%3 == 0 && !c1ok(append(append([]uint64{}, x.gps...), 5)) {
					st.ctlC3broken++
				}
				continue
			}
			if c != 0 {
				continue
			}
			st.classes++
			x.gps = primesOf(g)
			if !classExists(x, nil, x.gps) {
				st.subclaimFail++
				fail(fmt.Sprintf("class P0=1 missing %d mod %d", r, m))
			}
			a3, in3, ok3 := classMod(x, nil, x.gps, 3)
			a4, in4, ok4 := classMod(x, nil, x.gps, 4)
			if !ok3 || !ok4 {
				st.subclaimFail++
				fail(fmt.Sprintf("inconsistent class %d mod %d", r, m))
			}
			F3 := in3 && a3 == 2
			F4 := in4 && a4 == 3
			if F3 || F4 {
				st.ctlNoR++
			}
			// sub-claims of the proof
			if m%2 == 0 && r%2 == 0 {
				st.subclaimFail++
				fail(fmt.Sprintf("r even with m even %d mod %d", r, m))
			}
			if g%3 == 0 {
				for _, p := range x.gps {
					if (p+1)%3 == 0 {
						st.subclaimFail++
						fail(fmt.Sprintf("3|g and 3|lam %d mod %d", r, m))
					}
				}
				if F3 {
					st.subclaimFail++
					fail(fmt.Sprintf("F3 with 3|g %d mod %d", r, m))
				}
			}
			if F3 {
				st.f3++
				if g%3 != 1 {
					st.subclaimFail++
					fail(fmt.Sprintf("F3, g != 1 mod 3: %d mod %d", r, m))
				}
				if (r+1)%gcd(m, 3) != 0 {
					st.subclaimFail++
					fail(fmt.Sprintf("F3, r != -1 mod (m,3): %d mod %d", r, m))
				}
			}
			if F4 {
				st.f4++
				if g%4 != 1 {
					st.subclaimFail++
					fail(fmt.Sprintf("F4, g != 1 mod 4: %d mod %d", r, m))
				}
				if (r+1)%gcd(m, 4) != 0 {
					st.subclaimFail++
					fail(fmt.Sprintf("F4, r != -1 mod (m,4): %d mod %d", r, m))
				}
			}
			if F3 && F4 {
				st.both++
			}
			// the primes of Lemma 9.23, chosen as the proof prescribes
			var P0s []uint64
			gpr := append([]uint64{}, x.gps...)
			p3 := uint64(1)
			if F3 {
				cc, L := crt(5, 12, 1, Lbig)
				p3 = primeIn(m+1, cc, L, func(p uint64) bool { return p%9 == 8 })
				P0s = append(P0s, p3)
				gpr = append(gpr, p3)
				// control c3: p3 = 17 mod 36 (= 5 mod 12 and = -1 mod 9)
				cb, Lb := crt(17, 36, 1, Lbig)
				p3b := primeIn(m+1, cb, Lb, func(p uint64) bool { return false })
				if !classExists(x, []uint64{p3b}, append(append([]uint64{}, x.gps...), p3b)) {
					st.ctlP3bad++
				}
			}
			a4b, in4b, _ := classMod(x, P0s, gpr, 4)
			F4after := in4b && a4b == 3
			if F4after != F4 {
				st.subclaimFail++
				fail(fmt.Sprintf("p3 changed F4 %d mod %d", r, m))
			}
			if F4after {
				lo := m + 1
				if p3 > lo {
					lo = p3
				}
				mk := func(res8 uint64) (uint64, uint64) {
					cc, L := crt(res8, 8, 1, 3)
					cc, L = crt(cc, L, 1, Lbig)
					if p3 > 1 {
						cc, L = crt(cc, L, 1, p3)
					}
					return cc, L
				}
				cc, L := mk(3)
				p4 := primeIn(lo, cc, L, func(p uint64) bool { return false })
				if p4 > st.maxP4 {
					st.maxP4 = p4
				}
				// control c4: p4 = 7 mod 8 in place of 3 mod 8
				cb, Lb := mk(7)
				p4b := primeIn(lo, cb, Lb, func(p uint64) bool { return false })
				P0b := append(append([]uint64{}, P0s...), p4b)
				gb := append(append([]uint64{}, gpr...), p4b)
				v, in, _ := classMod(x, P0b, gb, 4)
				if !classExists(x, P0b, gb) || (in && v != 1) {
					st.ctlP4bad++
				}
				P0s = append(P0s, p4)
				gpr = append(gpr, p4)
			}
			switch len(P0s) {
			case 1:
				st.p0sizes1++
			case 2:
				st.p0sizes2++
			}
			// conclusion of Lemma 9.23, from the definitions
			if !c1ok(gpr) {
				st.concFail++
				fail(fmt.Sprintf("C1 fails for g' %d mod %d", r, m))
				continue
			}
			for _, p := range P0s {
				if m%p == 0 || p <= m+1 {
					st.concFail++
					fail(fmt.Sprintf("P0 prime divides m or too small %d mod %d", r, m))
				}
			}
			if !classExists(x, P0s, gpr) {
				st.concFail++
				fail(fmt.Sprintf("class a' missing %d mod %d P0=%v", r, m, P0s))
			}
			// the proof's criterion r = -1 mod (m, lam+(g')) must agree with the direct test
			if (r+1)%gcdLam(m, gpr) != 0 {
				st.concFail++
				fail(fmt.Sprintf("criterion r=-1 mod (m,lam) fails %d mod %d", r, m))
			}
			v3, i3, o3 := classMod(x, P0s, gpr, 3)
			v4, i4, o4 := classMod(x, P0s, gpr, 4)
			if !o3 || !o4 || (i3 && v3 != 1) || (i4 && v4 != 1) {
				st.concFail++
				fail(fmt.Sprintf("a' not 1 mod 3/4: %d mod %d P0=%v (%d,%v) (%d,%v)", r, m, P0s, v3, i3, v4, i4))
			}
		}
	}
	return st
}

// ---------- R2: Lemma 9.21 ----------

func runR2(Qmax uint64) (tested, failed, ctlTested, ctlNoPair int) {
	for q := uint64(1); q <= Qmax; q++ {
		Q := q
		if Q%4 != 0 {
			Q = Q / gcd(Q, 4) * 4
		}
		qps := primesOf(q)
		Qps := primesOf(Q)
		g12 := gcd(q, 12)
		for a := uint64(0); a < q; a++ {
			if gcd(a, q) != 1 && q > 1 {
				continue
			}
			hyp := (a+g12-1)%g12 == 0 || g12 == 1
			if q == 1 {
				hyp = true
			}
			if hyp {
				tested++
				// construction of the proof
				a1, M1 := uint64(0), uint64(1)
				a2, M2 := uint64(0), uint64(1)
				for _, l := range Qps {
					pe := uint64(1)
					for Q%(pe*l) == 0 {
						pe *= l
					}
					var x1, x2 uint64
					switch {
					case l == 2:
						x1 = 1
						if q%4 == 0 {
							x2 = a % pe
						} else {
							x2 = 1
						}
					case l == 3:
						x1, x2 = 1, a%pe
					default:
						s := uint64(1)
						for s%l == 0 || (s+1)%l == 0 || (s+a)%l == 0 {
							s++
						}
						x1 = s
						is, _ := inv(s, pe)
						x2 = mulmod(a%pe, is, pe)
					}
					a1, M1 = crt(a1, M1, x1, pe)
					a2, M2 = crt(a2, M2, x2, pe)
				}
				ok := gcd(a1, Q) == 1 && gcd(a2, Q) == 1 && a1%4 == 1 && a2%4 == 1 && mulmod(a1, a2, q) == a%q
				for _, l := range qps {
					if l > 2 && ((a1+1)%l == 0 || (a2+1)%l == 0) {
						ok = false
					}
				}
				if !ok {
					failed++
				}
			} else if q <= 60 {
				// control: brute force, no pair should exist
				ctlTested++
				found := false
				for x1 := uint64(1); x1 < Q && !found; x1 += 4 {
					if gcd(x1, Q) != 1 {
						continue
					}
					bad1 := false
					for _, l := range qps {
						if l > 2 && (x1+1)%l == 0 {
							bad1 = true
						}
					}
					if bad1 {
						continue
					}
					for x2 := uint64(1); x2 < Q; x2 += 4 {
						if gcd(x2, Q) != 1 {
							continue
						}
						bad2 := false
						for _, l := range qps {
							if l > 2 && (x2+1)%l == 0 {
								bad2 = true
							}
						}
						if !bad2 && (x1*x2)%q == a%q {
							found = true
							break
						}
					}
				}
				if !found {
					ctlNoPair++
				}
			}
		}
	}
	return
}

// ---------- R3: necessity and Cor. 9.20 ----------

// witness test from Def. 9.18 with M = n (an LC number), class n mod m; sign = -1 is the definition, +1 the control
func witnessT1(n uint64, nps []uint64, m uint64, sign int) bool {
	r := n % m
	g := gcd(r, m)
	if gcd(n, m) != g {
		return false
	}
	if n%2 == 0 || n == 1 || n == 3 || !c1ok(nps) {
		return false
	}
	// lam+(n) may be large: work prime power by prime power. t must satisfy t*n = sign mod lam+(n) and
	// t*(n/g) = r/g mod m/g. For an LC number, t = 1 is the claimed solution; check both congruences for t = 1:
	// n = sign mod (p+1) for every p | n, and (n/g) = r/g mod m/g; then t = 1 has odd order.
	for _, p := range nps {
		if sign == -1 && (n+1)%(p+1) != 0 {
			return false
		}
		if sign == 1 && n%(p+1) != 1 { // control: n = +1 mod p+1
			return false
		}
	}
	mg := m / g
	if mg > 1 && (n/g)%mg != (r/g)%mg {
		return false
	}
	return true
}

func runR3(lcFile string, Mnec, Mwit uint64) (pairs, viol, wpairs, wfail, ctlTot, ctlAcc int, mod12 map[uint64]int, div3, div3ok int) {
	f, err := os.Open(lcFile)
	if err != nil {
		panic(err)
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	mod12 = map[uint64]int{}
	for sc.Scan() {
		fs := strings.Fields(sc.Text())
		if len(fs) < 3 {
			continue
		}
		n, _ := strconv.ParseUint(fs[0], 10, 64)
		var ps []uint64
		for _, s := range fs[1:] {
			v, _ := strconv.ParseUint(s, 10, 64)
			ps = append(ps, v)
		}
		mod12[n%12]++
		if n%3 == 0 {
			div3++
			if n%9 == 3 {
				div3ok++
			}
		}
		for m := uint64(2); m <= Mnec; m++ {
			pairs++
			if compat(n%m, m) != 0 {
				viol++
			}
		}
		for m := uint64(2); m <= Mwit; m++ {
			wpairs++
			if !witnessT1(n, ps, m, -1) {
				wfail++
			}
			ctlTot++
			if witnessT1(n, ps, m, 1) {
				ctlAcc++
			}
		}
	}
	return
}

func main() {
	lc := flag.String("lc", "lc1e11.txt", "LC list with factors")
	Mmax := flag.Uint64("Mmax", 2000, "R1 modulus bound")
	Qmax := flag.Uint64("Qmax", 400, "R2 modulus bound")
	Mnec := flag.Uint64("Mnec", 2000, "R3 necessity modulus bound")
	Mwit := flag.Uint64("Mwit", 200, "R3 witness modulus bound")
	cnt := flag.Uint64("count", 0, "if > 0: print compatibility counts for 2 <= m <= count and exit")
	flag.Parse()

	if *cnt > 0 {
		var c [4]int
		red := 0
		for m := uint64(2); m <= *cnt; m++ {
			for r := uint64(0); r < m; r++ {
				k := compat(r, m)
				c[k]++
				if k == 0 && gcd(r, m) == 1 {
					red++
				}
			}
		}
		fmt.Printf("compatibility counts 2<=m<=%d: compatible %d (reduced %d, non-reduced %d), C1 %d, C2 %d, C3 %d\n",
			*cnt, c[0], red, c[0]-red, c[1], c[2], c[3])
		return
	}

	st := runR1(*Mmax)
	fmt.Printf("R1 Lemma 9.23, 2<=m<=%d: compatible classes %d; F3 %d, F4 %d, both %d; |P0| = 1 prime in %d, 2 primes in %d; max p4 %d\n",
		*Mmax, st.classes, st.f3, st.f4, st.both, st.p0sizes1, st.p0sizes2, st.maxP4)
	fmt.Printf("R1 sub-claim failures: %d; conclusion failures: %d\n", st.subclaimFail, st.concFail)
	for _, s := range st.failures {
		fmt.Println("  FAIL", s)
	}
	fmt.Printf("R1 control c1 (must be > 0): obstructed classes without Lemma 9.23: %d\n", st.ctlNoR)
	fmt.Printf("R1 control c2 (must be all): classes failing only C3: %d; with F3 and 3|g: %d; where a prime 5 = 2 mod 3 breaks C1: %d\n",
		st.ctlC3total, st.ctlC3ok, st.ctlC3broken)
	fmt.Printf("R1 control c3 (must be > 0): F3 classes where p3 = -1 mod 9 leaves no class a': %d of %d\n", st.ctlP3bad, st.f3)
	fmt.Printf("R1 control c4 (must be > 0): F4 classes where p4 = 7 mod 8 leaves no class or a' = 3 mod 4: %d of %d\n", st.ctlP4bad, st.f4)

	t, fl, ct, cn := runR2(*Qmax)
	fmt.Printf("R2 Lemma 9.21, q<=%d: hypothesis classes %d, construction failures %d; control q<=60: classes without hypothesis %d, with no pair (must be all) %d\n",
		*Qmax, t, fl, ct, cn)

	pairs, viol, wp, wf, ctot, cacc, mod12, d3, d3ok := runR3(*lc, *Mnec, *Mwit)
	fmt.Printf("R3 necessity: %d pairs (n, m), 2<=m<=%d: incompatible %d\n", pairs, *Mnec, viol)
	fmt.Printf("R3 Cor. 9.20: %d pairs (n, m), 2<=m<=%d: n not an odd-order witness (t=1) for n mod m: %d\n", wp, *Mwit, wf)
	fmt.Printf("R3 control (must reject all): sign flipped, accepted %d of %d\n", cacc, ctot)
	keys := []uint64{}
	for k := range mod12 {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool { return keys[i] < keys[j] })
	fmt.Printf("R3 LC numbers mod 12:")
	for _, k := range keys {
		fmt.Printf(" %d:%d", k, mod12[k])
	}
	fmt.Printf("; divisible by 3: %d, of which = 3 mod 9: %d\n", d3, d3ok)
}
