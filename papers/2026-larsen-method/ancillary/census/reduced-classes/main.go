// reduced-classes: independent checks of Theorem 1.6 and Section 5.3 of the paper.
//
// Written by an independent review from the manuscript's statements and the definitions, not from checks.gp,
// the other census program of census/, or another review's program. All products of primes are formed in math/big; residues of
// products are also formed by an int64 running product (operands below 2^31, so no overflow) and the
// two are compared on every product.
//
// Subcommands:
//
//	device   Theorem 1.6 (a) and (b): the algebra of the device for all reduced classes r mod m, 2 <= m <= M.
//	larsen   Larsen's modulus lcm(4, m, (p0-1)/2): in how many classes does p0-1 | n-1 fail for some product,
//	         searched over many products; the stated criterion; a one-product test; controls.
//	lemma18  Larsen's Lemma 18 with g = 1 on the same classes (P = 1 / one prime / two or three primes / none),
//	         and the single-prime rule of Section 11, item (K).
//	example  the (1,5) example of Section 5.3 (p0 = 23, class 23 mod 30, q0 = 660).
package main

import (
	"flag"
	"fmt"
	"math/big"
	"os"
	"sort"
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

func lcm(xs ...int64) int64 {
	l := int64(1)
	for _, x := range xs {
		l = l / gcd(l, x) * x
	}
	return l
}

func isPrime(n int64) bool {
	if n < 2 {
		return false
	}
	return big.NewInt(n).ProbablyPrime(0) // BPSW: deterministic below 2^64
}

func v2(n int64) int {
	c := 0
	for n%2 == 0 {
		n /= 2
		c++
	}
	return c
}

func mod(a, m int64) int64 {
	a %= m
	if a < 0 {
		a += m
	}
	return a
}

// inE: t in E = {-s^2 : s odd} U {-3 s^2 : s odd}
func inE(t int64) bool {
	if t >= 0 || t%2 == 0 {
		return false
	}
	u := -t
	if u%3 == 0 && isSquare(u/3) {
		return true
	}
	return isSquare(u)
}

func isSquare(u int64) bool {
	if u < 0 {
		return false
	}
	s := int64(0)
	for s*s < u {
		s++
	}
	return s*s == u
}

// least prime p0 > max(m,3) with p0 = r (mod m)
func leastP0(r, m int64) int64 {
	lo := m
	if lo < 3 {
		lo = 3
	}
	for p := lo + 1; ; p++ {
		if mod(p, m) == mod(r, m) && isPrime(p) {
			return p
		}
	}
}

// first k primes p = c (mod q), p > 2, p != avoid
func primesIn(c, q int64, k int, avoid int64) []int64 {
	var v []int64
	p := mod(c, q)
	if p == 0 {
		p = q
	}
	for len(v) < k {
		if p > 2 && p != avoid && isPrime(p) {
			v = append(v, p)
		}
		p += q
	}
	return v
}

// all subsets of {0..n-1} of size k
func subsets(n, k int, f func([]int)) {
	idx := make([]int, k)
	var rec func(start, d int)
	rec = func(start, d int) {
		if d == k {
			f(idx)
			return
		}
		for i := start; i < n; i++ {
			idx[d] = i
			rec(i+1, d+1)
		}
	}
	rec(0, 0)
}

var bigMismatch, prodCount, prodAbove64 int

// product of ps[idx] in math/big; also its residue mod q by an int64 running product, compared with big.
func prod(ps []int64, idx []int, q int64) (*big.Int, int64) {
	P := big.NewInt(1)
	run := int64(1) % q
	for _, i := range idx {
		P.Mul(P, big.NewInt(ps[i]))
		run = run * (ps[i] % q) % q // q < 2^31 and run < q: no overflow
	}
	bm := new(big.Int).Mod(P, big.NewInt(q)).Int64()
	if bm != run {
		bigMismatch++
	}
	prodCount++
	if P.BitLen() > 64 {
		prodAbove64++
	}
	return P, bm
}

func bmod(x *big.Int, m int64) int64 { return new(big.Int).Mod(x, big.NewInt(m)).Int64() }

type class struct{ r, m int64 }

func classes(M int64) []class {
	var cs []class
	for m := int64(2); m <= M; m++ {
		for r := int64(0); r < m; r++ {
			if gcd(r, m) == 1 {
				cs = append(cs, class{r, m})
			}
		}
	}
	return cs
}

// ------------------------------------------------------------------------------------------------ device

func cmdDevice(args []string) {
	fs := flag.NewFlagSet("device", flag.ExitOnError)
	M := fs.Int64("M", 30, "largest modulus")
	K := fs.Int("K", 8, "primes per class")
	fs.Parse(args)
	cs := classes(*M)
	var hypA, hypB, evenOKa, evenOKb, oddBreak, oddTotal, ctlB, ctlBclasses int
	var failA, failB []string
	for _, c := range cs {
		r, m := c.r, c.m
		p0 := leastP0(r, m)
		// (a) Theorem 1.5 with m0 = p0, q0 = lcm(4,m,p0-1), a0 = q0-1, l0 = 2
		q0 := lcm(4, m, p0-1)
		a0 := q0 - 1
		if p0%2 == 1 && isPrime(p0) && gcd(a0, q0) == 1 && gcd(a0-1, q0) == 2 && 2%4 != 0 && q0%p0 != 0 {
			hypA++
		}
		ps := primesIn(a0, q0, *K, p0)
		okA := true
		for k := 1; k <= 4; k++ {
			subsets(len(ps), k, func(idx []int) {
				Pi, piq := prod(ps, idx, q0)
				n := new(big.Int).Mul(big.NewInt(p0), Pi)
				nr := bmod(n, m) == r
				nd := bmod(new(big.Int).Sub(n, big.NewInt(1)), p0-1) == 0
				if k%2 == 0 {
					if !(piq == 1 && nr && nd) {
						okA = false
						failA = append(failA, fmt.Sprintf("%d mod %d k=%d", r, m, k))
					}
				} else {
					oddTotal++
					if !(nr && nd) {
						oddBreak++
					}
				}
			})
		}
		if okA {
			evenOKa++
		}
		// (b) Proposition 4.1 with a = b = -1, multiplier p0, q0 = lcm(4,m,p0+1), a0 = 1, l0 = 2
		qb := lcm(4, m, p0+1)
		if !inE(-p0) && gcd(1, qb) == 1 && gcd(1+1, qb) == 2 && qb%2 == 0 && 2%4 == 2 && gcd(-1, p0) == 1 {
			hypB++
		}
		psb := primesIn(1, qb, *K, p0)
		okB := true
		for k := 1; k <= 4; k++ {
			subsets(len(psb), k, func(idx []int) {
				Pi, piq := prod(psb, idx, qb)
				n := new(big.Int).Mul(big.NewInt(p0), Pi)
				nr := bmod(n, m) == r
				nd := bmod(new(big.Int).Add(n, big.NewInt(1)), p0+1) == 0
				if k%2 == 0 && !(piq == 1 && nr && nd) {
					okB = false
					failB = append(failB, fmt.Sprintf("%d mod %d k=%d", r, m, k))
				}
			})
		}
		if okB {
			evenOKb++
		}
		// control (b): modulus lcm(4,m) without p0+1 -- some product of two primes = 1 mod it must lose p0+1 | n+1
		q1 := lcm(4, m)
		ps1 := primesIn(1, q1, 6, p0)
		lost := false
		subsets(len(ps1), 2, func(idx []int) {
			Pi, _ := prod(ps1, idx, q1)
			n := new(big.Int).Mul(big.NewInt(p0), Pi)
			if bmod(new(big.Int).Add(n, big.NewInt(1)), p0+1) != 0 {
				ctlB++
				lost = true
			}
		})
		if lost {
			ctlBclasses++
		}
	}
	fmt.Printf("device: reduced classes r mod m, 2 <= m <= %d: %d; p0 = least prime > max(m,3) in the class; %d primes per class\n", *M, len(cs), *K)
	fmt.Printf("(a) hypotheses of Theorem 1.5 (m0 = p0 odd prime, a0 = q0-1 unit, (a0-1,q0) = 2, 4 does not divide l0 = 2, p0 does not divide q0) hold in %d classes\n", hypA)
	fmt.Printf("(a) classes where every product of 2 or 4 primes = -1 (mod q0) gives Pi = 1 (mod q0), n = r (mod m), p0-1 | n-1: %d; failures %v\n", evenOKa, failA)
	fmt.Printf("(a) control, odd products (1 or 3 primes): break n = r (mod m) or p0-1 | n-1 in %d of %d (must be all)\n", oddBreak, oddTotal)
	fmt.Printf("(b) hypotheses of Prop 4.1 (b = -1, m = p0: -p0 not in E, q0 even, (a0+1,q0) = 2, l0 = 2 = 2 mod 4) hold in %d classes\n", hypB)
	fmt.Printf("(b) classes where every product of 2 or 4 primes = 1 (mod q0) gives Pi = 1, n = r (mod m), p0+1 | n+1: %d; failures %v\n", evenOKb, failB)
	fmt.Printf("(b) control, modulus lcm(4,m) without p0+1: p0+1 does not divide n+1 for %d products, in %d of %d classes (must be > 0)\n", ctlB, ctlBclasses, len(cs))
	fmt.Printf("products formed: %d (above 2^64: %d); int64 running residue vs math/big mismatches: %d\n", prodCount, prodAbove64, bigMismatch)
}

// ------------------------------------------------------------------------------------------------ larsen

func cmdLarsen(args []string) {
	fs := flag.NewFlagSet("larsen", flag.ExitOnError)
	M := fs.Int64("M", 30, "largest modulus")
	K := fs.Int("K", 24, "primes = -1 mod qL per class")
	fs.Parse(args)
	cs := classes(*M)
	var nFail, nCrit, nCritAlt, nOne, nCtlRedundant, nCtlDrop4, nFullFail int
	var disagree, disagreeAlt, ctlRedundantDis, ctlDrop4Dis []string
	var failList []string
	var witnessesOK, splitOK int
	for _, c := range cs {
		r, m := c.r, c.m
		p0 := leastP0(r, m)
		qL := lcm(4, m, (p0-1)/2)
		ps := primesIn(qL-1, qL, *K, p0)
		failed := false
		var firstWit string
		check := func(idx []int) {
			Pi, piq := prod(ps, idx, qL)
			n := new(big.Int).Mul(big.NewInt(p0), Pi)
			nr := bmod(n, m) == r
			nd := bmod(new(big.Int).Sub(n, big.NewInt(1)), p0-1) == 0
			if piq == 1 && nr && !nd {
				if !failed {
					fp := []int64{}
					for _, i := range idx {
						fp = append(fp, ps[i])
					}
					firstWit = fmt.Sprint(fp)
				}
				failed = true
			}
			if piq != 1 || !nr {
				// cannot happen for an even product of primes = -1 mod qL with m | qL
				fmt.Fprintf(os.Stderr, "unexpected: %d mod %d %v\n", r, m, idx)
			}
		}
		subsets(len(ps), 2, check)
		pairFail := failed
		subsets(len(ps), 4, check)
		if failed {
			nFail++
			failList = append(failList, fmt.Sprintf("%d mod %d (p0=%d, v2=%d, wit %s)", r, m, p0, v2(p0-1), firstWit))
			if pairFail {
				witnessesOK++
			}
			// why: the primes = -1 mod qL fall into two classes mod 2^v; check both occur
			pw := int64(1) << uint(v2(p0-1))
			seen := map[int64]bool{}
			for _, p := range ps {
				seen[p%pw] = true
			}
			if len(seen) == 2 {
				splitOK++
			}
		}
		// the stated criterion: 8 | p0-1 and 2^{v2(p0-1)} does not divide lcm(4,m)
		v := v2(p0 - 1)
		crit := v >= 3 && lcm(4, m)%(int64(1)<<uint(v)) != 0
		if crit {
			nCrit++
		}
		if crit != failed {
			disagree = append(disagree, fmt.Sprintf("%d mod %d", r, m))
		}
		// equivalent form: p0-1 does not divide qL
		alt := qL%(p0-1) != 0
		if alt {
			nCritAlt++
		}
		if alt != failed {
			disagreeAlt = append(disagreeAlt, fmt.Sprintf("%d mod %d", r, m))
		}
		// control 1 (redundancy of "8 | p0-1"): the criterion without it must agree too, since 4 | lcm(4,m)
		critNo8 := lcm(4, m)%(int64(1)<<uint(v)) != 0
		if critNo8 != failed {
			nCtlRedundant++
			ctlRedundantDis = append(ctlRedundantDis, fmt.Sprintf("%d mod %d", r, m))
		}
		// control 2 (must fail): drop the 4 from lcm(4,m), i.e. "2^{v2(p0-1)} does not divide m"
		critDrop4 := m%(int64(1)<<uint(v)) != 0
		if critDrop4 != failed {
			nCtlDrop4++
			if len(ctlDrop4Dis) < 5 {
				ctlDrop4Dis = append(ctlDrop4Dis, fmt.Sprintf("%d mod %d", r, m))
			}
		}
		// the one-product test: one product, the first two primes = -1 mod qL
		n1 := new(big.Int).Mul(big.NewInt(p0), new(big.Int).Mul(big.NewInt(ps[0]), big.NewInt(ps[1])))
		if bmod(new(big.Int).Sub(n1, big.NewInt(1)), p0-1) != 0 {
			nOne++
		}
		// positive/negative control: the same search with the full modulus lcm(4,m,p0-1) must find nothing
		q0 := lcm(4, m, p0-1)
		ps0 := primesIn(q0-1, q0, 12, p0)
		ff := false
		for _, k := range []int{2, 4} {
			subsets(len(ps0), k, func(idx []int) {
				Pi, _ := prod(ps0, idx, q0)
				n := new(big.Int).Mul(big.NewInt(p0), Pi)
				if bmod(new(big.Int).Sub(n, big.NewInt(1)), p0-1) != 0 {
					ff = true
				}
			})
		}
		if ff {
			nFullFail++
		}
	}
	sort.Strings(disagree)
	fmt.Printf("larsen: reduced classes r mod m, 2 <= m <= %d: %d; qL = lcm(4, m, (p0-1)/2); %d primes = -1 (mod qL) per class, all pairs and all 4-sets\n", *M, len(cs), *K)
	fmt.Printf("classes with a product Pi = 1 (mod qL), n = r (mod m), p0-1 not dividing n-1: %d (a pair already fails in %d)\n", nFail, witnessesOK)
	fmt.Printf("  in every failing class the %d primes meet both classes -1 and 2^(v-1)-1 mod 2^v: %d of %d\n", *K, splitOK, nFail)
	fmt.Printf("stated criterion (8 | p0-1 and 2^v2(p0-1) does not divide lcm(4,m)) holds in %d classes; disagreements with the search: %d %v\n", nCrit, len(disagree), disagree)
	fmt.Printf("equivalent form (p0-1 does not divide qL) holds in %d classes; disagreements: %d %v\n", nCritAlt, len(disagreeAlt), disagreeAlt)
	fmt.Printf("the clause 8 | p0-1 is implied by the second (4 | lcm(4,m)): criterion without it disagrees in %d classes %v (expected 0)\n", nCtlRedundant, ctlRedundantDis)
	fmt.Printf("control (must fail): '2^v2(p0-1) does not divide m' in place of lcm(4,m) disagrees in %d classes, e.g. %v\n", nCtlDrop4, ctlDrop4Dis)
	fmt.Printf("one-product test (first two primes): fails in %d classes\n", nOne)
	fmt.Printf("control: the same search with q0 = lcm(4, m, p0-1) and 12 primes finds a failure in %d classes (must be 0)\n", nFullFail)
	fmt.Printf("products formed: %d (above 2^64: %d); int64 running residue vs math/big mismatches: %d\n", prodCount, prodAbove64, bigMismatch)
	fmt.Println("failing classes:")
	for _, s := range failList {
		fmt.Println("  ", s)
	}
}

// ------------------------------------------------------------------------------------------------ lemma18

func factor(n int64) []int64 {
	var f []int64
	if n < 0 {
		n = -n
	}
	for p := int64(2); p*p <= n; p++ {
		if n%p == 0 {
			f = append(f, p)
			for n%p == 0 {
				n /= p
			}
		}
	}
	if n > 1 {
		f = append(f, n)
	}
	return f
}

// Carmichael lambda of n >= 1
func carLambda(n int64) int64 {
	l := int64(1)
	for _, p := range factor(n) {
		e := 0
		pe := int64(1)
		for n%(pe*p) == 0 {
			pe *= p
			e++
		}
		var t int64
		if p == 2 {
			switch {
			case e == 1:
				t = 1
			case e == 2:
				t = 2
			default:
				t = pe / 4
			}
		} else {
			t = pe / p * (p - 1)
		}
		l = lcm(l, t)
	}
	return l
}

func powmod(b, e, m int64) int64 {
	B := big.NewInt(mod(b, m))
	return new(big.Int).Exp(B, big.NewInt(e), big.NewInt(m)).Int64()
}

// u (a unit mod M) has odd multiplicative order mod M
func oddOrder(u, M int64) bool {
	if M <= 2 {
		return true
	}
	l := carLambda(M)
	for l%2 == 0 {
		l /= 2
	}
	return powmod(u, l, M) == 1%M
}

func invmod(a, m int64) int64 {
	return new(big.Int).ModInverse(big.NewInt(mod(a, m)), big.NewInt(m)).Int64()
}

// Lemma 18's conclusion for the class r mod m with g = 1 and P = product of ps (distinct odd primes):
// lambda(P)/2 an integer prime to 2m (so every prime of P is 3 mod 4), P prime to m and to lambda(P)/2,
// r^{-1} P of odd order mod m, P of odd order mod lambda(P)/2.
func lemma18OK(r, m int64, ps []int64) bool {
	P := int64(1)
	L := int64(1)
	for _, p := range ps {
		if p%4 != 3 || m%p == 0 {
			return false
		}
		P *= p
		L = lcm(L, p-1)
	}
	Lh := L / 2
	if gcd(Lh, 2*m) != 1 || gcd(Lh, P) != 1 {
		return false
	}
	if !oddOrder(mod(invmod(r, m)*mod(P, m), m), m) {
		return false
	}
	return Lh == 1 || oddOrder(mod(P, Lh), Lh)
}

func cmdLemma18(args []string) {
	fs := flag.NewFlagSet("lemma18", flag.ExitOnError)
	M := fs.Int64("M", 30, "largest modulus")
	fs.Parse(args)
	cs := classes(*M)
	var small []int64
	for p := int64(3); p < 600; p++ {
		if p%4 == 3 && isPrime(p) {
			small = append(small, p)
		}
	}
	var nP1, nOne, n23, nNone, ruleBad, ruleNoFermatBad int
	var none []string
	for _, c := range cs {
		r, m := c.r, c.m
		if oddOrder(r, m) {
			nP1++
			continue
		}
		one := false
		for p := int64(3); p <= 100000; p++ {
			if p%4 == 3 && m%p != 0 && isPrime(p) && lemma18OK(r, m, []int64{p}) {
				one = true
				break
			}
		}
		fermatOK := true
		for _, l := range []int64{3, 5, 17, 257, 65537} {
			if m%l == 0 && mod(r, l) == 1 {
				fermatOK = false
			}
		}
		rule := (m%4 != 0 || r%4 == 3) && fermatOK
		ruleNoF := m%4 != 0 || r%4 == 3
		if rule != one {
			ruleBad++
		}
		if ruleNoF != one {
			ruleNoFermatBad++
		}
		if one {
			nOne++
			continue
		}
		found := false
		for j := 1; j < len(small) && !found; j++ {
			for i := 0; i < j && !found; i++ {
				if lemma18OK(r, m, []int64{small[i], small[j]}) {
					found = true
				}
			}
		}
		for k := 2; k < len(small) && !found; k++ {
			for j := 1; j < k && !found; j++ {
				for i := 0; i < j && !found; i++ {
					if lemma18OK(r, m, []int64{small[i], small[j], small[k]}) {
						found = true
					}
				}
			}
		}
		if found {
			n23++
		} else {
			nNone++
			none = append(none, fmt.Sprintf("%d mod %d", r, m))
		}
	}
	// cross-check oddOrder against brute force for small moduli
	var bfBad, bfN int
	for M2 := int64(3); M2 <= 400; M2++ {
		for u := int64(1); u < M2; u++ {
			if gcd(u, M2) != 1 {
				continue
			}
			o := int64(1)
			x := u % M2
			for x != 1 {
				x = x * u % M2
				o++
			}
			bfN++
			if (o%2 == 1) != oddOrder(u, M2) {
				bfBad++
			}
		}
	}
	fmt.Printf("lemma18 (g = 1): reduced classes r mod m, 2 <= m <= %d: %d\n", *M, len(cs))
	fmt.Printf("P = 1 (r of odd order mod m): %d; a single prime <= 10^5: %d; two or three primes < 600: %d; none: %d %v\n", nP1, nOne, n23, nNone, none)
	fmt.Printf("single-prime rule ('4 does not divide m or r = 3 mod 4, and r != 1 mod every Fermat prime dividing m') disagrees in %d classes (expected 0)\n", ruleBad)
	fmt.Printf("control (must fail): the rule without the Fermat-prime clause disagrees in %d classes\n", ruleNoFermatBad)
	fmt.Printf("oddOrder vs brute-force order, all units mod M, 3 <= M <= 400: %d comparisons, %d disagreements\n", bfN, bfBad)
}

// ------------------------------------------------------------------------------------------------ example

func cmdExample() {
	// (a,b) = (1,5), P = p0 = 23, class 23 mod 30, q0 = 660
	a, b, p0, m, r := int64(1), int64(5), int64(23), int64(30), int64(23)
	M := (p0 - a) / 2 // 11
	adm := p0%4 == mod(a+2, 4) && b%p0 != 0 && gcd(M, b*p0) == 1 && oddOrder(mod(b*invmod(p0, M), M), M) && !inE(b*p0)
	// a0 = 59 mod 660 as printed
	q0, a0 := int64(660), int64(59)
	ord := int64(1)
	for x := a0 % q0; x != 1; x = x * a0 % q0 {
		ord++
	}
	l0 := lcm(2, ord)
	sq := a0 * a0 % q0
	fmt.Printf("example (1,5), p0 = 23: admissible multiplier %v (M = %d, b/p0 = %d mod %d)\n", adm, M, mod(b*invmod(p0, M), M), M)
	fmt.Printf("  a0 = 59: gcd(a0,660) = %d, gcd(a0-1,660) = %d, ord = %d, l0 = %d (l0 mod 4 = %d), a0^2 = %d mod 660: mod 30 -> %d, mod 11 -> %d (targets 1, %d)\n",
		gcd(a0, q0), gcd(a0-1, q0), ord, l0, l0%4, sq, sq%30, sq%11, mod(b*invmod(p0, 11), 11))
	ps := primesIn(a0, q0, 12, p0)
	bad, cnt := 0, 0
	for _, k := range []int{2, 12} {
		if k > len(ps) {
			continue
		}
		subsets(len(ps), k, func(idx []int) {
			Pi, _ := prod(ps, idx, q0)
			n := new(big.Int).Mul(big.NewInt(p0), Pi)
			cnt++
			if bmod(n, m) != r || bmod(new(big.Int).Sub(n, big.NewInt(b)), p0-a) != 0 {
				bad++
			}
		})
	}
	// control: products of 3 primes (omega = 3, not 2 mod 10) must break one condition
	cbad, ccnt := 0, 0
	subsets(len(ps), 3, func(idx []int) {
		Pi, _ := prod(ps, idx, q0)
		n := new(big.Int).Mul(big.NewInt(p0), Pi)
		ccnt++
		if bmod(n, m) != r || bmod(new(big.Int).Sub(n, big.NewInt(b)), p0-a) != 0 {
			cbad++
		}
	})
	fmt.Printf("  products of 2 primes = 59 (mod 660): %d, with n = 23 (mod 30) and 22 | n - 5 failing in %d\n", cnt, bad)
	fmt.Printf("  control (must fail): products of 3 such primes break a condition in %d of %d\n", cbad, ccnt)
	adm7 := p0%4 == mod(a+2, 4) && 7%p0 != 0 && gcd(M, 7*p0) == 1 && oddOrder(mod(7*invmod(p0, M), M), M) && !inE(7*p0)
	fmt.Printf("  control: p0 = 23 admissible for (1,7): %v (7 mod 11 has order %d)\n", adm7, func() int64 {
		o := int64(1)
		for x := int64(7); x != 1; x = x * 7 % 11 {
			o++
		}
		return o
	}())
}

func main() {
	if len(os.Args) < 2 {
		fmt.Println("usage: reduced-classes device|larsen|lemma18|example [flags]")
		os.Exit(2)
	}
	switch os.Args[1] {
	case "device":
		cmdDevice(os.Args[2:])
	case "larsen":
		cmdLarsen(os.Args[2:])
	case "lemma18":
		cmdLemma18(os.Args[2:])
	case "example":
		cmdExample()
	default:
		fmt.Println("unknown subcommand")
		os.Exit(2)
	}
}
