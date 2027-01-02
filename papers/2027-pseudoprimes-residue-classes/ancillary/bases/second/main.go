// main.go: drivers for the checks. Usage: rt271 <cmd> [args]
//   selftest
//   census A0 A1 M [onlyTrue]  all even classes r mod m, 2 <= m <= M, bases A0..A1: direct vs criterion
//   families N                 a <= N: class (B) or a Zsigmondy class (A), verified directly
//   least A M                  least failing modulus for a <= A, direct scan up to M (or the note's value)
//   kill A0 A1 M T             Theorem 3 on failing classes mod m <= M: direct killing for t <= max(T, 2 t0)
//   named                      the named classes of the note
package main

import (
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"sort"
	"strconv"
	"sync"
)

func atoi(s string) uint64 {
	v, err := strconv.ParseUint(s, 10, 64)
	if err != nil {
		panic(err)
	}
	return v
}

func main() {
	initPrimes(4000000)
	if len(os.Args) < 2 {
		fmt.Println("usage")
		return
	}
	switch os.Args[1] {
	case "selftest":
		selftest()
	case "census":
		only := len(os.Args) > 5 && os.Args[5] == "onlyTrue"
		census(atoi(os.Args[2]), atoi(os.Args[3]), atoi(os.Args[4]), only)
	case "families":
		families(atoi(os.Args[2]))
	case "least":
		least(atoi(os.Args[2]), atoi(os.Args[3]))
	case "kill":
		kill(atoi(os.Args[2]), atoi(os.Args[3]), atoi(os.Args[4]), atoi(os.Args[5]))
	case "killlist":
		var l []uint64
		for _, x := range os.Args[4:] {
			l = append(l, atoi(x))
		}
		killList(l, atoi(os.Args[2]), atoi(os.Args[3]))
	case "random":
		randomClasses(atoi(os.Args[2]), atoi(os.Args[3]), atoi(os.Args[4]))
	case "named":
		named()
	default:
		fmt.Println("unknown command")
	}
}

var fails = 0

func check(cond bool, msg string, args ...interface{}) {
	if !cond {
		fails++
		fmt.Printf("FAIL: "+msg+"\n", args...)
	}
}

func selftest() {
	rng := rand.New(rand.NewSource(271))
	// mulmod vs big, with products above 2^64
	big64 := 0
	for i := 0; i < 200000; i++ {
		a, b, m := rng.Uint64(), rng.Uint64(), rng.Uint64()>>uint(rng.Intn(60))
		if m == 0 {
			m = 1
		}
		A, B, M := new(big.Int).SetUint64(a%m), new(big.Int).SetUint64(b%m), new(big.Int).SetUint64(m)
		P := new(big.Int).Mul(A, B)
		if P.BitLen() > 64 {
			big64++
		}
		P.Mod(P, M)
		check(P.Uint64() == mulmod(a, b, m), "mulmod %d %d %d", a, b, m)
	}
	fmt.Printf("mulmod: 200000 triples, %d with product >= 2^64: ok\n", big64)
	// order vs naive
	cnt := 0
	for a := uint64(2); a <= 60; a++ {
		for n := uint64(1); n <= 3000; n++ {
			if gcd(a, n) != 1 {
				continue
			}
			check(order(a, n) == orderNaive(a, n), "order %d %d", a, n)
			cnt++
		}
	}
	fmt.Printf("order vs naive: %d pairs\n", cnt)
	// crt vs brute
	for i := 0; i < 20000; i++ {
		m1, m2 := uint64(rng.Intn(200)+1), uint64(rng.Intn(200)+1)
		r1, r2 := uint64(rng.Intn(int(m1))), uint64(rng.Intn(int(m2)))
		x, L, ok := crt(r1, m1, r2, m2)
		found := false
		var xb uint64
		for y := uint64(0); y < lcm(m1, m2); y++ {
			if y%m1 == r1 && y%m2 == r2 {
				found = true
				xb = y
				break
			}
		}
		check(ok == found && (!ok || (x == xb && L == lcm(m1, m2))), "crt %d %d %d %d", r1, m1, r2, m2)
	}
	fmt.Println("crt vs brute: 20000 systems")
	// Lemma 2.2 periodicity mod 4a, and failure of period 2a (control)
	bad2a := 0
	for a := uint64(2); a <= 200; a++ {
		badThis := false
		for n := uint64(1); n <= 20000; n += 2 {
			if gcd(n, a) != 1 {
				continue
			}
			j := jacobiBig(a, n)
			j4 := jacobiBig(a, n+4*a)
			check(j == j4, "period 4a: a=%d n=%d", a, n)
			if j != jacobiBig(a, n+2*a) {
				badThis = true
			}
		}
		if badThis {
			bad2a++
		}
	}
	fmt.Printf("Lemma 2.2 period 4a: a<=200, odd n<=20000: ok; control period 2a fails for %d of 199 bases\n", bad2a)
	// own chi (crit.go) vs Jacobi; conductor: chi not periodic mod f/p
	for a := uint64(2); a <= 1000; a++ {
		c := newCrit(a)
		for n := uint64(1); n <= 4000; n += 2 {
			if gcd(n, a) != 1 {
				continue
			}
			check(c.chi(n) == jacobiBig(a, n), "chi a=%d n=%d", a, n)
		}
		// conductor exactly f
		for _, p := range primesOf(c.f) {
			fp := c.f / p
			periodic := true
			for x := uint64(1); x < c.f && periodic; x++ {
				if gcd(x, c.f) != 1 {
					continue
				}
				for y := x + fp; y < c.f; y += fp {
					if gcd(y, c.f) == 1 && c.chi(y) != c.chi(x) {
						periodic = false
						break
					}
				}
			}
			// periodic means: chi constant on each class mod f/p (among units); must be false
			if periodic {
				// stronger test: compare chi(x) with chi(x + fp) only
				check(false, "conductor: a=%d f=%d periodic mod f/%d", a, c.f, p)
			}
		}
	}
	fmt.Println("chi(own) = Jacobi for a<=1000, odd n<=4000; conductor exactly f for a<=1000")
	if fails == 0 {
		fmt.Println("SELFTEST PASSED")
	} else {
		fmt.Printf("SELFTEST: %d failures\n", fails)
	}
}

func boolInt(b bool) int {
	if b {
		return 1
	}
	return 0
}

type baseStat struct {
	a                                   uint64
	classes, pw, iii2, failing          int
	disIII, disIIIs, disNoRoom, lemma43 int
	witChecked, witBad, starChecked     int
	starBad, bounded, boundedContra     int
	leastM, leastR                      uint64
	failList                            [][2]uint64
}

func census(A0, A1, M uint64, onlyTrue bool) {
	var bases []uint64
	for a := A0; a <= A1; a++ {
		if onlyTrue && !thm2(a) {
			continue
		}
		bases = append(bases, a)
	}
	stats := make([]baseStat, len(bases))
	var wg sync.WaitGroup
	sem := make(chan struct{}, 8)
	for idx, a := range bases {
		wg.Add(1)
		sem <- struct{}{}
		go func(idx int, a uint64) {
			defer wg.Done()
			defer func() { <-sem }()
			stats[idx] = censusBase(a, M)
		}(idx, a)
	}
	wg.Wait()
	var tot baseStat
	predTrueFail, wrongTrueFail := 0, 0
	nTrue := 0
	for _, st := range stats {
		pred := thm2(st.a)
		if pred {
			nTrue++
		}
		lm := ""
		if st.failing > 0 {
			lm = fmt.Sprintf(" least %d mod %d", st.leastR, st.leastM)
		}
		fmt.Printf("a=%d pred=%v classes=%d (i)-(iii)=%d failing=%d disIII=%d disIIIs=%d ctrlNoRoom=%d%s\n",
			st.a, pred, st.classes, st.pw, st.failing, st.disIII, st.disIIIs, st.disNoRoom, lm)
		if pred && st.failing > 0 {
			predTrueFail++
		}
		if thm2Wrong(st.a) && st.failing > 0 {
			wrongTrueFail++
		}
		tot.classes += st.classes
		tot.pw += st.pw
		tot.iii2 += st.iii2
		tot.failing += st.failing
		tot.disIII += st.disIII
		tot.disIIIs += st.disIIIs
		tot.disNoRoom += st.disNoRoom
		tot.lemma43 += st.lemma43
		tot.witChecked += st.witChecked
		tot.witBad += st.witBad
		tot.starChecked += st.starChecked
		tot.starBad += st.starBad
		tot.bounded += st.bounded
		tot.boundedContra += st.boundedContra
	}
	fmt.Printf("TOTAL bases=%d (predicted PW-true %d) M=%d: even classes %d, with (i),(ii) %d, (i)-(iii) %d, failing %d\n",
		len(bases), nTrue, M, tot.classes, tot.iii2, tot.pw, tot.failing)
	fmt.Printf("TOTAL disagreements criterion vs direct: (iii) %d, (iii*) %d; Lemma 4.3 violations %d\n",
		tot.disIII, tot.disIIIs, tot.lemma43)
	fmt.Printf("TOTAL witnesses: (iii) literal %d checked, %d bad; (iii*) literal %d checked, %d bad; bounded search (m<=120, j<1024): %d classes, %d contradictions\n",
		tot.witChecked, tot.witBad, tot.starChecked, tot.starBad, tot.bounded, tot.boundedContra)
	fmt.Printf("TOTAL predicted PW-true bases with a failing class: %d (must be 0)\n", predTrueFail)
	fmt.Printf("CONTROL criterion without room condition: %d disagreements (must be > 0 if some S- prime has no room)\n", tot.disNoRoom)
	fmt.Printf("CONTROL thm2 with 1 mod 4 in place of 1 mod 8: %d predicted-true bases with failing classes (must be > 0)\n", wrongTrueFail)
	if tot.disIII == 0 && tot.disIIIs == 0 && tot.lemma43 == 0 && tot.witBad == 0 && tot.starBad == 0 && tot.boundedContra == 0 && predTrueFail == 0 {
		fmt.Println("CENSUS PASSED")
	} else {
		fmt.Println("CENSUS FAILED")
	}
}

func censusBase(a, M uint64) baseStat {
	b := newBase(a)
	c := newCrit(a)
	st := baseStat{a: a}
	rng := rand.New(rand.NewSource(int64(a)))
	for m := uint64(2); m <= M; m += 2 {
		for r := uint64(0); r < m; r++ {
			g := gcd(r, m)
			if g%2 != 0 {
				continue
			}
			st.classes++
			i := b.condI(r, m)
			if !i {
				continue
			}
			ii := b.condII(r, m)
			iii := b.condIII(r, m)
			star, w := b.condIIIstar(r, m)
			if star {
				if !ii || !iii {
					st.lemma43++
				}
				if rng.Intn(64) == 0 {
					st.starChecked++
					if !b.verifyStar(r, m, w) {
						st.starBad++
					}
				}
			}
			if !ii {
				continue
			}
			st.iii2++
			ci, cs := c.thm1(r, m, false)
			_, csN := c.thm1(r, m, true)
			if ci != iii {
				st.disIII++
				if st.disIII < 5 {
					fmt.Printf("DIS(iii) a=%d %d mod %d direct=%v crit=%v\n", a, r, m, iii, ci)
				}
			}
			if cs != star {
				st.disIIIs++
				if st.disIIIs < 5 {
					fmt.Printf("DIS(iii*) a=%d %d mod %d direct=%v crit=%v\n", a, r, m, star, cs)
				}
			}
			if csN != star {
				st.disNoRoom++
			}
			if m <= 120 {
				st.bounded++
				found := false
				for j := uint64(0); j < 1024 && !found; j++ {
					k := new(big.Int).SetUint64(r + j*m)
					if k.Sign() > 0 && b.verifyIIIwitness(k, r, m) {
						found = true
					}
				}
				if found && !iii {
					st.boundedContra++
				}
			}
			if iii {
				st.pw++
				failing := !star
				if failing || rng.Intn(256) == 0 {
					st.witChecked++
					k := b.condIIIwitness(r, m)
					if !b.verifyIIIwitness(k, r, m) {
						st.witBad++
					}
				}
				if failing {
					st.failing++
					if st.leastM == 0 {
						st.leastM, st.leastR = m, r
					}
					if len(st.failList) < 100000 {
						st.failList = append(st.failList, [2]uint64{r, m})
					}
				}
			}
		}
	}
	return st
}

// isFailingDirect: (i), (ii), (iii) with literal witness, not (iii*), all from the definitions.
func isFailingDirect(b *baseInfo, r, m uint64) (bool, string) {
	g := gcd(r, m)
	if g%2 != 0 {
		return false, "g odd"
	}
	if !b.condI(r, m) {
		return false, "(i) fails"
	}
	if !b.condII(r, m) {
		return false, "(ii) fails"
	}
	if !b.condIII(r, m) {
		return false, "(iii) fails"
	}
	k := b.condIIIwitness(r, m)
	if !b.verifyIIIwitness(k, r, m) {
		return false, "(iii) witness bad"
	}
	if ok, w := b.condIIIstar(r, m); ok {
		if !b.verifyStar(r, m, w) {
			return false, "(iii*) witness bad"
		}
		return false, "(iii*) holds"
	}
	return true, "failing"
}

const ZB = 20000000
const QB = 20000000

var sieve []bool

func makeSieve(n uint64) {
	if sieve != nil {
		return
	}
	comp := make([]bool, n+1)
	sieve = make([]bool, n+1)
	for i := uint64(2); i <= n; i++ {
		if !comp[i] {
			sieve[i] = true
			for j := i * i; j <= n; j += i {
				comp[j] = true
			}
		}
	}
}

// Zsigmondy prime: least prime q = 1 mod 2p, q < bound, with ord_a(q) = p (a primitive prime divisor of a^p - 1);
// 0 if none below the bound.
func zsigPrime(a, p, bound uint64) uint64 {
	makeSieve(QB)
	for q := 2*p + 1; q < bound; q += 2 * p {
		if !sieve[q] || a%q == 0 {
			continue
		}
		if powmod(a, p, q) == 1 && a%q != 1 {
			return q
		}
	}
	return 0
}

func head(x []uint64, n int) []uint64 {
	if len(x) > n {
		return x[:n]
	}
	return x
}

// typeA: g = 2q, l = ord_a(q), class gR mod gQ with alpha1 = R mod Q, = g^{-1} mod l, chi(alpha1) = -1; verified by
// the definitions. Also the control with chi(alpha1) = +1 (okc = control not failing).
func typeA(b *baseInfo, c *critInfo, q, Q uint64) (ok, okc bool, cls string) {
	g := 2 * q
	l := order(b.a, q)
	gi := invmod(g%l, l)
	var R, Rc uint64
	for x := uint64(1); x < Q || (Q == 1 && x == 1); x++ {
		if gcd(x, Q) != 1 {
			continue
		}
		al, _, okk := crt(x%Q, Q, gi, l)
		if !okk {
			continue
		}
		if gcd(al, c.f) != 1 {
			continue
		}
		v := c.chi(al % c.f)
		if R == 0 && v == -1 {
			R = x
		}
		if Rc == 0 && v == 1 {
			Rc = x
		}
		if R != 0 && Rc != 0 {
			break
		}
	}
	if R == 0 {
		return false, true, "no R with chi(alpha1) = -1"
	}
	m := g * Q
	ok, why := isFailingDirect(b, g*R%m, m)
	cls = fmt.Sprintf("class %d mod %d: %s", g*R%m, m, why)
	okc = true
	if Rc != 0 {
		f2, _ := isFailingDirect(b, g*Rc%m, m)
		okc = !f2
	}
	return
}

func isPrimeBig(q uint64) bool {
	if q < 4000000*4000000/1000 {
		return isPrime(q)
	}
	return new(big.Int).SetUint64(q).ProbablyPrime(30)
}

func families(N uint64) {
	nTrue, nB, okB, ctrlB, ctrlA, ctrlNP, nNP := 0, 0, 0, 0, 0, 0, 0
	nZ, okZ, nAforms, okQ, nNotT2 := 0, 0, 0, 0, 0
	var maxq, maxqa, maxqQ, maxqQa uint64
	var noZ, noQ, uncovered []uint64
	var zlist []string
	makeSieve(QB)
	var trueList []uint64
	for a := uint64(2); a <= N; a++ {
		b := newBase(a)
		c := newCrit(a)
		T1, T2 := c.T1(), c.T2()
		check((T1 && T2) == thm2(a), "T1 and T2 vs explicit form, a=%d", a)
		if T1 && T2 {
			nTrue++
			trueList = append(trueList, a)
			continue
		}
		if !T1 {
			nB++
			p := c.Sminus[0]
			var g uint64
			if p != 2 {
				g = 2 * ipow(p, vp(a, p))
			} else if a%2 == 0 {
				g = ipow(2, vp(a, 2))
			} else {
				g = 4
			}
			rad := uint64(1)
			for _, x := range primesOf(2 * a) {
				rad *= x
			}
			Q := lcm(c.f, rad/p)
			// R: unit mod Q with chi(R) = -1 (and a control with chi(R) = +1)
			var R, Rc uint64
			for x := uint64(1); x < Q*2+2; x++ {
				if gcd(x, Q) != 1 {
					continue
				}
				if R == 0 && c.chi(x%c.f) == -1 {
					R = x % Q
				}
				if Rc == 0 && c.chi(x%c.f) == 1 {
					Rc = x % Q
				}
			}
			m := g * Q
			ok, why := isFailingDirect(b, g*R%m, m)
			if ok {
				okB++
			} else {
				fmt.Printf("B FAIL a=%d class %d mod %d: %s\n", a, g*R%m, m, why)
			}
			okc, _ := isFailingDirect(b, g*Rc%m, m)
			if !okc {
				ctrlB++
			}
			check(ok, "(B) a=%d", a)
		}
		if !T2 {
			rad := uint64(1)
			for _, x := range primesOf(2 * a) {
				rad *= x
			}
			// (1) Zsigmondy class: p = an odd prime of s, q a primitive prime divisor of a^p - 1 with q < ZB
			var p, q uint64
			for _, x := range primesOf(c.s) {
				if x != 2 {
					if qq := zsigPrime(a, x, ZB); qq != 0 {
						p, q = x, qq
						break
					}
				}
			}
			if q != 0 {
				nZ++
				if q > maxq {
					maxq, maxqa = q, a
				}
				check(order(a, q) == p, "zsig order a=%d q=%d", a, q)
				okAll := true
				forms := []uint64{lcm(c.f, rad) / p}
				if T1 {
					forms = append(forms, c.f/p)
				}
				for _, Q := range forms {
					ok, okc, cls := typeA(b, c, q, Q)
					if !ok {
						okAll = false
						fmt.Printf("Zsig FAIL a=%d p=%d q=%d %s\n", a, p, q, cls)
					}
					if okc {
						ctrlA++
					}
					nAforms++
				}
				if okAll {
					okZ++
				}
				if len(zlist) < 40 {
					zlist = append(zlist, fmt.Sprintf("%d:p=%d,q=%d", a, p, q))
				}
			} else {
				noZ = append(noZ, a)
			}
			// (2) the note's type A: least prime q < QB, q not dividing 2a, with l = ord_a(q) odd, an odd prime
			// p | gcd(l, s), f not dividing l
			found := false
			for qq := uint64(3); qq < QB && !found; qq += 2 {
				if !sieve[qq] || a%qq == 0 {
					continue
				}
				l := order(a, qq)
				if l%2 == 0 || l%c.f == 0 {
					continue
				}
				for _, x := range primesOf(c.s) {
					if x == 2 || l%x != 0 {
						continue
					}
					found = true
					forms := []uint64{lcm(c.f, rad) / x}
					if T1 {
						forms = append(forms, c.f/x)
					}
					allok := true
					for _, Q := range forms {
						ok, _, cls := typeA(b, c, qq, Q)
						if !ok {
							allok = false
							fmt.Printf("TypeA FAIL a=%d p=%d q=%d %s\n", a, x, qq, cls)
						}
					}
					if allok {
						okQ++
					}
					if qq > maxqQ {
						maxqQ, maxqQa = qq, a
					}
					break
				}
			}
			if !found {
				noQ = append(noQ, a)
			}
			if q == 0 && !found {
				uncovered = append(uncovered, a)
			}
			nNotT2++
			// control: a prime q with ord_a(q) odd but no odd prime of s dividing it, Q = f/p (p = least odd
			// prime of s): (iii*) must hold or the class must fail (i)-(iii), i.e. not failing
			if T1 {
				var p0 uint64
				for _, x := range primesOf(c.s) {
					if x != 2 {
						p0 = x
						break
					}
				}
				for qq := uint64(3); qq < 100000; qq += 2 {
					if !sieve[qq] || a%qq == 0 {
						continue
					}
					o := order(a, qq)
					if o%2 == 1 && gcd(o, c.s) == 1 {
						ok, _, _ := typeA(b, c, qq, c.f/p0)
						nNP++
						if !ok {
							ctrlNP++
						}
						break
					}
				}
			}
		}
	}
	fmt.Printf("bases 2..%d: predicted PW-true %d\n", N, nTrue)
	if N >= 200 {
		var l []uint64
		for _, a := range trueList {
			if a <= 200 {
				l = append(l, a)
			}
		}
		fmt.Printf("PW-true <= 200 (%d): %v\n", len(l), l)
	}
	fmt.Printf("(B) classes (T1 false): %d built, %d failing by the definitions; control chi(R)=+1 not failing: %d of %d\n", nB, okB, ctrlB, nB)
	fmt.Printf("T2 false: %d bases\n", nNotT2)
	fmt.Printf("(A1) Zsigmondy (q primitive prime divisor of a^p-1, q < %d): %d bases, %d with every form failing by the definitions (%d classes); control with chi(alpha1)=+1 not failing (must be all): %d of %d\n", ZB, nZ, okZ, nAforms, ctrlA, nAforms)
	fmt.Printf("     no Zsigmondy prime below the bound for %d bases (first: %v)\n", len(noZ), head(noZ, 30))
	fmt.Printf("     sample: %v\n", zlist)
	fmt.Printf("     largest Zsigmondy prime used: %d (a=%d)\n", maxq, maxqa)
	fmt.Printf("(A2) note-type q (l odd, odd p | gcd(l,s), f not dividing l), least q < %d: %d bases with all forms failing; none found for %v; largest q %d (a=%d)\n", QB, okQ, noQ, maxqQ, maxqQa)
	fmt.Printf("     bases with T2 false covered by neither: %v (must be empty)\n", uncovered)
	fmt.Printf("control (A) with q of odd order prime to s: %d of %d not failing (all must be)\n", ctrlNP, nNP)
	sort.Slice(trueList, func(i, j int) bool { return trueList[i] < trueList[j] })
	if fails == 0 {
		fmt.Println("FAMILIES PASSED")
	} else {
		fmt.Printf("FAMILIES: %d failures\n", fails)
	}
}

// the list of least failing classes, a <= 100 (Remark 6.9 of the paper)
var noteLeast = map[uint64][2]uint64{3: {26, 104}, 5: {8, 20}, 6: {38, 304}, 7: {174, 232}, 10: {62, 496}, 11: {794, 3176},
	12: {74, 296}, 13: {8, 52}, 14: {430, 688}, 15: {22, 264}, 18: {42, 112}, 19: {458, 1832}, 20: {8, 20}, 21: {8, 84},
	22: {134, 1072}, 23: {1662, 2216}, 24: {38, 304}, 26: {158, 1264}, 27: {218, 872}, 28: {678, 904}, 29: {8, 116},
	30: {14, 560}, 31: {6702, 8936}, 33: {74, 814}, 34: {618, 1648}, 35: {946, 1720}, 37: {8, 148}, 38: {838, 6704},
	39: {14, 728}, 40: {62, 496}, 42: {26, 1456}, 43: {346, 1384}, 44: {4666, 18664}, 45: {8, 60}, 46: {1390, 2224},
	47: {5646, 7528}, 48: {26, 104}, 50: {150, 400}, 51: {14, 952}, 52: {8, 52}, 53: {8, 212}, 54: {38, 304},
	55: {46, 920}, 56: {430, 688}, 57: {458, 1374}, 58: {2206, 17648}, 59: {1418, 5672}, 60: {22, 264}, 61: {8, 244},
	62: {6830, 10928}, 63: {1182, 1576}, 65: {158, 790}, 66: {1194, 3184}, 67: {538, 2152}, 69: {8, 276},
	70: {22, 1232}, 71: {15342, 20456}, 72: {42, 112}, 74: {446, 3568}, 75: {110, 264}, 76: {914, 3656}, 77: {8, 308},
	78: {3130, 5008}, 79: {1902, 2536}, 80: {22, 44}, 82: {7386, 19696}, 83: {5314, 21256}, 84: {8, 84},
	85: {8, 340}, 86: {1894, 15152}, 87: {118, 1416}, 88: {134, 1072}, 90: {62, 496}, 91: {262, 7336},
	92: {6078, 8104}, 93: {8, 372}, 94: {2830, 4528}, 95: {62, 4712}, 96: {86, 688}, 99: {54, 792}}

// least: for a <= A: scan all even classes mod m for m up to min(note's m, M) by the definitions; report the least
// failing class; check it equals the note's (when the note's m <= M) or that none exists below M.
func least(A, M uint64) {
	type res struct {
		a, r, m uint64
		scanned uint64
		agree   string
	}
	var out []res
	var mu sync.Mutex
	var wg sync.WaitGroup
	sem := make(chan struct{}, 8)
	for a := uint64(2); a <= A; a++ {
		wg.Add(1)
		sem <- struct{}{}
		go func(a uint64) {
			defer wg.Done()
			defer func() { <-sem }()
			b := newBase(a)
			nl, has := noteLeast[a]
			lim := M
			if has && nl[1] < lim {
				lim = nl[1]
			}
			var fr, fm uint64
			for m := uint64(2); m <= lim && fm == 0; m += 2 {
				for r := uint64(0); r < m; r += 2 {
					if gcd(r, m)%2 != 0 {
						continue
					}
					if !b.condI(r, m) || !b.condII(r, m) || !b.condIII(r, m) {
						continue
					}
					if ok, _ := b.condIIIstar(r, m); !ok {
						fr, fm = r, m
						break
					}
				}
			}
			agree := ""
			switch {
			case has && fm != 0:
				if fr == nl[0] && fm == nl[1] {
					agree = "EQUAL to note"
				} else {
					agree = fmt.Sprintf("DIFFERS from note (%d mod %d)", nl[0], nl[1])
				}
			case has && fm == 0:
				// note's m > M: none below M; verify the note's class directly
				ok, why := isFailingDirect(b, nl[0], nl[1])
				agree = fmt.Sprintf("none up to %d; note's %d mod %d: %s", lim, nl[0], nl[1], why)
				if !ok {
					agree += " MISMATCH"
				}
			case !has && fm == 0:
				agree = fmt.Sprintf("none up to %d (note: PW-true=%v)", lim, thm2(a))
				if !thm2(a) {
					agree += " (PW-false: not reached)"
				}
			case !has && fm != 0:
				agree = "FOUND but note lists none: MISMATCH"
			}
			if has && fm != 0 {
				ok, why := isFailingDirect(b, fr, fm)
				if !ok {
					agree += " but literal recheck: " + why + " MISMATCH"
				}
			}
			mu.Lock()
			out = append(out, res{a, fr, fm, lim, agree})
			mu.Unlock()
		}(a)
	}
	wg.Wait()
	sort.Slice(out, func(i, j int) bool { return out[i].a < out[j].a })
	mism := 0
	for _, x := range out {
		if x.m != 0 {
			fmt.Printf("a=%d least failing %d mod %d (scan to %d): %s\n", x.a, x.r, x.m, x.scanned, x.agree)
		} else {
			fmt.Printf("a=%d %s\n", x.a, x.agree)
		}
		if contains(x.agree, "MISMATCH") || contains(x.agree, "DIFFERS") {
			mism++
		}
	}
	fmt.Printf("LEAST: %d bases, %d mismatches with the note\n", len(out), mism)
}

func contains(s, sub string) bool {
	for i := 0; i+len(sub) <= len(s); i++ {
		if s[i:i+len(sub)] == sub {
			return true
		}
	}
	return false
}

// goodLiftExists: some lift r' = r + j m (0 <= j < t) mod t m satisfies (i)-(iii), by the definitions.
func goodLiftExists(b *baseInfo, r, m, t uint64) bool {
	M := t * m
	for j := uint64(0); j < t; j++ {
		rp := (r + j*m) % M
		if gcd(rp, M)%2 != 0 {
			return true // g' odd: impossible here since g even divides g'; kept for safety
		}
		if b.condI(rp, M) && b.condII(rp, M) && b.condIII(rp, M) {
			return true
		}
	}
	return false
}

func kill(A0, A1, M, T uint64) {
	killBases(A0, A1, nil, M, T)
}

func killList(list []uint64, M, T uint64) {
	killBases(0, 0, list, M, T)
}

func killBases(A0, A1 uint64, list []uint64, M, T uint64) {
	if list == nil {
		for a := A0; a <= A1; a++ {
			list = append(list, a)
		}
	}
	pairs, dis, classes, ctrlDis, ctrlDis2 := 0, 0, 0, 0, 0
	t0s := map[uint64]int{}
	for _, a := range list {
		b := newBase(a)
		c := newCrit(a)
		for m := uint64(2); m <= M; m += 2 {
			for r := uint64(0); r < m; r += 2 {
				if gcd(r, m)%2 != 0 {
					continue
				}
				if !b.condI(r, m) || !b.condII(r, m) || !b.condIII(r, m) {
					continue
				}
				if ok, _ := b.condIIIstar(r, m); ok {
					continue
				}
				classes++
				t0 := c.t0(r, m)
				t0s[t0]++
				c1, c2 := c.t0parts(r, m)
				tmax := T
				if 2*t0 > tmax {
					tmax = 2 * t0
				}
				for t := uint64(1); t <= tmax; t++ {
					pairs++
					killed := !goodLiftExists(b, r, m, t)
					pred := t%t0 == 0
					if killed != pred {
						dis++
						if dis < 10 {
							fmt.Printf("KILL DIS a=%d %d mod %d t=%d killed=%v t0=%d\n", a, r, m, t, killed, t0)
						}
					}
					// controls: t0 without its S- part (P_miss only), and t0 without its P_miss part (S- only)
					if killed != (t%c1 == 0) {
						ctrlDis++
					}
					if killed != (t%c2 == 0) {
						ctrlDis2++
					}
				}
			}
		}
	}
	fmt.Printf("KILL bases %v m<=%d: %d failing classes, %d (class, t) pairs, %d disagreements with 't0 | t'\n", head(list, 12), M, classes, pairs, dis)
	fmt.Printf("t0 values: %v\n", t0s)
	fmt.Printf("CONTROL t0 -> its P_miss part only: %d disagreements; t0 -> its S- part only: %d disagreements (each must be > 0 when classes of both types occur)\n", ctrlDis, ctrlDis2)
	if dis == 0 {
		fmt.Println("KILL PASSED")
	}
}

func named() {
	type nc struct{ a, r, m uint64 }
	list := []nc{{6, 38, 304}, {10, 62, 496}, {11, 794, 3176}, {15, 22, 264}, {45, 72, 180}, {3, 26, 104}, {117, 8, 52},
		{33, 74, 814}, {5, 8, 20}, {13, 8, 52}, {18, 42, 112}, {18, 54, 144}, {27, 218, 872}, {99, 54, 792}}
	for _, x := range list {
		b := newBase(x.a)
		c := newCrit(x.a)
		_, why := isFailingDirect(b, x.r, x.m)
		g := gcd(x.r, x.m)
		ga := coprimePart(g, x.a)
		fmt.Printf("a=%d %d mod %d: g=%d l=%d f=%d S-=%v -> %s; t0=%d\n", x.a, x.r, x.m, g, order(x.a, ga), c.f, c.Sminus, why, c.t0(x.r, x.m))
	}
	// 72 mod 180, a = 45: killing levels t <= 24
	b := newBase(45)
	var kills []uint64
	for t := uint64(1); t <= 24; t++ {
		if !goodLiftExists(b, 72, 180, t) {
			kills = append(kills, t)
		}
	}
	fmt.Printf("72 mod 180 (a=45): killed at t in %v (t <= 24)\n", kills)
	// ord checks
	fmt.Printf("ord_6(19)=%d ord_11(397)=%d ord_27(109)=%d ord_6(43)=%d ord_15(11)=%d ord_10(31)=%d\n",
		order(6, 19), order(11, 397), order(27, 109), order(6, 43), order(15, 11), order(10, 31))
	// Zsigmondy classes for some bases (q < ZB)
	for _, a := range []uint64{6, 10, 11, 15, 3, 7, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83} {
		c := newCrit(a)
		bb := newBase(a)
		for _, p := range primesOf(c.s) {
			if p == 2 {
				continue
			}
			q := zsigPrime(a, p, ZB)
			if q == 0 {
				fmt.Printf("Zsigmondy a=%d p=%d: no primitive prime divisor of a^p-1 below %d\n", a, p, ZB)
				continue
			}
			ok, _, cls := typeA(bb, c, q, c.f/p)
			fmt.Printf("Zsigmondy a=%d p=%d q=%d (ord %d): %v %s; T1=%v\n", a, p, q, order(a, q), ok, cls, c.T1())
		}
	}
}

// randomClasses: n random classes (a <= A, m even <= M, g even), criterion vs direct, with literal witnesses for
// every failing class; predicted PW-true bases must show no failing class.
func randomClasses(n, A, M uint64) {
	rng := rand.New(rand.NewSource(27101))
	bases := map[uint64]*baseInfo{}
	crits := map[uint64]*critInfo{}
	cnt, pw, failing, dis, ptf, wbad := 0, 0, 0, 0, 0, 0
	for uint64(cnt) < n {
		a := uint64(rng.Intn(int(A-1))) + 2
		m := 2 * (uint64(rng.Intn(int(M/2))) + 1)
		r := 2 * uint64(rng.Intn(int(m/2)))
		if gcd(r, m)%2 != 0 {
			continue
		}
		b, ok := bases[a]
		if !ok {
			b = newBase(a)
			bases[a] = b
			crits[a] = newCrit(a)
		}
		c := crits[a]
		cnt++
		if !b.condI(r, m) || !b.condII(r, m) {
			continue
		}
		iii := b.condIII(r, m)
		star, _ := b.condIIIstar(r, m)
		ci, cs := c.thm1(r, m, false)
		if ci != iii || cs != star {
			dis++
			fmt.Printf("RANDOM DIS a=%d %d mod %d direct (%v,%v) crit (%v,%v)\n", a, r, m, iii, star, ci, cs)
		}
		if iii {
			pw++
			if !star {
				failing++
				if thm2(a) {
					ptf++
				}
				if k := b.condIIIwitness(r, m); !b.verifyIIIwitness(k, r, m) {
					wbad++
				}
			}
		}
	}
	fmt.Printf("RANDOM %d classes (a <= %d, m <= %d): %d with (i)-(iii), %d failing; %d disagreements; %d failing classes of predicted PW-true bases; %d bad witnesses\n", cnt, A, M, pw, failing, dis, ptf, wbad)
	if dis == 0 && ptf == 0 && wbad == 0 {
		fmt.Println("RANDOM PASSED")
	}
}
