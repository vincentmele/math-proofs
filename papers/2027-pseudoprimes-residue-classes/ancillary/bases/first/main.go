// Checks. Parts: selftest, census, families, kill, minmod.
// Residue conditions on classes only: no pseudoprime, Carmichael number or candidate n is searched for or
// tested, and no a^n mod n is computed over a range.
package main

import (
	"flag"
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
)

var fails int

func check(cond bool, format string, args ...interface{}) {
	if !cond {
		fails++
		fmt.Printf("FAIL: "+format+"\n", args...)
	}
}

func main() {
	part := flag.String("part", "selftest", "selftest|census|families|kill|minmod")
	bases := flag.String("bases", "", "comma-separated bases or ranges lo-hi")
	rflag := flag.Int64("r", 0, "residue (part one)")
	mmax := flag.Int64("mmax", 200, "largest modulus")
	amax := flag.Int64("amax", 200, "largest base (families)")
	qmax := flag.Int64("qmax", 2000000, "largest auxiliary prime (families)")
	tmax := flag.Int64("tmax", 30, "largest multiplier t (kill)")
	threads := flag.Int("threads", 8, "threads")
	flag.Parse()
	switch *part {
	case "selftest":
		selftest()
	case "census":
		census(parseBases(*bases), *mmax, *threads)
	case "families":
		families(*amax, *qmax, *threads)
	case "kill":
		kill(parseBases(*bases), *mmax, *tmax, *threads)
	case "minmod":
		minmod(parseBases(*bases), *mmax, *threads)
	case "random":
		randomCheck(*amax, *mmax, *threads)
	case "one":
		oneClass(*amax, *rflag, *mmax, *tmax)
	case "killfam":
		killFam(parseBases(*bases), *tmax, *qmax, *threads)
	default:
		fmt.Println("unknown part")
		os.Exit(2)
	}
	if fails == 0 {
		fmt.Println("ALL CHECKS PASSED")
	} else {
		fmt.Printf("%d FAILURES\n", fails)
		os.Exit(1)
	}
}

func parseBases(s string) []int64 {
	var out []int64
	for _, tok := range strings.Split(s, ",") {
		tok = strings.TrimSpace(tok)
		if tok == "" {
			continue
		}
		if i := strings.Index(tok, "-"); i > 0 {
			lo, _ := strconv.ParseInt(tok[:i], 10, 64)
			hi, _ := strconv.ParseInt(tok[i+1:], 10, 64)
			for a := lo; a <= hi; a++ {
				out = append(out, a)
			}
		} else {
			a, _ := strconv.ParseInt(tok, 10, 64)
			out = append(out, a)
		}
	}
	return out
}

// ---------------------------------------------------------------- selftest

func selftest() {
	rng := rand.New(rand.NewSource(271))
	// mulmod against math/big, half of the products above 2^64
	big64 := 0
	for i := 0; i < 200000; i++ {
		m := rng.Uint64()>>uint(rng.Intn(40)) | 1
		x, y := rng.Uint64(), rng.Uint64()
		if i%2 == 0 {
			x, y = x>>uint(rng.Intn(64)), y>>uint(rng.Intn(64))
		}
		want := new(big.Int).Mul(new(big.Int).SetUint64(x%m), new(big.Int).SetUint64(y%m))
		if want.Cmp(new(big.Int).Lsh(big.NewInt(1), 64)) >= 0 {
			big64++
		}
		want.Mod(want, new(big.Int).SetUint64(m))
		check(mulmod(x, y, m) == want.Uint64(), "mulmod %d %d %d", x, y, m)
	}
	fmt.Printf("selftest mulmod: 200000 triples (%d with product >= 2^64): ok\n", big64)
	// jacobiInt and kronecker (odd n) against big.Jacobi
	for i := 0; i < 200000; i++ {
		a := rng.Int63n(1<<40) - 1<<39
		n := rng.Int63n(1<<40) | 1
		j := big.Jacobi(big.NewInt(a), big.NewInt(n))
		check(jacobiInt(a, n) == j, "jacobi %d %d", a, n)
		D := rng.Int63n(1 << 20)
		if D%4 == 2 || D%4 == 3 {
			D = 4 * D
		}
		check(kronecker(D, n) == big.Jacobi(big.NewInt(D), big.NewInt(n)), "kronecker odd %d %d", D, n)
	}
	fmt.Println("selftest jacobi/kronecker (odd n): 200000 + 200000 pairs: ok")
	// kronecker at 2: (D/2) = 0 if D even, 1 if D = +-1 mod 8, -1 if D = +-3 mod 8
	for _, D := range []int64{1, 5, 8, 12, 13, 17, 21, 24, 28, 29, 33, 40, 41, 44, 56, 57} {
		var want int
		switch modp(D, 8) {
		case 0, 2, 4, 6:
			want = 0
		case 1, 7:
			want = 1
		default:
			want = -1
		}
		check(kronecker(D, 2) == want, "kronecker(%d, 2)", D)
	}
	// orderMod against naive
	cnt := 0
	for n := int64(1); n <= 3000; n++ {
		for _, a := range []int64{2, 3, 5, 6, 7, 10, 11, 12, 15, 18, 27, 63, 117} {
			if gcd(a, n) != 1 {
				continue
			}
			o := int64(1)
			x := modp(a, n)
			for n > 1 && x != 1 {
				x = modp(x*a, n)
				o++
			}
			check(orderMod(a, n) == o, "order %d mod %d", a, n)
			cnt++
		}
	}
	fmt.Printf("selftest orderMod: %d (a, n) pairs: ok\n", cnt)
	// orderMod at primes up to 300000 (the auxiliary primes of the families part go up to 202973), certified:
	// a^l = 1 and a^(l/p) != 1 for each prime p | l, l | q - 1
	cnt = 0
	for q := int64(3); q <= 300000; q += 2 {
		if !isPrime(q) {
			continue
		}
		for _, a := range []int64{3, 6, 11, 19, 27, 31, 44, 63, 71, 83, 659, 997} {
			if a%q == 0 {
				continue
			}
			l := orderMod(a, q)
			ok := (q-1)%l == 0 && powmod(uint64(a), uint64(l), uint64(q)) == 1
			for _, p := range primesOf(l) {
				if powmod(uint64(a), uint64(l/p), uint64(q)) == 1 {
					ok = false
				}
			}
			check(ok, "order certificate a=%d q=%d", a, q)
			cnt++
		}
	}
	fmt.Printf("selftest orderMod at primes q <= 300000: %d (a, q) pairs certified: ok\n", cnt)
	// crt
	for i := 0; i < 100000; i++ {
		m1, m2 := rng.Int63n(5000)+1, rng.Int63n(5000)+1
		x0 := rng.Int63n(lcm(m1, m2))
		x, l, ok := crt(x0%m1, m1, x0%m2, m2)
		check(ok && l == lcm(m1, m2) && x == x0, "crt %d %d %d", x0, m1, m2)
	}
	fmt.Println("selftest crt: 100000 systems: ok")
	// Lemma 2.2 (269): (a/n) periodic mod 4a on odd n > 0 prime to a, and equal to chi_D(n) with D the
	// discriminant of Q(sqrt(sqf(a))); f = |D| is the conductor (no proper divisor d of f is a period on units)
	// control: period 2a must fail for some bases
	bad2a := map[int64]int{}
	for a := int64(2); a <= 200; a++ {
		b := newBase(a)
		for n := int64(1); n <= 20000; n += 2 {
			if gcd(n, a) != 1 {
				continue
			}
			j := big.Jacobi(big.NewInt(a), big.NewInt(n))
			n2 := modp(n, 4*a)
			check(j == big.Jacobi(big.NewInt(a), big.NewInt(n2)), "Lemma 2.2 period a=%d n=%d", a, n)
			check(j == b.chi(n), "chi_D a=%d n=%d", a, n)
			n3 := modp(n, 2*a)
			if j != big.Jacobi(big.NewInt(a), big.NewInt(n3)) {
				bad2a[a]++
			}
		}
		// conductor: for each prime p | f, chi is not periodic mod f/p on units mod f
		for _, p := range primesOf(b.f) {
			d := b.f / p
			nonper := false
			for x := int64(1); x <= b.f && !nonper; x++ {
				if gcd(x, b.f) != 1 {
					continue
				}
				for y := x + d; y <= b.f; y += d {
					if gcd(y, b.f) == 1 && b.chi(x) != b.chi(y) {
						nonper = true
						break
					}
				}
			}
			check(nonper, "conductor: chi for a=%d periodic mod f/%d", a, p)
		}
	}
	nb := 0
	for range bad2a {
		nb++
	}
	check(nb > 0, "control: period 2a should fail for some a")
	fmt.Printf("selftest Lemma 2.2 + chi_D + conductor, a = 2..200, odd n <= 20000: ok; control period 2a: mismatches for %d bases (e.g. a=2: %d, a=3: %d, a=6: %d)\n", nb, bad2a[2], bad2a[3], bad2a[6])
	// Theorem 2 prediction list up to 200
	var tr []string
	for a := int64(2); a <= 200; a++ {
		if pwTruePredicted(a) {
			tr = append(tr, strconv.FormatInt(a, 10))
		}
		check(pwTruePredicted(a) == (t1Holds(a) && t2Holds(a)), "Theorem 2 form vs T1 and T2 at a=%d", a)
	}
	fmt.Printf("predicted PW-true bases 2..200 (%d): %s\n", len(tr), strings.Join(tr, " "))
}

// ---------------------------------------------------------------- census

type censusStat struct {
	a                                  int64
	classes, pw, iiiEx, star, failing int
	disIII, disStar                    int
	ctlNoRoom, ctlNoL, ctlNoChi        int
	starNotPW                          int
	boundedMiss, boundedTested         int
	typA, typB                         int
	minFail                            int64
	first                              []string
}

func censusBase(a, mmax int64) censusStat {
	b := newBase(a)
	st := censusStat{a: a}
	for m := int64(2); m <= mmax; m += 2 {
		for r := int64(0); r < m; r += 2 {
			st.classes++
			if !condI(a, r, m) || !condII(a, r, m) {
				continue
			}
			iii, wit := condIIIExact(a, r, m)
			star, _ := condStarDirect(a, r, m)
			cr := b.criterion(r, m)
			if iii {
				st.iiiEx++
				_ = wit
			}
			if star {
				st.star++
				if !iii {
					st.starNotPW++ // violates 269 Lemma 4.3
				}
			}
			if iii != cr.iii {
				st.disIII++
				if st.disIII <= 3 {
					fmt.Printf("  DIS iii a=%d %d mod %d direct=%v crit=%v\n", a, r, m, iii, cr.iii)
				}
			}
			if star != cr.star {
				st.disStar++
				if st.disStar <= 3 {
					fmt.Printf("  DIS star a=%d %d mod %d direct=%v crit=%v\n", a, r, m, star, cr.star)
				}
			}
			// controls: criterion for (iii*) without the room condition, and with L replaced by Q
			noRoom, noL := controlsStar(b, r, m)
			if noRoom != star {
				st.ctlNoRoom++
			}
			if noL != star {
				st.ctlNoL++
			}
			if !star { // control "(iii*) whenever (i) and (ii)" (the character ignored)
				st.ctlNoChi++
			}
			if m <= 120 {
				st.boundedTested++
				bd := condIIIBounded(a, r, m, 1024)
				check(!bd || iii, "bounded (iii) true but exact false: a=%d %d mod %d", a, r, m)
				if iii && !bd {
					st.boundedMiss++
				}
			}
			if iii {
				st.pw++
				if !star {
					st.failing++
					if cr.typ == 'A' {
						st.typA++
					} else {
						st.typB++
					}
					if st.minFail == 0 {
						st.minFail = m
					}
					if len(st.first) < 4 {
						st.first = append(st.first, fmt.Sprintf("%d mod %d", r, m))
					}
				}
			}
		}
	}
	return st
}

func controlsStar(b baseData, r, m int64) (bool, bool) {
	a := b.a
	g := gcd(r, m)
	Q := m / g
	R := modp(r/g, Q)
	l := orderMod(a, coprimePart(g, a))
	L := lcm(Q, l)
	ginv, _ := modinv(g, l)
	alpha, _, _ := crt(R, Q, ginv, l)
	esc := false
	escQ := false
	for _, p := range b.sminus {
		if L%p != 0 {
			esc = true
		}
		if Q%p != 0 {
			escQ = true
		}
	}
	noRoom := L%b.f != 0 || b.chi(alpha) == 1 || esc
	noL := Q%b.f != 0 || b.chi(R) == 1 || escQ
	return noRoom, noL
}

func census(bases []int64, mmax int64, threads int) {
	res := make([]censusStat, len(bases))
	var wg sync.WaitGroup
	ch := make(chan int)
	var mu sync.Mutex
	for w := 0; w < threads; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range ch {
				st := censusBase(bases[i], mmax)
				mu.Lock()
				res[i] = st
				mu.Unlock()
			}
		}()
	}
	for i := range bases {
		ch <- i
	}
	close(ch)
	wg.Wait()
	fmt.Printf("census: all even classes r mod m (m even <= %d, r even in [0, m)), bases %v\n", mmax, bases)
	fmt.Println("  a | pred | classes | (i)-(iii) | (iii*) | failing (A/B) | min m | first failing | dis iii | dis star | ctl noRoom | ctl noL | bounded miss/tested")
	tot := censusStat{}
	for _, st := range res {
		pred := "PW-false"
		if pwTruePredicted(st.a) {
			pred = "PW-true"
			check(st.failing == 0, "PW-true base %d has %d failing classes", st.a, st.failing)
		}
		check(st.disIII == 0 && st.disStar == 0, "criterion disagreements at a=%d", st.a)
		check(st.starNotPW == 0, "Lemma 4.3 violated at a=%d", st.a)
		fmt.Printf("  %d | %s | %d | %d | %d | %d (%d/%d) | %d | %s | %d | %d | %d | %d | %d/%d\n", st.a, pred, st.classes,
			st.pw, st.star, st.failing, st.typA, st.typB, st.minFail, strings.Join(st.first, ", "), st.disIII, st.disStar,
			st.ctlNoRoom, st.ctlNoL, st.boundedMiss, st.boundedTested)
		tot.classes += st.classes
		tot.pw += st.pw
		tot.failing += st.failing
		tot.disIII += st.disIII
		tot.disStar += st.disStar
		tot.ctlNoRoom += st.ctlNoRoom
		tot.ctlNoL += st.ctlNoL
		tot.ctlNoChi += st.ctlNoChi
		tot.boundedMiss += st.boundedMiss
		tot.boundedTested += st.boundedTested
	}
	fmt.Printf("census totals: %d classes, %d with (i)-(iii), %d failing; disagreements criterion/direct: (iii) %d, (iii*) %d; controls (disagreements with direct (iii*)): no-room %d, L->Q %d, character ignored %d; bounded search (j<1024) missed %d of %d exact positives\n",
		tot.classes, tot.pw, tot.failing, tot.disIII, tot.disStar, tot.ctlNoRoom, tot.ctlNoL, tot.ctlNoChi, tot.boundedMiss, tot.boundedTested)
	anyS := false
	for _, a := range bases {
		if len(newBase(a).sminus) > 0 {
			anyS = true
		}
	}
	check(tot.ctlNoChi > 0, "control with the character ignored must produce disagreements")
	if tot.failing > 0 {
		check(tot.ctlNoL > 0, "control L->Q must produce disagreements")
	}
	if anyS {
		check(tot.ctlNoRoom > 0, "control without rooms must produce disagreements (some base has S_- nonempty)")
	} else {
		fmt.Println("  (no base here has S_- nonempty, so the no-room control cannot differ; not applicable)")
	}
}

// ---------------------------------------------------------------- families

func verifyFailing(a int64, c famClass) (bool, string) {
	if !condI(a, c.r, c.m) {
		return false, "(i) fails"
	}
	if !condII(a, c.r, c.m) {
		return false, "(ii) fails"
	}
	if gcd(c.r, c.m)%2 != 0 {
		return false, "g odd"
	}
	iii, wit := condIIIExact(a, c.r, c.m)
	if !iii {
		return false, "(iii) fails"
	}
	if !verifyIIIWitness(a, c.r, c.m, wit) {
		return false, "witness"
	}
	star, _ := condStarDirect(a, c.r, c.m)
	if star {
		return false, "(iii*) holds"
	}
	return true, wit.String()
}

func families(amax, qmax int64, threads int) {
	type fr struct {
		a                 int64
		pred              bool
		line              string
		ok, ctlok, general bool
	}
	res := make([]fr, amax+1)
	var wg sync.WaitGroup
	ch := make(chan int64)
	for w := 0; w < threads; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for a := range ch {
				x := fr{a: a, pred: pwTruePredicted(a)}
				if x.pred {
					// a PW-true base must have neither construction
					_, okB := typeB(a, -1)
					_, okA := typeA(a, 20000, false, -1, 3)
					x.ok = !okB && !okA
					x.ctlok = true
					x.line = fmt.Sprintf("a=%d PW-true: S_- empty: %v; no type-A prime q <= 20000: %v", a, !okB, !okA)
					res[a] = x
					continue
				}
				var c famClass
				var ok bool
				if !t1Holds(a) {
					c, ok = typeB(a, -1)
				} else {
					c, ok = typeA(a, qmax, false, -1, 4)
				}
				if !ok {
					x.line = fmt.Sprintf("a=%d PW-false predicted but no class constructed (q <= %d)", a, qmax)
					res[a] = x
					continue
				}
				good, info := verifyFailing(a, c)
				x.ok = good
				// control: same construction with chi(alpha_1) = +1 must satisfy (iii*)
				var cc famClass
				var okc bool
				if c.typ == 'B' {
					cc, okc = typeB(a, 1)
				} else {
					cc, okc = typeA(a, qmax, false, 1, 4)
				}
				if okc {
					s, _ := condStarDirect(a, cc.r, cc.m)
					x.ctlok = s && condI(a, cc.r, cc.m) && condII(a, cc.r, cc.m)
				}
				// the general form of the type-A construction (Q = lcm(f, rad 2a)/p) fails too, when a q exists
				if c.typ == 'A' || !t2Holds(a) {
					cg, okg := typeA(a, qmax, true, -1, 2)
					if okg {
						gg, _ := verifyFailing(a, cg)
						x.general = gg
					} else {
						x.general = false
					}
				} else {
					x.general = true
				}
				if c.typ == 'A' {
					x.line = fmt.Sprintf("a=%d type A: %d mod %d (q=%d, l_a(q)=%d, p=%d); failing verified: %v (witness k=%s); control chi=+1 class %d mod %d has (iii*): %v; general form fails too: %v",
						a, c.r, c.m, c.q, c.l, c.p, good, shortStr(info), cc.r, cc.m, x.ctlok, x.general)
				} else {
					ta := "n/a (T2 holds)"
					if !t2Holds(a) {
						ta = fmt.Sprintf("%v", x.general)
					}
					x.line = fmt.Sprintf("a=%d type B: %d mod %d (p=%d in S_-); failing verified: %v (witness k=%s); control chi=+1 class %d mod %d has (iii*): %v; general type-A class also failing: %s",
						a, c.r, c.m, c.p, good, shortStr(info), cc.r, cc.m, x.ctlok, ta)
				}
				res[a] = x
			}
		}()
	}
	for a := int64(2); a <= amax; a++ {
		ch <- a
	}
	close(ch)
	wg.Wait()
	nT, nF, nFok, nBad := 0, 0, 0, 0
	for a := int64(2); a <= amax; a++ {
		x := res[a]
		fmt.Println(x.line)
		if x.pred {
			nT++
			check(x.ok, "PW-true base %d admits a construction", a)
		} else {
			nF++
			if x.ok && x.ctlok {
				nFok++
			} else {
				nBad++
			}
			check(x.ok, "base %d: failing class not verified", a)
			check(x.ctlok, "base %d: control did not give (iii*)", a)
			// for T2-failing bases, the general type-A construction must also fail (iii*) (shows type A is not only
			// needed under T1)
			if !t2Holds(a) {
				check(x.general, "base %d: general type-A class not verified", a)
			}
		}
	}
	fmt.Printf("families: bases 2..%d: %d predicted PW-true (no construction applies: all), %d predicted PW-false, of which %d with a failing class verified directly and its control, %d not\n", amax, nT, nF, nFok, nBad)
}

func shortStr(s string) string {
	if len(s) > 24 {
		return s[:10] + "..." + s[len(s)-10:] + fmt.Sprintf(" (%d digits)", len(s))
	}
	return s
}

// ---------------------------------------------------------------- kill

func killedAt(a, r, m, t int64) bool {
	M := t * m
	for i := int64(0); i < t; i++ {
		rp := r + i*m
		if pwDirect(a, rp, M) {
			return false
		}
	}
	return true
}

func m0flat(a, r, m int64) int64 {
	g := gcd(r, m)
	Q := m / g
	l := orderMod(a, coprimePart(g, a))
	M := lcm(m, rad(gcd(a, l)))
	for _, p := range primesOf(2 * a) {
		if (Q*l)%p == 0 {
			continue
		}
		var e int
		if a%p == 0 {
			e = vp(a, p) + 1
		} else {
			e = vp(a-1, 2) + 1
		}
		M = lcm(M, ipow(p, e))
	}
	return M
}

func kill(bases []int64, mmax, tmax int64, threads int) {
	type kr struct {
		classes, pairs, agree, flatAgreeT, flatEq int
		sq                                        int
		lines                                     []string
		hist                                      map[int64]int
	}
	res := make([]kr, len(bases))
	var wg sync.WaitGroup
	ch := make(chan int)
	for w := 0; w < threads; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range ch {
				a := bases[i]
				b := newBase(a)
				var x kr
				x.hist = map[int64]int{}
				for m := int64(2); m <= mmax; m += 2 {
					for r := int64(0); r < m; r += 2 {
						if !pwDirect(a, r, m) {
							continue
						}
						if s, _ := condStarDirect(a, r, m); s {
							continue
						}
						x.classes++
						cr := b.criterion(r, m)
						tmin := cr.tmin
						x.hist[tmin]++
						if rad(tmin) == tmin {
							x.sq++
						}
						flat := m0flat(a, r, m) / m
						if flat == tmin {
							x.flatEq++
						}
						least := int64(0)
						T := tmax
						if 2*tmin > T {
							T = 2 * tmin
						}
						agreeAll := true
						flatAll := true
						for t := int64(1); t <= T; t++ {
							k := killedAt(a, r, m, t)
							x.pairs++
							if k == (t%tmin == 0) {
								x.agree++
							} else {
								agreeAll = false
							}
							if k == (t%flat == 0) {
								x.flatAgreeT++
							} else {
								flatAll = false
							}
							if k && least == 0 {
								least = t
							}
						}
						check(agreeAll, "kill formula fails a=%d %d mod %d tmin=%d least=%d", a, r, m, tmin, least)
						if len(x.lines) < 3 || !flatAll {
							if len(x.lines) < 6 {
								x.lines = append(x.lines, fmt.Sprintf("    a=%d %d mod %d: type %c, t_min formula %d, least killing t %d, M0flat/m %d, killing <=> M0flat/m | t: %v",
									a, r, m, cr.typ, tmin, least, flat, flatAll))
							}
						}
					}
				}
				res[i] = x
			}
		}()
	}
	for i := range bases {
		ch <- i
	}
	close(ch)
	wg.Wait()
	fmt.Printf("kill: failing classes (direct) with m <= %d; for each, every t <= max(%d, 2 t_min): killed (no lift mod tm with (i)-(iii), direct) vs t_min | t\n", mmax, tmax)
	tot := kr{hist: map[int64]int{}}
	for i, a := range bases {
		x := res[i]
		for k, v := range x.hist {
			tot.hist[k] += v
		}
		fmt.Printf("  a=%d: %d failing classes, %d (class, t) pairs, formula agrees in %d; t_min squarefree in %d; t_min = M0flat/m in %d; killing <=> M0flat/m | t in %d pairs\n",
			a, x.classes, x.pairs, x.agree, x.sq, x.flatEq, x.flatAgreeT)
		for _, l := range x.lines {
			fmt.Println(l)
		}
		tot.classes += x.classes
		tot.pairs += x.pairs
		tot.agree += x.agree
		tot.flatAgreeT += x.flatAgreeT
		tot.flatEq += x.flatEq
	}
	fmt.Printf("kill totals: %d failing classes, %d (class, t) pairs, Theorem 3 formula agrees in %d; control M0flat/m in place of t_min agrees in %d pairs (t_min = M0flat/m in %d classes)\n",
		tot.classes, tot.pairs, tot.agree, tot.flatAgreeT, tot.flatEq)
	check(tot.pairs == tot.agree, "Theorem 3 disagreements")
	var ks []int64
	for k := range tot.hist {
		ks = append(ks, k)
	}
	sort.Slice(ks, func(i, j int) bool { return ks[i] < ks[j] })
	var parts []string
	for _, k := range ks {
		parts = append(parts, fmt.Sprintf("%d:%d", k, tot.hist[k]))
	}
	fmt.Printf("kill: distribution of t_min (value:classes): %s\n", strings.Join(parts, " "))
}

// ---------------------------------------------------------------- minmod (criterion scan, then direct check)

func minmod(bases []int64, mmax int64, threads int) {
	type mr struct {
		a              int64
		classes        int
		first          []string
		minm           int64
		directOK       bool
		directChecked  int
	}
	res := make([]mr, len(bases))
	var wg sync.WaitGroup
	ch := make(chan int)
	for w := 0; w < threads; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range ch {
				a := bases[i]
				b := newBase(a)
				x := mr{a: a, directOK: true}
				var fl [][2]int64
				for m := int64(2); m <= mmax && (x.minm == 0 || m <= x.minm); m += 2 {
					for r := int64(0); r < m; r += 2 {
						x.classes++
						if !condI(a, r, m) || !condII(a, r, m) {
							continue
						}
						cr := b.criterion(r, m)
						if cr.iii && !cr.star {
							if x.minm == 0 {
								x.minm = m
							}
							fl = append(fl, [2]int64{r, m})
						}
					}
				}
				// direct confirmation of the failing classes at the least modulus
				for _, c := range fl {
					x.directChecked++
					ok, _ := verifyFailing(a, famClass{r: c[0], m: c[1]})
					if !ok {
						x.directOK = false
					}
					if len(x.first) < 6 {
						x.first = append(x.first, fmt.Sprintf("%d mod %d", c[0], c[1]))
					}
				}
				res[i] = x
			}
		}()
	}
	for i := range bases {
		ch <- i
	}
	close(ch)
	wg.Wait()
	sort.Slice(res, func(i, j int) bool { return res[i].a < res[j].a })
	fmt.Printf("minmod: least modulus of a failing class by the criterion (scan of all even classes up to the first one, bound %d), confirmed by the direct code\n", mmax)
	for _, x := range res {
		pred := "PW-false"
		if pwTruePredicted(x.a) {
			pred = "PW-true"
			check(x.minm == 0, "PW-true base %d has a failing class by the criterion", x.a)
		}
		fmt.Printf("  a=%d (%s): %d classes scanned, least failing modulus %d, failing classes there: %s; direct confirms all %d: %v\n",
			x.a, pred, x.classes, x.minm, strings.Join(x.first, ", "), x.directChecked, x.directOK)
		check(x.directOK, "direct check failed at a=%d", x.a)
	}
}

// ---------------------------------------------------------------- random classes: criterion vs direct

func randomCheck(amax, mmax int64, threads int) {
	type rr struct{ n, pw, fail, disIII, disStar int }
	res := make([]rr, threads)
	var wg sync.WaitGroup
	for w := 0; w < threads; w++ {
		wg.Add(1)
		go func(w int) {
			defer wg.Done()
			rng := rand.New(rand.NewSource(int64(2710 + w)))
			var x rr
			for x.n < 25000 {
				a := rng.Int63n(amax-1) + 2
				m := 2 * (rng.Int63n(mmax/2) + 1)
				r := 2 * rng.Int63n(m/2)
				if rng.Intn(3) == 0 { // bias towards classes with a large g
					g := 2 * (rng.Int63n(m/2) + 1)
					if m%g == 0 {
						r = modp(g*(rng.Int63n(m/g)+1), m)
					}
				}
				x.n++
				if !condI(a, r, m) || !condII(a, r, m) {
					continue
				}
				b := newBase(a)
				iii, _ := condIIIExact(a, r, m)
				star, _ := condStarDirect(a, r, m)
				cr := b.criterion(r, m)
				if iii {
					x.pw++
					if !star {
						x.fail++
					}
				}
				if iii != cr.iii {
					x.disIII++
					fmt.Printf("  DIS iii a=%d %d mod %d\n", a, r, m)
				}
				if star != cr.star {
					x.disStar++
					fmt.Printf("  DIS star a=%d %d mod %d\n", a, r, m)
				}
				if !iii || star {
					continue
				}
				check(!pwTruePredicted(a), "random: failing class for predicted PW-true base a=%d: %d mod %d", a, r, m)
			}
			res[w] = x
		}(w)
	}
	wg.Wait()
	t := rr{}
	for _, x := range res {
		t.n += x.n
		t.pw += x.pw
		t.fail += x.fail
		t.disIII += x.disIII
		t.disStar += x.disStar
	}
	fmt.Printf("random: %d random even classes (a in [2, %d], m even <= %d, seeds 2710..%d): %d with (i)-(iii), %d failing; criterion/direct disagreements: (iii) %d, (iii*) %d\n",
		t.n, amax, mmax, 2710+threads-1, t.pw, t.fail, t.disIII, t.disStar)
	check(t.disIII == 0 && t.disStar == 0, "random disagreements")
}

// ---------------------------------------------------------------- kill for the family classes (larger moduli)

func killFam(bases []int64, tmax, qmax int64, threads int) {
	type kr struct {
		line string
		ok   bool
	}
	res := make([]kr, len(bases))
	var wg sync.WaitGroup
	ch := make(chan int)
	for w := 0; w < threads; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range ch {
				a := bases[i]
				var c famClass
				var ok bool
				if pwTruePredicted(a) {
					res[i] = kr{fmt.Sprintf("  a=%d PW-true: no class", a), true}
					continue
				}
				if !t1Holds(a) {
					c, ok = typeB(a, -1)
				} else {
					c, ok = typeA(a, qmax, false, -1, 4)
				}
				if !ok {
					res[i] = kr{fmt.Sprintf("  a=%d no class", a), false}
					continue
				}
				cr := newBase(a).criterion(c.r, c.m)
				T := tmax
				if 2*cr.tmin > T {
					T = 2 * cr.tmin
				}
				agree := true
				least := int64(0)
				n := 0
				for t := int64(1); t <= T; t++ {
					k := killedAt(a, c.r, c.m, t)
					n++
					if k != (t%cr.tmin == 0) {
						agree = false
					}
					if k && least == 0 {
						least = t
					}
				}
				res[i] = kr{fmt.Sprintf("  a=%d %d mod %d (type %c): t_min formula %d, least killing t %d, %d levels t <= %d, killing <=> t_min | t: %v; M0flat/m = %d",
					a, c.r, c.m, c.typ, cr.tmin, least, n, T, agree, m0flat(a, c.r, c.m)/c.m), agree}
			}
		}()
	}
	for i := range bases {
		ch <- i
	}
	close(ch)
	wg.Wait()
	fmt.Printf("killfam: the class of the families part for each base, all t <= max(%d, 2 t_min)\n", tmax)
	nok := 0
	for _, x := range res {
		fmt.Println(x.line)
		check(x.ok, "killfam: %s", x.line)
		if x.ok {
			nok++
		}
	}
	fmt.Printf("killfam: %d of %d bases agree\n", nok, len(bases))
}

// oneClass: a = amax, r, m = mmax: conditions (direct and criterion) and killing at t <= tmax.
func oneClass(a, r, m, tmax int64) {
	b := newBase(a)
	i1, i2 := condI(a, r, m), condII(a, r, m)
	iii, wit := condIIIExact(a, r, m)
	star, cert := condStarDirect(a, r, m)
	fmt.Printf("one: a=%d, %d mod %d: (i) %v, (ii) %v, (iii) %v (witness %v), (iii*) %v (cert %+v)\n", a, r, m, i1, i2, iii, wit, star, cert)
	if !(i1 && i2) {
		return
	}
	cr := b.criterion(r, m)
	fmt.Printf("  criterion: (iii) %v, (iii*) %v, type %c, t_min %d; s=%d f=%d S_-=%v\n", cr.iii, cr.star, cr.typ, cr.tmin, b.s, b.f, b.sminus)
	var ks []string
	for t := int64(1); t <= tmax; t++ {
		if killedAt(a, r, m, t) {
			ks = append(ks, strconv.FormatInt(t, 10))
		}
	}
	fmt.Printf("  killing t <= %d (direct): %s\n", tmax, strings.Join(ks, " "))
}
