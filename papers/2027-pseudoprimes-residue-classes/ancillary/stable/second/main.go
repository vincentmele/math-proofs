// Independent checks of Theorem 1.5 of the paper, of the statements of its proof, and of the named classes.
// Residue conditions on classes only: no pseudoprime, Carmichael number or candidate n is searched for or
// tested, and no a^n mod n is computed over a range.
package main

import (
	"flag"
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"strconv"
	"strings"
	"time"
)

var fails int

func check(ok bool, format string, args ...any) {
	if !ok {
		fails++
		fmt.Printf("FAIL: "+format+"\n", args...)
	}
}

func parseList(s string) []int64 {
	var out []int64
	for _, f := range strings.Split(s, ",") {
		if f == "" {
			continue
		}
		v, err := strconv.ParseInt(f, 10, 64)
		if err != nil {
			panic(err)
		}
		out = append(out, v)
	}
	return out
}

func main() {
	part := flag.String("part", "selftest", "part to run")
	bases := flag.String("a", "3,5,7,13", "bases")
	mmax := flag.Int64("m", 60, "largest m")
	m0max := flag.Int64("m0", 0, "largest m for the M0 test (0: same as -m)")
	liftcap := flag.Int64("cap", 60000, "largest M/m scanned")
	noshort := flag.Bool("noshort", false, "do not use the coarsening shortcut")
	T := flag.Int64("T", 0, "least killing t: scan t <= T (0: up to M0flat/m)")
	flag.Parse()
	t0 := time.Now()
	switch *part {
	case "selftest":
		selftest()
	case "iiicross":
		iiicross(parseList(*bases), *mmax)
	case "starcross":
		starcross(parseList(*bases), *mmax)
	case "table":
		table()
	case "census":
		m0 := *m0max
		if m0 == 0 {
			m0 = *mmax
		}
		for _, a := range parseList(*bases) {
			census(a, *mmax, m0, *liftcap, !*noshort, *T)
		}
	case "named":
		named()
	case "remH":
		remH()
	case "recipe":
		recipe(parseList(*bases), *mmax)
	case "random":
		randomTest(*mmax)
	default:
		fmt.Println("unknown part")
		os.Exit(2)
	}
	fmt.Printf("elapsed %.1fs; failures %d\n", time.Since(t0).Seconds(), fails)
	if fails == 0 {
		fmt.Println("ALL CHECKS PASSED")
	} else {
		os.Exit(1)
	}
}

// ---------------------------------------------------------------- selftest
func selftest() {
	rng := rand.New(rand.NewSource(270))
	// mulmod vs math/big, including products above 2^64
	big64 := 0
	for i := 0; i < 200000; i++ {
		a := rng.Uint64() >> uint(rng.Intn(8))
		b := rng.Uint64() >> uint(rng.Intn(8))
		m := (rng.Uint64() >> uint(1+rng.Intn(30))) | 1
		A, Bb, Mm := new(big.Int).SetUint64(a%m), new(big.Int).SetUint64(b%m), new(big.Int).SetUint64(m)
		P := new(big.Int).Mul(A, Bb)
		if P.BitLen() > 64 {
			big64++
		}
		P.Mod(P, Mm)
		check(P.Uint64() == mulmod(a, b, m), "mulmod %d %d %d", a, b, m)
	}
	fmt.Printf("mulmod: 200000 triples, %d with (a mod m)(b mod m) > 2^64\n", big64)
	// jacobi vs big.Jacobi
	for i := 0; i < 200000; i++ {
		n := int64(rng.Int63n(1<<40))*2 + 1
		a := rng.Int63n(1 << 40)
		check(jacobi(a, n) == big.Jacobi(big.NewInt(a), big.NewInt(n)), "jacobi %d %d", a, n)
	}
	fmt.Println("jacobi: 200000 pairs vs big.Jacobi")
	// ord vs naive
	cnt := 0
	for _, a := range []int64{2, 3, 5, 7, 10, 13, 18, 33, 117} {
		for n := int64(1); n <= 3000; n++ {
			if gcd(a, n) != 1 {
				continue
			}
			x, k := int64(1%n), int64(0)
			for {
				k++
				x = x * (a % n) % n
				if x == 1%n {
					break
				}
			}
			check(k == ord(a, n), "ord %d %d", a, n)
			cnt++
		}
	}
	fmt.Printf("ord: %d (a, n) vs naive\n", cnt)
	// crt
	for i := 0; i < 100000; i++ {
		m1, m2 := rng.Int63n(5000)+1, rng.Int63n(5000)+1
		x := rng.Int63n(lcm(m1, m2))
		y, L, ok := crt(x%m1, m1, x%m2, m2)
		check(ok && L == lcm(m1, m2) && y == x, "crt %d %d %d", x, m1, m2)
	}
	fmt.Println("crt: 100000 systems")
	// 269 Lemma 2.2: (a/n) for odd positive n prime to a depends only on n mod 4a; control: mod 2a
	for _, a := range []int64{2, 3, 5, 6, 7, 10, 12, 13, 18, 19, 20, 27, 33, 117} {
		bad4, bad2 := 0, 0
		for n := int64(1); n <= 30000; n += 2 {
			if gcd(n, a) != 1 {
				continue
			}
			j := jacobi(a, n)
			n4 := n % (4 * a)
			if j != jacobi(a, n4) {
				bad4++
			}
			n2 := n % (2 * a)
			if n2%2 == 1 && n2 > 0 && j != jacobi(a, n2) {
				bad2++
			}
			// and (a/n) = (sqf(a)/n)
			if j != jacobi(sqf(a), n) {
				bad4++
			}
		}
		check(bad4 == 0, "Lemma 2.2 a=%d: %d mismatches", a, bad4)
		fmt.Printf("Lemma 2.2 a=%d: period 4a and sqf: 0 mismatches; control period 2a: %d mismatches\n", a, bad2)
	}
}

// ---------------------------------------------------------------- iiicross
// exact (iii) against bounded search, all classes rho mod M (M <= mmax even, g even)
func iiicross(bases []int64, mmax int64) {
	for _, a := range bases {
		B := newBase(a)
		n, pos, disagreeB, onlyExact, ctrlDis := 0, 0, 0, 0, 0
		for M := int64(2); M <= mmax; M += 2 {
			for rho := int64(0); rho < M; rho++ {
				g := gcd(rho, M)
				if g%2 == 1 {
					continue
				}
				n++
				ex, _ := B.iiiExact(rho, M, g, false)
				bd := B.iiiBounded(rho, M, 256)
				ctl, _ := B.iiiExact(rho, M, g, true)
				if ex {
					pos++
				}
				if bd && !ex {
					disagreeB++
				}
				if ex && !bd {
					onlyExact++
				}
				if ctl != ex {
					ctrlDis++
				}
			}
		}
		check(disagreeB == 0, "iiicross a=%d: bounded positive, exact negative: %d", a, disagreeB)
		fmt.Printf("iiicross a=%d: %d classes (g even, even M <= %d); exact positive %d (each with a verified witness); bounded(j<256) positive & exact negative: %d; exact positive & bounded negative: %d; CONTROL no-closure differs from exact: %d\n",
			a, n, mmax, pos, disagreeB, onlyExact, ctrlDis)
	}
}

// ---------------------------------------------------------------- starcross
// iii* (CRT) vs brute force; Remark G's simplified form vs Definition 4.1; (i) and iii* => (ii), (iii)
func starcross(bases []int64, mmax int64) {
	for _, a := range bases {
		B := newBase(a)
		n, pos, dBrute, dSimp, bad43, starNoI, ctrlG1 := 0, 0, 0, 0, 0, 0, 0
		for m := int64(2); m <= mmax; m += 2 {
			L := B.levelFor(m)
			for r := int64(0); r < m; r++ {
				g := gcd(r, m)
				if g%2 == 1 {
					continue
				}
				n++
				s, _, _ := B.iiistar(r, m, 0)
				br := B.iiistarBrute(r, m)
				si, _, _ := B.iiistar(r, m, 1)
				sc, _, _ := B.iiistar(r, m, 2)
				if sc != s {
					ctrlG1++
				}
				if s {
					pos++
				}
				if s != br {
					dBrute++
				}
				if s != si {
					dSimp++
				}
				c1, c2, c3, _ := B.pw(L, r, true)
				if s && !c1 {
					starNoI++
				}
				if s && c1 && !(c2 && c3) {
					bad43++
				}
			}
		}
		check(dBrute == 0 && dSimp == 0 && bad43 == 0 && starNoI == 0, "starcross a=%d", a)
		fmt.Printf("starcross a=%d: %d even classes (m <= %d), iii* holds for %d; CRT vs brute force: %d differ; Remark G simplified form: %d differ; iii* without (i): %d; (i), iii* without (ii)-(iii) (Lemma 4.3): %d; CONTROL Remark G form without (G1): %d differ\n",
			a, n, mmax, pos, dBrute, dSimp, starNoI, bad43, ctrlG1)
	}
}

// ---------------------------------------------------------------- table (269 Remark 4.5, some rows)
func table() {
	rows := [][5]int64{ // a, M, even classes, (i)-(iii), not iii*
		{2, 300, 11325, 6724, 0}, {3, 300, 11325, 7588, 3}, {5, 200, 5050, 3896, 51}, {7, 300, 11325, 7756, 1},
		{13, 150, 2850, 2412, 6}, {18, 200, 5050, 3472, 4}, {21, 200, 5050, 4497, 6}, {29, 150, 2850, 2218, 14},
		{45, 150, 2850, 2561, 5}, {6, 200, 5050, 3507, 0}, {10, 150, 2850, 2042, 0}, {11, 150, 2850, 1844, 0}, {15, 150, 2850, 2065, 0},
	}
	for _, row := range rows {
		B := newBase(row[0])
		ev, ok3, notStar, exVsBd := int64(0), int64(0), int64(0), 0
		var first []string
		for m := int64(2); m <= row[1]; m += 2 {
			L := B.levelFor(m)
			for r := int64(0); r < m; r++ {
				g := gcd(r, m)
				if g%2 == 1 {
					continue
				}
				ev++
				c1, c2, c3, _ := B.pw(L, r, true)
				bd := B.iiiBounded(r, m, 4096)
				if bd != c3 {
					exVsBd++
				}
				if c1 && c2 && c3 {
					ok3++
					s, _, _ := B.iiistar(r, m, 0)
					if !s {
						notStar++
						if len(first) < 4 {
							first = append(first, fmt.Sprintf("%d mod %d", r, m))
						}
					}
				}
			}
		}
		same := ev == row[2] && ok3 == row[3] && notStar == row[4]
		check(same, "table row a=%d", row[0])
		fmt.Printf("table a=%d M=%d: even %d (269: %d), (i)-(iii) %d (%d), not iii* %d (%d) %v; exact (iii) vs bounded j<4096: %d differ\n",
			row[0], row[1], ev, row[2], ok3, row[3], notStar, row[4], first, exVsBd)
	}
}

// ---------------------------------------------------------------- census: Theorem A
func census(a, mmax, m0max, liftcap int64, shortcut bool, Tmax int64) {
	B := newBase(a)
	var nEven, nOdd, nStar3, dM0, dFlat, dCtrl, nM0, killed int
	var tminEqFlat, tminDivFlat, killMultOK, extraLevelsBad, extraLevelsN, flat2Bad, flat2N int
	var tminNotFlat []string
	var ctrlNoB3, ctrlNoE, pairs, pairsNotFlat, pairsNotTmin int
	var ctrlEx []string
	for m := int64(1); m <= mmax; m++ {
		for r := int64(0); r < m; r++ {
			g := gcd(r, m)
			if g%2 == 0 {
				nEven++
			} else {
				nOdd++
			}
			c3 := B.cond3(r, m)
			if c3 {
				nStar3++
			}
			// Theorem A (2) at M0
			if m <= m0max {
				M0 := B.M0(m)
				if M0/m <= liftcap {
					nM0++
					ok, _ := B.goodLift(r, m, M0, shortcut)
					if ok != c3 {
						dM0++
						fmt.Printf("DISAGREE M0 a=%d %d mod %d: (2)=%v (3)=%v\n", a, r, m, ok, c3)
					}
				}
			}
			// Proposition B': M0flat
			Mf := B.M0flat(r, m)
			okf, _ := B.goodLift(r, m, Mf, shortcut)
			if okf != c3 {
				dFlat++
				fmt.Printf("DISAGREE M0flat a=%d %d mod %d: (2)=%v (3)=%v\n", a, r, m, okf, c3)
			}
			// control: M = m
			okm := B.pwOK(B.levelFor(m), r)
			if okm != c3 {
				dCtrl++
				if len(ctrlEx) < 6 {
					ctrlEx = append(ctrlEx, fmt.Sprintf("%d mod %d", r, m))
				}
				if !(okm && !c3) {
					fmt.Printf("UNEXPECTED: a=%d %d mod %d PW at m false but (3) true\n", a, r, m)
					fails++
				}
			}
			if c3 {
				// Theorem A (1) at further levels: t*m (t = 2..6) and 2*M0flat
				for t := int64(2); t <= 6; t++ {
					extraLevelsN++
					if ok, _ := B.goodLift(r, m, t*m, false); !ok {
						extraLevelsBad++
						fmt.Printf("NO GOOD LIFT a=%d %d mod %d at %d*m\n", a, r, m, t)
					}
				}
				flat2N++
				if ok, _ := B.goodLift(r, m, 2*Mf, false); !ok {
					flat2Bad++
				}
			} else if okm {
				// killed class: least killing t
				killed++
				tf := Mf / m
				T := tf
				if Tmax > 0 && Tmax < T {
					T = Tmax
				}
				tmin := int64(-1)
				for t := int64(1); t <= T; t++ {
					if ok, _ := B.goodLift(r, m, t*m, false); !ok {
						tmin = t
						break
					}
				}
				// the set of killing t <= min(3 tf, 300): is it exactly the multiples of tf? of tmin?
				Tk := 3 * tf
				if Tk > 300 {
					Tk = 300
				}
				for t := int64(1); t <= Tk; t++ {
					ok, _ := B.goodLift(r, m, t*m, false)
					kills := !ok
					pairs++
					if kills != (t%tf == 0) {
						pairsNotFlat++
					}
					if tmin > 0 && kills != (t%tmin == 0) {
						pairsNotTmin++
					}
				}
				if tmin == tf {
					tminEqFlat++
				} else if len(tminNotFlat) < 8 {
					tminNotFlat = append(tminNotFlat, fmt.Sprintf("%d mod %d: t=%d, M0flat/m=%d", r, m, tmin, tf))
				}
				if tmin > 0 && tf%tmin == 0 {
					tminDivFlat++
				}
				// controls: M0flat without (B3), without the E powers
				if ok, _ := B.goodLift(r, m, B.M0flatVariant(r, m, "B3"), false); ok {
					ctrlNoB3++
				}
				if ok, _ := B.goodLift(r, m, B.M0flatVariant(r, m, "E"), false); ok {
					ctrlNoE++
				}
				// killing at 2*M0flat (Lemma 1)
				if ok, _ := B.goodLift(r, m, 2*Mf, false); !ok {
					killMultOK++
				}
			}
		}
	}
	check(dM0 == 0 && dFlat == 0 && extraLevelsBad == 0 && flat2Bad == 0 && killMultOK == killed, "census a=%d", a)
	fmt.Printf("census a=%d m<=%d: %d classes (%d g even, %d g odd); (3) holds for %d\n", a, mmax, nEven+nOdd, nEven, nOdd, nStar3)
	fmt.Printf("  (2) at M0=lcm(m,2a^2(a-1)) vs (3): %d classes (m<=%d, M0/m<=%d, shortcut=%v): %d disagreements\n", nM0, m0max, liftcap, shortcut, dM0)
	fmt.Printf("  (2) at M0flat vs (3): %d classes: %d disagreements\n", nEven+nOdd, dFlat)
	fmt.Printf("  CONTROL (2) at M=m vs (3): %d disagreements (all of kind PW at m, not (3)) %v\n", dCtrl, ctrlEx)
	fmt.Printf("  (3) classes: good lift at t*m, t=2..6: %d of %d levels missing; at 2*M0flat: %d of %d missing\n", extraLevelsBad, extraLevelsN, flat2Bad, flat2N)
	fmt.Printf("  killed classes (PW at m, not (3)): %d; least killing t = M0flat/m in %d; t | M0flat/m in %d; killed at 2*M0flat: %d; first with t != M0flat/m: %v\n",
		killed, tminEqFlat, tminDivFlat, killMultOK, tminNotFlat)
	fmt.Printf("  killed classes, (class, t) pairs with t <= min(3 M0flat/m, 300): %d; killing differs from 'M0flat/m | t' in %d, from 'tmin | t' in %d\n", pairs, pairsNotFlat, pairsNotTmin)
	fmt.Printf("  CONTROL killed classes with a good lift at M0flat without rad(gcd(a,l)): %d; without the E powers: %d (of %d)\n", ctrlNoB3, ctrlNoE, killed)
}

// ---------------------------------------------------------------- named classes
func named() {
	type nc struct{ a, r, m int64 }
	list := []nc{{3, 26, 104}, {5, 8, 20}, {5, 12, 20}, {13, 8, 52}, {7, 174, 232}, {117, 8, 52}, {33, 74, 814},
		{3, 26, 52}, {5, 4, 20}, {13, 4, 52}, {2, 0, 2}, {2, 6, 16}, {2, 0, 4}}
	for _, c := range list {
		B := newBase(c.a)
		c3 := B.cond3(c.r, c.m)
		pwm := B.pwOK(B.levelFor(c.m), c.r)
		Mf := B.M0flat(c.r, c.m)
		M0 := B.M0(c.m)
		T := Mf / c.m
		if T < 60 {
			T = 60
		}
		tmin := int64(-1)
		var killing []int64
		for t := int64(1); t <= T; t++ {
			if ok, _ := B.goodLift(c.r, c.m, t*c.m, false); !ok {
				if tmin < 0 {
					tmin = t
				}
				if len(killing) < 8 {
					killing = append(killing, t)
				}
			}
		}
		okf, rf := B.goodLift(c.r, c.m, Mf, false)
		fmt.Printf("named a=%d %d mod %d: PW(r mod m)=%v (3)=%v M0flat/m=%d M0/m=%d least killing t<=%d: %d (killing t: %v...) good lift at M0flat: %v (%d)\n",
			c.a, c.r, c.m, pwm, c3, Mf/c.m, M0/c.m, T, tmin, killing, okf, rf)
		if c3 {
			check(tmin < 0 && okf, "named positive control a=%d %d mod %d", c.a, c.r, c.m)
		} else if pwm {
			check(tmin > 0 && !okf, "named killed a=%d %d mod %d", c.a, c.r, c.m)
		}
		// print the subclasses at the least killing level and the condition each fails
		if tmin > 0 && tmin <= 8 && pwm {
			M := tmin * c.m
			L := B.levelFor(M)
			var parts []string
			for rho := c.r; rho < M; rho += c.m {
				c1, c2, c3b, _ := B.pw(L, rho, true)
				parts = append(parts, fmt.Sprintf("%d mod %d: (i)=%v (ii)=%v (iii)=%v", rho, M, c1, c2, c3b))
			}
			fmt.Printf("    %s\n", strings.Join(parts, "; "))
		}
	}
	// the expected figures
	exp := map[[3]int64][2]int64{{3, 26, 104}: {3, 9}, {5, 8, 20}: {2, 10}, {5, 12, 20}: {2, 10}, {13, 8, 52}: {2, 78}, {7, 174, 232}: {7, 147},
		{117, 8, 52}: {54, 0}, {33, 74, 814}: {96, 0}}
	for k, v := range exp {
		B := newBase(k[0])
		check(B.M0flat(k[1], k[2])/k[2] == v[0], "M0flat/m for %v", k)
		if v[1] > 0 {
			check(B.M0(k[2])/k[2] == v[1], "M0/m for %v", k)
		}
	}
}

// ---------------------------------------------------------------- Remark H
// for each example: at every level M = t*m (t <= 24), the stated family of lifts satisfies the two
// conditions claimed, the dropped condition fails for some lift of the family or the class is empty by (3)
func remH() {
	type ex struct {
		a, r, m, mul, nmod, nres int64 // lift = mul*N, N = nres mod nmod, gcd(N, M) = 1
		drop                       int
	}
	list := []ex{{2, 6, 16, 2, 8, 3, 3}, {3, 26, 104, 26, 12, 1, 1}, {2, 0, 4, 4, 8, 1, 2}}
	for _, e := range list {
		B := newBase(e.a)
		c3 := B.cond3(e.r, e.m)
		check(!c3, "remH class satisfies (3)")
		okLevels := 0
		for t := int64(1); t <= 24; t++ {
			M := t * e.m
			L := B.levelFor(M)
			found := false
			for N := e.nres; N < e.nres+e.nmod*M && !found; N += e.nmod {
				if gcd(N, M) != 1 {
					continue
				}
				rho := (e.mul * N) % M
				if rho%e.m != e.r {
					fails++
					fmt.Printf("remH: lift not in class a=%d N=%d M=%d\n", e.a, N, M)
				}
				c1, c2, c3b, _ := B.pw(L, rho, true)
				conds := []bool{c1, c2, c3b}
				good := true
				for i := 0; i < 3; i++ {
					if i+1 != e.drop && !conds[i] {
						good = false
					}
				}
				if good {
					found = true
				}
			}
			if found {
				okLevels++
			}
		}
		check(okLevels == 24, "remH a=%d %d mod %d", e.a, e.r, e.m)
		fmt.Printf("remH a=%d %d mod %d without condition (%d): family lift satisfies the other two at %d of 24 levels t*m; (3) holds: %v\n",
			e.a, e.r, e.m, e.drop, okLevels, c3)
	}
}

// ---------------------------------------------------------------- Proposition B recipe
// for even classes with (3), at M0flat: the first good lift and its constructed witness k; extract u, beta0,
// beta (Steps 3-5) and check Definition 4.1; control: Step 5 skipped (beta = beta0)
func recipe(bases []int64, mmax int64) {
	for _, a := range bases {
		B := newBase(a)
		n, okN, ctrlFail, lifts := 0, 0, 0, 0
		f := lcm(4*B.s, rad(2*a))
		for m := int64(2); m <= mmax; m += 2 {
			for r := int64(0); r < m; r++ {
				g := gcd(r, m)
				if g%2 == 1 || !B.cond3(r, m) {
					continue
				}
				n++
				Mf := B.M0flat(r, m)
				L := B.levelFor(Mf)
				// every good lift (up to 64 of them), with the constructed witness
				cnt := 0
				for rho := r; rho < Mf && cnt < 64; rho += m {
					c1, c2, c3, k := B.pw(L, rho, false)
					if !(c1 && c2 && c3) || k == nil {
						continue
					}
					cnt++
					lifts++
					gp := gcd(rho, Mf)
					u := int64(1)
					for _, p := range B.P {
						u *= ipow(p, vp(gp, p)-vp(g, p))
					}
					G := g * u
					b0 := new(big.Int).Quo(k, big.NewInt(G))
					if new(big.Int).Mul(b0, big.NewInt(G)).Cmp(k) != 0 {
						fails++
						fmt.Printf("recipe: G does not divide k\n")
						continue
					}
					ell := ord(a, strip(G, B.Pa))
					mod1 := lcm(m/g, f)
					b0m := new(big.Int).Mod(b0, big.NewInt(mod1)).Int64()
					var beta int64
					if ell == 1 {
						beta = b0m
					} else {
						Gi, ok := modinv(G, ell)
						if !ok {
							fails++
							fmt.Printf("recipe: G not a unit mod ell a=%d %d mod %d\n", a, r, m)
							continue
						}
						x, _, ok2 := crt(b0m, mod1, Gi, ell)
						if !ok2 {
							fails++
							fmt.Printf("recipe: Step 5 system unsolvable a=%d %d mod %d lift %d\n", a, r, m, rho)
							continue
						}
						beta = x
					}
					if beta == 0 {
						beta = lcm(mod1, ell)
					}
					if B.isStarPair(r, m, u, beta) {
						okN++
					} else {
						fails++
						fmt.Printf("recipe FAIL a=%d %d mod %d lift %d u=%d beta=%d\n", a, r, m, rho, u, beta)
					}
					// control: beta = beta0 (Step 5 skipped); beta0 may be huge, reduce mod lcm(m/g, 4a, ell) (periodic)
					P := lcm(lcm(m/g, B.F), ell)
					b0p := new(big.Int).Mod(b0, big.NewInt(P)).Int64()
					if b0p == 0 {
						b0p = P
					}
					if !B.isStarPair(r, m, u, b0p) {
						ctrlFail++
					}
				}
			}
		}
		fmt.Printf("recipe a=%d: %d even classes with (3), m <= %d; %d (lift, witness) pairs at M0flat: Def. 4.1 holds for %d; CONTROL Step 5 skipped: %d fail\n",
			a, n, mmax, lifts, okN, ctrlFail)
	}
}

// ---------------------------------------------------------------- random classes
// random a in [2, 120], m in [1, mmax], r in [0, m): Theorem A (2) at M0flat (and at M0 when M0/m <= 300000)
// against (3), with the shortcut of Lemma 1 not used; control M = m.
func randomTest(mmax int64) {
	rng := rand.New(rand.NewSource(2701))
	n, nM0, dF, d0, ctrl, killed, even := 0, 0, 0, 0, 0, 0, 0
	for i := 0; i < 20000; i++ {
		a := 2 + rng.Int63n(119)
		m := 1 + rng.Int63n(mmax)
		var r int64
		if i%2 == 0 && m%2 == 0 {
			r = 2 * rng.Int63n(m/2) // half the samples with g even
		} else {
			r = rng.Int63n(m)
		}
		B := newBase(a)
		g := gcd(r, m)
		if g%2 == 0 {
			even++
		}
		c3 := B.cond3(r, m)
		Mf := B.M0flat(r, m)
		if Mf/m > 300000 {
			continue
		}
		n++
		okf, _ := B.goodLift(r, m, Mf, false)
		if okf != c3 {
			dF++
			fmt.Printf("DISAGREE random M0flat a=%d %d mod %d\n", a, r, m)
		}
		M0 := B.M0(m)
		if M0/m <= 300000 {
			nM0++
			ok0, _ := B.goodLift(r, m, M0, false)
			if ok0 != c3 {
				d0++
				fmt.Printf("DISAGREE random M0 a=%d %d mod %d\n", a, r, m)
			}
		}
		okm := B.pwOK(B.levelFor(m), r)
		if okm != c3 {
			ctrl++
			killed++
			fmt.Printf("  killed (control M=m disagrees): a=%d %d mod %d, M0flat/m=%d\n", a, r, m, Mf/m)
		}
	}
	check(dF == 0 && d0 == 0, "random")
	fmt.Printf("random: %d classes (a <= 120, m <= %d; %d drawn with g even) with M0flat/m <= 300000: M0flat %d disagreements; M0 (%d classes with M0/m <= 300000): %d; CONTROL M=m: %d disagreements\n",
		n, mmax, even, dF, nM0, d0, ctrl)
}
