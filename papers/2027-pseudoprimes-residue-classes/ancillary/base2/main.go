// Checks for the Pomerance–Wagstaff residue-class conditions (base a = 2 mainly).
//
// What it does (no enumeration of pseudoprimes; it reads an existing table and checks named numbers):
//  1. Implements PW's Lemma 2 conditions for (a, r, m) as printed (bounded search for the Jacobi witness k),
//     and, for a = 2, an independent closed form derived by hand; compares them for all m <= 1000.
//  2. Reproduces PW's Table 6 (empty classes for moduli <= 26, base 2) from the conditions.
//  3. Reads the table of odd base-2 pseudoprimes below 1e15 (ntheory psps.txt), re-checks 2^(n-1) = 1 mod n for
//     every entry with math/big, and counts entries in classes r mod m (m <= MMAX) that violate PW's conditions
//     (necessity: must be 0). Controls that must fail: Larsen's Carmichael compatibility in place of PW's
//     conditions; lambda in place of the order; three fake entries in excluded classes.
//  4. Coverage: for every PW-admissible odd class mod m <= MMAX, is there a squarefree entry in it?
//  5. Named even pseudoprimes (Lehmer, Beeger, Maciag, McDaniel, Rotkiewicz–Ziemak): 2^n = 2 mod n by math/big,
//     and PW's conditions for every m <= MMAX. Control: n+2 fails the test.
//  6. Census of class types for a = 2, m <= MMAX; the mod-12 condition of 242's Lemma 18plus on odd classes.
//  7. Small identity checks: the witness 2139 for 15 mod 36; auxiliary primes p = 7 mod 12 with 3 not dividing
//     ord_p(a), for a = 2..40.
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math/big"
	"os"
	"sort"
	"strconv"
	"strings"
)

func gcd(a, b int) int {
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

func lcm(a, b int) int { return a / gcd(a, b) * b }

func primeFactors(n int) []int {
	var ps []int
	for p := 2; p*p <= n; p++ {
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

// ord returns the multiplicative order of a mod n (n >= 1, gcd(a, n) = 1); ord(a, 1) = 1.
func ord(a, n int) int {
	if n == 1 {
		return 1
	}
	x := ((a % n) + n) % n
	y := x
	for k := 1; k <= n; k++ {
		if y == 1 {
			return k
		}
		y = y * x % n
	}
	panic(fmt.Sprintf("no order: a=%d n=%d", a, n))
}

// carmLambda is Carmichael's lambda function.
func carmLambda(n int) int {
	l := 1
	m := n
	for p := 2; p*p <= m; p++ {
		if m%p == 0 {
			e := 0
			pe := 1
			for m%p == 0 {
				m /= p
				e++
				pe *= p
			}
			var t int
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
	}
	if m > 1 {
		l = lcm(l, m-1)
	}
	return l
}

func phi(n int) int {
	r := n
	for _, p := range primeFactors(n) {
		r = r / p * (p - 1)
	}
	return r
}

// jacobi computes the Jacobi symbol (a/n) for odd n > 0.
func jacobi(a, n int) int {
	if n <= 0 || n%2 == 0 {
		panic("jacobi: n must be odd positive")
	}
	a = ((a % n) + n) % n
	res := 1
	for a != 0 {
		for a%2 == 0 {
			a /= 2
			if n%8 == 3 || n%8 == 5 {
				res = -res
			}
		}
		a, n = n, a
		if a%4 == 3 && n%4 == 3 {
			res = -res
		}
		a %= n
	}
	if n == 1 {
		return res
	}
	return 0
}

func mod(x, m int) int { return ((x % m) + m) % m }

// partCoprime removes from k every prime factor of a (and of 2 if with2).
func partCoprime(k, a int, with2 bool) int {
	ps := primeFactors(a)
	if with2 {
		ps = append(ps, 2)
	}
	for _, p := range ps {
		for k%p == 0 {
			k /= p
		}
	}
	return k
}

// admPW: the three conditions of Pomerance–Wagstaff's Lemma 2, as printed.
// g = gcd(r, m) (gcd(0, m) = m), g_a the largest divisor of g prime to a, h = gcd(l_a(g_a), m):
// (i) h | r - 1; (ii) g/g_a | a; (iii) if g is even, some k = r (mod m) has (a / k_{2a}) = 1.
func admPW(a, r, m, J int) bool {
	g := gcd(r, m)
	ga := partCoprime(g, a, false)
	u := g / ga
	if a%u != 0 {
		return false
	}
	h := gcd(ord(a, ga), m)
	if mod(r-1, h) != 0 {
		return false
	}
	if g%2 == 0 {
		for j := 0; j < J; j++ {
			k := r + j*m
			if k <= 0 {
				continue
			}
			k2a := partCoprime(k, a, true)
			if jacobi(a, k2a) == 1 {
				return true
			}
		}
		return false
	}
	return true
}

func v2(n int) int {
	if n == 0 {
		return 1 << 30
	}
	e := 0
	for n%2 == 0 {
		n /= 2
		e++
	}
	return e
}

// adm2Closed: closed form for a = 2: h | r-1 with h = gcd(l_2(g_odd), m); and if g is even,
// then v2(g) = 1 and, when 16 | m, (r/2) mod 8 is 1 or 7.
func adm2Closed(r, m int) bool {
	g := gcd(r, m)
	godd := g >> uint(v2(g))
	h := gcd(ord(2, godd), m)
	if mod(r-1, h) != 0 {
		return false
	}
	if g%2 == 0 {
		if v2(g) >= 2 {
			return false
		}
		if v2(m) >= 4 {
			t := mod(r/2, 8)
			if t != 1 && t != 7 {
				return false
			}
		}
	}
	return true
}

// carmCompat: Larsen's Carmichael compatibility (arXiv:2504.09056, p. 5), with (0, m) = m.
func carmCompat(r, m int) bool {
	g := gcd(r, m)
	if gcd(g, 2*phi(g)) > 1 {
		return false
	}
	h := gcd(carmLambda(g), m)
	if mod(r-1, h) != 0 {
		return false
	}
	if m%36 == 0 && mod(r, 12) == 3 {
		t := mod(r/g, 12)
		if t == 5 || t == 7 {
			return false
		}
	}
	return true
}

// admLambda: PW's condition (i) with lambda(g_a) in place of l_a(g_a) (a control that must fail on the table).
func admLambda(a, r, m int) bool {
	g := gcd(r, m)
	ga := partCoprime(g, a, false)
	if a%(g/ga) != 0 {
		return false
	}
	h := gcd(carmLambda(ga), m)
	return mod(r-1, h) == 0
}

func isBase2Psp(n *big.Int) bool { // composite n with 2^n = 2 mod n
	if n.ProbablyPrime(20) {
		return false
	}
	two := big.NewInt(2)
	return new(big.Int).Exp(two, n, n).Cmp(new(big.Int).Mod(two, n)) == 0
}

func main() {
	tablePath := flag.String("table", "psps.txt", "odd base-2 psp table")
	mmax := flag.Int("mmax", 300, "largest modulus for the table checks")
	uncPath := flag.String("unc", "", "file to write the uncovered classes m:r to")
	flag.Parse()
	M := *mmax
	const J = 4096

	// 1. PW conditions as printed vs the closed form, a = 2, m <= 1000.
	dis := 0
	nadm := 0
	tot := 0
	for m := 2; m <= 1000; m++ {
		for r := 0; r < m; r++ {
			x := admPW(2, r, m, J)
			y := adm2Closed(r, m)
			tot++
			if x {
				nadm++
			}
			if x != y {
				dis++
				if dis <= 10 {
					fmt.Printf("DISAGREE r=%d m=%d printed=%v closed=%v\n", r, m, x, y)
				}
			}
		}
	}
	fmt.Printf("[1] a=2, 2<=m<=1000: %d classes, %d admissible (as printed), disagreements printed-vs-closed: %d\n", tot, nadm, dis)

	// 2. Table 6 of PW (empty classes for moduli <= 26 up to 1e16).
	table6 := map[int][]int{4: {0}, 6: {0}, 8: {0, 4}, 9: {0}, 10: {0}, 12: {0, 4, 6, 8}, 16: {0, 4, 6, 8, 10, 12},
		18: {0, 6, 9, 12}, 20: {0, 4, 8, 10, 12, 15, 16}, 21: {0, 14}, 22: {0}, 24: {0, 4, 6, 8, 12, 16, 18, 20},
		25: {0}, 26: {0}}
	match := true
	for m := 2; m <= 26; m++ {
		var bad []int
		for r := 0; r < m; r++ {
			if !admPW(2, r, m, J) {
				bad = append(bad, r)
			}
		}
		want := table6[m]
		if fmt.Sprint(bad) != fmt.Sprint(want) && !(len(bad) == 0 && len(want) == 0) {
			match = false
			fmt.Printf("TABLE6 MISMATCH m=%d computed=%v table=%v\n", m, bad, want)
		}
	}
	fmt.Printf("[2] PW Table 6 (m<=26) reproduced from the conditions: %v\n", match)

	// Precompute admissibility tables for m <= M.
	adm := make([][]bool, M+1)
	cc := make([][]bool, M+1)
	al := make([][]bool, M+1)
	for m := 2; m <= M; m++ {
		adm[m] = make([]bool, m)
		cc[m] = make([]bool, m)
		al[m] = make([]bool, m)
		for r := 0; r < m; r++ {
			adm[m][r] = admPW(2, r, m, J)
			cc[m][r] = carmCompat(r, m)
			al[m][r] = admLambda(2, r, m)
		}
	}

	// 3./4. The table.
	f, err := os.Open(*tablePath)
	if err != nil {
		fmt.Println("cannot open table:", err)
		os.Exit(1)
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	covered := make([][]bool, M+1)
	for m := 2; m <= M; m++ {
		covered[m] = make([]bool, m)
	}
	var lines, notPsp, even, nonSqf, viol, violCC, violLam int
	violClassesCC := map[[2]int]bool{}
	violClassesLam := map[[2]int]bool{}
	nb := new(big.Int)
	one := big.NewInt(1)
	two := big.NewInt(2)
	var last uint64
	sorted := true
	for sc.Scan() {
		s := strings.TrimSpace(sc.Text())
		if s == "" {
			continue
		}
		n, err := strconv.ParseUint(s, 10, 64)
		if err != nil {
			fmt.Println("parse error:", s)
			os.Exit(1)
		}
		lines++
		if n <= last {
			sorted = false
		}
		last = n
		nb.SetUint64(n)
		e := new(big.Int).Sub(nb, one)
		if new(big.Int).Exp(two, e, nb).Cmp(one) != 0 {
			notPsp++
		}
		if n%2 == 0 {
			even++
		}
		sqf := n%(1093*1093) != 0 && n%(3511*3511) != 0
		if !sqf {
			nonSqf++
		}
		bad := false
		for m := 2; m <= M; m++ {
			r := int(n % uint64(m))
			if !adm[m][r] {
				bad = true
			}
			if !cc[m][r] {
				violCC++
				violClassesCC[[2]int{m, r}] = true
			}
			if !al[m][r] {
				violLam++
				violClassesLam[[2]int{m, r}] = true
			}
			if sqf {
				covered[m][r] = true
			}
		}
		if bad {
			viol++
		}
	}
	fmt.Printf("[3] table %s: %d entries (increasing: %v), even: %d, failing 2^(n-1)=1 mod n: %d, divisible by 1093^2 or 3511^2: %d\n",
		*tablePath, lines, sorted, even, notPsp, nonSqf)
	fmt.Printf("[3] entries lying in a class r mod m (2<=m<=%d) that violates PW's conditions: %d (must be 0)\n", M, viol)
	fmt.Printf("[3] control (must be > 0): (entry, m) pairs in Carmichael-incompatible classes: %d, in %d distinct classes\n", violCC, len(violClassesCC))
	fmt.Printf("[3] control (must be > 0): (entry, m) pairs violating the lambda form of (i): %d, in %d distinct classes\n", violLam, len(violClassesLam))
	// Fake entries: must be flagged.
	fakes := []int{35, 6 + 16*1000003, 4 * 12345, 9 * 1001, 15 + 20*777}
	flagged := 0
	for _, n := range fakes {
		b := false
		for m := 2; m <= M; m++ {
			if !adm[m][n%m] {
				b = true
			}
		}
		if b {
			flagged++
		}
	}
	fmt.Printf("[3] control (must be %d): fake entries in excluded classes flagged: %d\n", len(fakes), flagged)

	// Coverage of admissible odd classes by squarefree table entries.
	totOdd, cov := 0, 0
	var unc [][2]int
	for m := 2; m <= M; m++ {
		for r := 0; r < m; r++ {
			if !adm[m][r] || gcd(r, m)%2 == 0 {
				continue
			}
			// odd class: either m odd (then the class contains odd n) or r odd.
			totOdd++
			if covered[m][r] {
				cov++
			} else {
				// for m odd, the class mod m is covered if r or r+m (mod 2m) is covered; record anyway
				unc = append(unc, [2]int{m, r})
			}
		}
	}
	fmt.Printf("[4] admissible classes r mod m (m<=%d) with g=(r,m) odd: %d; containing a squarefree table entry: %d; not: %d\n",
		M, totOdd, cov, len(unc))
	if len(unc) > 0 {
		sort.Slice(unc, func(i, j int) bool { return unc[i][0] < unc[j][0] || (unc[i][0] == unc[j][0] && unc[i][1] < unc[j][1]) })
		k := len(unc)
		if k > 40 {
			k = 40
		}
		fmt.Printf("[4] first uncovered: %v\n", unc[:k])
		if *uncPath != "" {
			var sb strings.Builder
			for _, c := range unc {
				fmt.Fprintf(&sb, "%d:%d\n", c[0], c[1])
			}
			if err := os.WriteFile(*uncPath, []byte(sb.String()), 0o644); err != nil {
				fmt.Println("cannot write", *uncPath, err)
			}
		}
	}

	// 5. Named even pseudoprimes.
	evens := [][]int64{
		{2, 73, 1103}, {2, 23, 31, 151}, {2, 23, 31, 1801}, {2, 23, 31, 100801}, {2, 73, 1103, 2089},
		{2, 178481, 154565233}, {2, 1087, 164511353},
		{2, 311, 79903}, {2, 1319, 288313}, {2, 4721, 459463}, {2, 7, 359, 601}, {2, 23, 271, 631},
		{2, 31, 233, 631}, {2, 127, 199, 3191}, {2, 127, 599, 1289}, {2, 73, 631, 3191}, {2, 7, 191, 153649},
		{2, 47, 311, 68449}, {2, 7, 79, 7555991}, {2, 151, 383, 201961}, {2, 73, 271, 2940521},
		{2, 89, 337, 11492353}, {2, 23, 31, 151, 991}, {2, 73, 631, 991, 3191},
		{2, 233, 1103, 2089, 12007, 178481}, {2, 233, 1103, 2089, 178481, 458897},
		{2, 233, 1103, 2089, 178481, 88039999}, {2, 233, 1103, 2089, 12007, 178481, 458897},
		{2, 233, 1103, 2089, 12007, 178481, 88039999}, {2, 233, 1103, 2089, 178481, 458897, 88039999},
		{2, 233, 1103, 2089, 12007, 178481, 458897, 88039999},
	}
	okPsp, okAdm, ctrlFail := 0, 0, 0
	for _, fs := range evens {
		n := big.NewInt(1)
		for _, p := range fs {
			n.Mul(n, big.NewInt(p))
		}
		if isBase2Psp(n) {
			okPsp++
		} else {
			fmt.Printf("[5] NOT a base-2 pseudoprime: %v = %s\n", fs, n.String())
		}
		n2 := new(big.Int).Add(n, two)
		if !isBase2Psp(n2) {
			ctrlFail++
		}
		good := true
		for m := 2; m <= M; m++ {
			r := int(new(big.Int).Mod(n, big.NewInt(int64(m))).Int64())
			if !adm[m][r] {
				good = false
				fmt.Printf("[5] even psp %s in excluded class %d mod %d\n", n.String(), r, m)
			}
		}
		if good {
			okAdm++
		}
	}
	fmt.Printf("[5] named even numbers: %d; base-2 pseudoprimes: %d; in admissible classes for every m<=%d: %d; control n+2 fails: %d\n",
		len(evens), okPsp, M, okAdm, ctrlFail)

	// 6. Census for a = 2, m <= M.
	var cInadm, cCoprime, cCarm, cOddNew, cEven, cOddNeed12 int
	for m := 2; m <= M; m++ {
		for r := 0; r < m; r++ {
			if !adm[m][r] {
				cInadm++
				continue
			}
			g := gcd(r, m)
			switch {
			case g == 1:
				cCoprime++
			case cc[m][r]:
				cCarm++
			case g%2 == 1:
				cOddNew++
			default:
				cEven++
			}
			if g%2 == 1 && g > 1 {
				// mod-12 condition of 242 Lemma 18plus for the class a' mod q, q = lcm(m/g, l_2(g)),
				// a' = r/g mod m/g, a' = g^{-1} mod l_2(g). Representative: r/g prime to m (shift r by multiples of m).
				la := ord(2, g)
				mg := m / g
				// find representative rr = r + j m with (rr/g, m) = 1
				rr := r
				for j := 0; j < 1000; j++ {
					rr = r + j*m
					if rr > 0 && gcd(rr/g, m) == 1 {
						break
					}
				}
				q := lcm(mg, la)
				ginv := 0
				for x := 0; x < la; x++ {
					if (g*x)%la == 1%la {
						ginv = x
						break
					}
				}
				found := false
				for t := 0; t < lcm(q, 12) && !found; t++ {
					if mod(t-rr/g, mg) == 0 && mod(t-ginv, la) == 0 && (mod(t, 12) == 1 || mod(t, 12) == 11) {
						found = true
					}
				}
				if !found {
					cOddNeed12++
				}
			}
		}
	}
	fmt.Printf("[6] a=2, 2<=m<=%d: excluded %d; admissible: coprime %d, g>1 and Carmichael compatible %d, g odd >1 and incompatible %d, g even %d\n",
		M, cInadm, cCoprime, cCarm, cOddNew, cEven)
	fmt.Printf("[6] admissible classes with g odd > 1 whose class a' mod q has no integer = 1 or 11 mod 12 (need the auxiliary prime): %d\n", cOddNeed12)

	// 7. Identity checks.
	// The witness M = 3*31*23 for 15 mod 36 (a = 2): l_2 of its odd part, gcd with M, the target t.
	Mw := 3 * 31 * 23
	l := lcm(lcm(ord(2, 3), ord(2, 31)), ord(2, 23))
	fmt.Printf("[7] witness 2139 = 3*31*23: l_2(3,31,23) = %d,%d,%d; lcm %d; gcd(M, lcm) = %d; M mod 36 = %d\n",
		ord(2, 3), ord(2, 31), ord(2, 23), l, gcd(Mw, l), Mw%36)
	// t = M^{-1} mod l and t = (r/g)(M/g)^{-1} mod 12, r = 15, g = 3.
	tl := -1
	for x := 0; x < l; x++ {
		if (Mw*x)%l == 1 {
			tl = x
		}
	}
	t12 := -1
	for x := 0; x < 12; x++ {
		if mod((Mw/3)*x-5, 12) == 0 {
			t12 = x
		}
	}
	sqmod := func(t, q int) bool {
		for s := 0; s < q; s++ {
			if gcd(s, q) == 1 && s*s%q == mod(t, q) {
				return true
			}
		}
		return false
	}
	fmt.Printf("[7] target: t = %d mod %d (square: %v), t = %d mod 12 (square mod 4 and mod 3: %v)\n",
		tl, l, sqmod(tl, l), t12, sqmod(t12, 12))
	// Auxiliary primes p = 7 mod 12, p != 1 mod 9, 3 not dividing l_a(p), for a = 2..40.
	isPrime := func(n int) bool {
		if n < 2 {
			return false
		}
		for d := 2; d*d <= n; d++ {
			if n%d == 0 {
				return false
			}
		}
		return true
	}
	var out []string
	for a := 2; a <= 40; a++ {
		for p := 7; p < 100000; p += 12 {
			if !isPrime(p) || p%9 == 1 || a%p == 0 {
				continue
			}
			if ord(a, p)%3 != 0 {
				out = append(out, fmt.Sprintf("a=%d:p=%d(l=%d)", a, p, ord(a, p)))
				break
			}
		}
	}
	fmt.Printf("[7] least p = 7 mod 12, p != 1 mod 9, 3 not dividing l_a(p): %s\n", strings.Join(out, " "))
	// Control: for a = 3, primes p = 7 mod 12 all have (3/p) = -1, so l_3(p) is even (cannot divide an even psp).
	cnt, cntOdd := 0, 0
	for p := 7; p < 100000; p += 12 {
		if isPrime(p) {
			cnt++
			if ord(3, p)%2 == 1 {
				cntOdd++
			}
		}
	}
	fmt.Printf("[7] a=3: primes p = 7 mod 12 below 1e5: %d; with l_3(p) odd: %d (must be 0)\n", cnt, cntOdd)
	fmt.Printf("[7] l_2(89) = %d, 89 mod 12 = %d; l_2(31) = %d\n", ord(2, 89), 89%12, ord(2, 31))
	// Control for the witness: M = 93 = 3*31 gives the target 11 mod 12 for 15 mod 36, not a square.
	t93 := -1
	for x := 0; x < 12; x++ {
		if mod(31*x-5, 12) == 0 {
			t93 = x
		}
	}
	fmt.Printf("[7] control: M = 93 for 15 mod 36: t = %d mod 12, square: %v (must be false); 93 mod 36 = %d\n", t93, sqmod(t93, 12), 93%36)

	// 8. The auxiliary-prime step (Step 1 of Theorem 8.1 of the paper) on every admissible class with g odd > 1, m <= M, whose
	// class a' mod q fails the mod-12 condition of 242's Lemma 18plus.
	auxCheck(M, isPrime)
}

// ordP: order of 2 modulo a squarefree n, as the lcm of the orders modulo its primes.
func ordSqf(a, n int) int {
	l := 1
	for _, p := range primeFactors(n) {
		l = lcm(l, ordPrime(a, p))
	}
	return l
}

func mod12ok(rr, m, g, la int) bool { return mod12okL(rr, m, g, la) }

// ordPrime: order of a modulo a prime p < 2^32 (a not divisible by p), by factoring p-1.
func ordPrime(a, p int) int {
	pw := func(b, e, n uint64) uint64 {
		r := uint64(1)
		b %= n
		for e > 0 {
			if e&1 == 1 {
				r = r * b % n
			}
			b = b * b % n
			e >>= 1
		}
		return r
	}
	o := p - 1
	for _, q := range primeFactors(p - 1) {
		for o%q == 0 && pw(uint64(a), uint64(o/q), uint64(p)) == 1 {
			o /= q
		}
	}
	return o
}

func auxCheck(M int, isPrime func(int) bool) {
	need, fixed, fixedKorselt, viaTwo := 0, 0, 0, 0
	needInc, fixedInc, fixedKorseltInc := 0, 0, 0
	for m := 2; m <= M; m++ {
		for r := 0; r < m; r++ {
			g := gcd(r, m)
			if g%2 == 0 || g == 1 || !admPW(2, r, m, 64) {
				continue
			}
			rr := r
			for j := 0; j < 1000; j++ {
				rr = r + j*m
				if rr > 0 && gcd(rr/g, m) == 1 {
					break
				}
			}
			la := ord(2, g)
			if mod12ok(rr, m, g, la) {
				continue
			}
			need++
			inc := !carmCompat(r, m)
			if inc {
				needInc++
			}
			// t mod d = (q, 12)
			d1, d2 := gcd(m/g, 12), gcd(la, 12)
			ginv := 0
			for x := 0; x < la; x++ {
				if (g%la*x)%la == 1%la {
					ginv = x
					break
				}
			}
			c := -1
			for _, cc := range []int{5, 7} {
				if mod(cc-rr/g, d1) == 0 && mod(cc-ginv, d2) == 0 {
					c = cc
					break
				}
			}
			if c < 0 {
				fmt.Printf("[8] no lift c for r=%d m=%d\n", r, m)
				continue
			}
			bad := primeFactors(m * g)
			okp := func(p int) bool {
				for _, l := range bad {
					if l >= 5 && p%l == 1 {
						return false
					}
				}
				return true
			}
			var ps []int
			start := 1000 * g
			// p1 = 7 mod 12, v3(p1-1) = 1, 3 not dividing l_2(p1)
			p1 := 0
			for p := start - start%12 + 7; ; p += 12 {
				if isPrime(p) && p%9 != 1 && okp(p) && ordPrime(2, p)%3 != 0 {
					p1 = p
					break
				}
			}
			ps = append(ps, p1)
			if c == 5 {
				viaTwo++
				for p := p1 + 4; ; p += 12 { // p = 11 mod 12
					if p%12 != 11 {
						continue
					}
					if isPrime(p) && okp(p) && p%p1 != 1 {
						ps = append(ps, p)
						break
					}
				}
			}
			// new progression: n = rr mod m, n = 0 mod each p
			ms, rs, gs := m, rr%m, g
			for _, p := range ps {
				// CRT: x = rs mod ms, x = 0 mod p
				x := rs
				for x%p != 0 {
					x += ms
				}
				ms *= p
				rs = x % ms
				gs *= p
			}
			if gcd(rs, ms) != gs {
				fmt.Printf("[8] g mismatch r=%d m=%d\n", r, m)
				continue
			}
			ls := ordSqf(2, gs)
			h := gcd(ls, ms)
			okAdm := gcd(gs, ls) == 1 && mod(rs-1, h) == 0
			rr2 := rs
			for j := 0; j < 1000; j++ {
				rr2 = rs + j*ms
				if gcd(rr2/gs, ms) == 1 {
					break
				}
			}
			ok12 := okAdm && mod12ok(rr2, ms, gs, ls)
			if ok12 {
				fixed++
				if inc {
					fixedInc++
				}
			}
			// Control: Korselt-type auxiliary primes (p - 1 | n - 1, i.e. lambda in place of l_2).
			lk := carmLambda(g)
			for _, p := range ps {
				lk = lcm(lk, p-1)
			}
			hk := gcd(lk, ms)
			okK := gcd(gs, lk) == 1 && mod(rs-1, hk) == 0 && mod12okL(rr2, ms, gs, lk)
			if okK {
				fixedKorselt++
				if inc {
					fixedKorseltInc++
				}
			}
		}
	}
	fmt.Printf("[8] a=2, m<=%d: odd classes g>1 needing the auxiliary prime: %d (two primes: %d); after Step 1' admissible and mod-12 condition met: %d\n",
		M, need, viaTwo, fixed)
	fmt.Printf("[8] of these, Carmichael-incompatible: %d; fixed by Step 1': %d\n", needInc, fixedInc)
	fmt.Printf("[8] control: the same primes used as Korselt-type primes (p-1 | n-1) fix %d of all, and %d of the incompatible ones (must be 0)\n", fixedKorselt, fixedKorseltInc)
}

// mod12okL: the mod-12 condition with an arbitrary even-or-odd modulus L in place of l_2(g) (Korselt control).
func mod12okL(rr, m, g, L int) bool {
	if gcd(g, L) != 1 {
		return false
	}
	mg := m / g
	d1 := gcd(mg, 12)
	d2 := gcd(L, 12)
	ginv := -1
	for x := 0; x < d2; x++ {
		if (g%d2*x)%d2 == 1%d2 {
			ginv = x
			break
		}
	}
	for t := 1; t < 12; t += 10 {
		if mod(t-rr/g, d1) == 0 && mod(t-ginv, d2) == 0 {
			return true
		}
	}
	return false
}
