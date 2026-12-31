// sec97: independent checks of Section 9.7 of the paper ((±1, b)-Carmichael numbers in every compatible
// progression). Written for a review, from the statements of Section 9.7 (Definition 1.16, the
// witness definition 9.26, Lemma 9.29, Corollary 1.18) and of the paper (Larsen's compatibility as in the Lean
// definition IsCompatible, Def. 1.13 as in IsLCCompatible). It shares no code with the programs of ab-carmichael/.
//
// Subcommands (sec97 <cmd> -h for flags):
//   enum   (a,b)-Carmichael numbers n <= N, a = ±1, odd |b| <= B, by brute force from the definition
//   nec    necessity: every listed n prime to b lies in a compatible class mod m, 2 <= m <= M; controls
//   equiv  C1–C3 at (1,1) against Larsen's compatibility, at (-1,-1) against Def. 1.13; control
//   cor    Corollary 1.18 on the reduced classes; control
//   census category counts (C1 / C2 / C3 / compatible) for given pairs
//   red    Lemma 9.29 run literally, every claim recomputed from scratch in big integers; controls
//   wit    the construction's witnesses (ab-carmichael/construct/witnesses60.gp.gz), (W1)–(W3) re-derived; control
//   big    the explicit numbers of ab-carmichael/erdos/out/ (files "n p1 ... pk"), from the definition
package main

import (
	"bufio"
	"compress/gzip"
	"flag"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"
)

// ---------------------------------------------------------------- small integer helpers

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

func md(x, m int64) int64 {
	r := x % m
	if r < 0 {
		r += m
	}
	return r
}

func lcm(a, b int64) int64 { return a / gcd(a, b) * b }

// distinct primes of n >= 1 and whether n is squarefree (trial division)
func primesSq(n int64) ([]int64, bool) {
	var ps []int64
	sq := true
	for p := int64(2); p*p <= n; p++ {
		if n%p == 0 {
			ps = append(ps, p)
			n /= p
			if n%p == 0 {
				sq = false
				for n%p == 0 {
					n /= p
				}
			}
		}
	}
	if n > 1 {
		ps = append(ps, n)
	}
	return ps, sq
}

// lamA(a, primes) = lcm{p - a}, 2 for the empty list
func lamA(a int64, ps []int64) int64 {
	if len(ps) == 0 {
		return 2
	}
	L := int64(1)
	for _, p := range ps {
		L = lcm(L, p-a)
	}
	return L
}

// ---------------------------------------------------------------- Definition 1.16

// compat returns 0 if r mod m is (a,b)-compatible, else the first failing condition 1, 2, 3.
// variant 0: as defined. Too-strong variants (controls that must fail on genuine numbers):
//
//	1: (a = -1) "4 | m  =>  r' = 1 (mod 4)" without N4
//	2: (a = 1)  "N4 and 3 | m'  =>  r' = ±1 (mod 12)" without N3
//	3: C2 with r - a in place of r - b
func compat(a, b, r, m int64, variant int) int {
	r = md(r, m)
	g := gcd(r, m)
	if g == 0 {
		g = m
	}
	if g%2 == 0 || gcd(g, b) != 1 {
		return 1
	}
	ps, sq := primesSq(g)
	if !sq {
		return 1
	}
	if g == 1 {
		ps = nil
	}
	L := lamA(a, ps)
	if gcd(g, L) != 1 || gcd(b, L) != 1 {
		return 1
	}
	target := b
	if variant == 3 {
		target = a
	}
	if md(r-target, gcd(L, m)) != 0 {
		return 2
	}
	mp := m / g
	rp := md(r/g, mp)
	N4 := m%4 == 0 && md(r-b, 4) != 0
	N3 := md(b, 3) == 0 || (m%3 == 0 && md(r-b, 3) != 0)
	if a == -1 {
		if N4 && rp%4 != 1 {
			return 3
		}
		if N3 && mp%3 == 0 && rp%3 != 1 {
			return 3
		}
		if variant == 1 && m%4 == 0 && rp%4 != 1 {
			return 3
		}
	} else {
		if N4 && N3 && mp%3 == 0 && rp%12 != 1 && rp%12 != 11 {
			return 3
		}
		if variant == 2 && N4 && mp%3 == 0 && rp%12 != 1 && rp%12 != 11 {
			return 3
		}
	}
	return 0
}

// Larsen's Carmichael compatibility, as in the Lean definition IsCompatible
func larsen(r, m int64, dropThird bool) bool {
	r = md(r, m)
	g := gcd(r, m)
	if g == 0 {
		g = m
	}
	ps, _ := primesSq(g)
	if g == 1 {
		ps = nil
	}
	phi := g
	for _, p := range ps {
		phi = phi / p * (p - 1)
	}
	if gcd(g, 2*phi) != 1 {
		return false
	}
	carLam := int64(1) // the exponent of (Z/g)^*, g squarefree here
	for _, p := range ps {
		carLam = lcm(carLam, p-1)
	}
	if md(r-1, gcd(carLam, m)) != 0 {
		return false
	}
	if !dropThird && m%36 == 0 && md(r, 12) == 3 {
		x := md(r/g, 12)
		if x == 5 || x == 7 {
			return false
		}
	}
	return true
}

// Def. 1.13, as in the Lean definition IsLCCompatible (with lambdaA(-1, 1) = 2)
func lcCompat(r, m int64) bool {
	r = md(r, m)
	g := gcd(r, m)
	if g == 0 {
		g = m
	}
	ps, sq := primesSq(g)
	if !sq {
		return false
	}
	if g == 1 {
		ps = nil
	}
	L := lamA(-1, ps)
	if gcd(g, 2*L) != 1 {
		return false
	}
	if md(r+1, gcd(L, m)) != 0 {
		return false
	}
	if g%3 == 0 && m%9 == 0 && md(r, 9) != 3 {
		return false
	}
	return true
}

// ---------------------------------------------------------------- pairs

type pair struct{ a, b int64 }

func pairsUpTo(B int64) []pair {
	var ps []pair
	for b := -B; b <= B; b++ {
		if md(b, 2) == 1 {
			ps = append(ps, pair{1, b}, pair{-1, b})
		}
	}
	return ps
}

// the 60 pairs of Section 11, item (S)
func sixtyPairs() []pair {
	var ps []pair
	for _, b := range []int64{1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 25, 27, 35, 45} {
		ps = append(ps, pair{1, b}, pair{-1, b}, pair{1, -b}, pair{-1, -b})
	}
	return ps
}

func parsePairs(s string, B int64) []pair {
	switch s {
	case "sixty":
		return sixtyPairs()
	case "all":
		return pairsUpTo(B)
	}
	var ps []pair
	for _, t := range strings.Split(s, ",") {
		f := strings.Split(strings.TrimSpace(t), ":")
		a, _ := strconv.ParseInt(f[0], 10, 64)
		b, _ := strconv.ParseInt(f[1], 10, 64)
		ps = append(ps, pair{a, b})
	}
	return ps
}

// ---------------------------------------------------------------- enum

func cmdEnum(args []string) {
	fs := flag.NewFlagSet("enum", flag.ExitOnError)
	N := fs.Int64("N", 10000000, "bound")
	B := fs.Int64("bmax", 51, "odd |b| <= bmax")
	out := fs.String("out", ".", "output directory")
	threads := fs.Int("threads", 8, "threads")
	fs.Parse(args)
	pairs := pairsUpTo(*B)
	// smallest prime factor sieve
	spf := make([]uint32, *N+1)
	for i := int64(2); i <= *N; i++ {
		if spf[i] == 0 {
			for j := i; j <= *N; j += i {
				if spf[j] == 0 {
					spf[j] = uint32(i)
				}
			}
		}
	}
	type hit struct {
		n     int64
		cop   bool
		prime []int64
	}
	res := make([][][]hit, *threads)
	var wg sync.WaitGroup
	chunk := (*N + int64(*threads)) / int64(*threads)
	for t := 0; t < *threads; t++ {
		wg.Add(1)
		go func(t int) {
			defer wg.Done()
			loc := make([][]hit, len(pairs))
			lo := int64(t)*chunk + 2
			hi := lo + chunk
			if hi > *N+1 {
				hi = *N + 1
			}
			ps := make([]int64, 0, 16)
			for n := lo; n < hi; n++ {
				if int64(spf[n]) == n {
					continue // prime
				}
				ps = ps[:0]
				x, sq := n, true
				for x > 1 {
					p := int64(spf[x])
					ps = append(ps, p)
					x /= p
					if x%p == 0 {
						sq = false
						break
					}
				}
				if !sq {
					continue
				}
				for i, pr := range pairs {
					if n == pr.b {
						continue
					}
					ok := true
					for _, p := range ps {
						if md(n-pr.b, p-pr.a) != 0 {
							ok = false
							break
						}
					}
					if ok {
						loc[i] = append(loc[i], hit{n, gcd(n, pr.b) == 1, append([]int64{}, ps...)})
					}
				}
			}
			res[t] = loc
		}(t)
	}
	wg.Wait()
	os.MkdirAll(*out, 0o755)
	for i, pr := range pairs {
		fh, err := os.Create(filepath.Join(*out, fmt.Sprintf("ab_%d_%d.txt", pr.a, pr.b)))
		if err != nil {
			panic(err)
		}
		w := bufio.NewWriter(fh)
		nc, nn := 0, 0
		for t := 0; t < *threads; t++ { // chunks are in increasing order
			for _, h := range res[t][i] {
				c := 0
				if h.cop {
					c = 1
					nc++
				} else {
					nn++
				}
				s := make([]string, len(h.prime))
				for j, p := range h.prime {
					s[j] = strconv.FormatInt(p, 10)
				}
				fmt.Fprintf(w, "%d %d %s\n", h.n, c, strings.Join(s, " "))
			}
		}
		w.Flush()
		fh.Close()
		fmt.Printf("%d %d prime_to_b=%d not_prime_to_b=%d\n", pr.a, pr.b, nc, nn)
	}
}

type entry struct {
	n   int64
	cop bool
}

func loadList(dir string, pr pair) []entry {
	fh, err := os.Open(filepath.Join(dir, fmt.Sprintf("ab_%d_%d.txt", pr.a, pr.b)))
	if err != nil {
		panic(err)
	}
	defer fh.Close()
	var es []entry
	sc := bufio.NewScanner(fh)
	for sc.Scan() {
		f := strings.Fields(sc.Text())
		if len(f) < 2 {
			continue
		}
		n, _ := strconv.ParseInt(f[0], 10, 64)
		es = append(es, entry{n, f[1] == "1"})
	}
	return es
}

// ---------------------------------------------------------------- nec

func cmdNec(args []string) {
	fs := flag.NewFlagSet("nec", flag.ExitOnError)
	dir := fs.String("lists", ".", "directory from enum")
	B := fs.Int64("bmax", 51, "odd |b| <= bmax")
	M := fs.Int64("M", 1000, "largest modulus")
	fs.Parse(args)
	var tot, exc, v1, v2, v3, npb, npbExc, npbRedC3 int64
	examples := 0
	fmt.Printf("# a b listed_prime_to_b pairs(n,m) exc V1(a=-1) V2(a=1) V3(C2 with a) | not_prime_to_b exc reduced_C3_exc\n")
	for _, pr := range pairsUpTo(*B) {
		es := loadList(*dir, pr)
		var c, e, e1, e2, e3, k, ke, kr int64
		var nc int64
		for _, en := range es {
			if !en.cop {
				k++
				for m := int64(2); m <= *M; m++ {
					if f := compat(pr.a, pr.b, en.n%m, m, 0); f != 0 {
						ke++
						if f == 3 && gcd(en.n, m) == 1 {
							kr++
							if examples < 12 {
								examples++
								fmt.Printf("#   not prime to b, reduced class failing C3: (a,b)=(%d,%d) n=%d m=%d r=%d\n",
									pr.a, pr.b, en.n, m, en.n%m)
							}
						}
					}
				}
				continue
			}
			nc++
			for m := int64(2); m <= *M; m++ {
				r := en.n % m
				c++
				if compat(pr.a, pr.b, r, m, 0) != 0 {
					e++
					fmt.Printf("EXCEPTION a=%d b=%d n=%d m=%d\n", pr.a, pr.b, en.n, m)
				}
				if pr.a == -1 && compat(pr.a, pr.b, r, m, 1) != 0 {
					e1++
				}
				if pr.a == 1 && compat(pr.a, pr.b, r, m, 2) != 0 {
					e2++
				}
				if compat(pr.a, pr.b, r, m, 3) != 0 {
					e3++
				}
			}
		}
		fmt.Printf("%d %d %d %d %d %d %d %d | %d %d %d\n", pr.a, pr.b, nc, c, e, e1, e2, e3, k, ke, kr)
		tot += c
		exc += e
		v1 += e1
		v2 += e2
		v3 += e3
		npb += k
		npbExc += ke
		npbRedC3 += kr
	}
	fmt.Printf("TOTAL pairs(n,m)=%d exceptions=%d | controls V1=%d V2=%d V3=%d | not prime to b: numbers=%d "+
		"incompatible pairs=%d reduced C3-failing pairs=%d\n", tot, exc, v1, v2, v3, npb, npbExc, npbRedC3)
}

// ---------------------------------------------------------------- equiv, cor, census

func cmdEquiv(args []string) {
	fs := flag.NewFlagSet("equiv", flag.ExitOnError)
	M := fs.Int64("M", 2000, "largest modulus")
	fs.Parse(args)
	var n, d1, d2, ctl, nc1, nc2 int64
	for m := int64(1); m <= *M; m++ {
		for r := int64(0); r < m; r++ {
			n++
			x := compat(1, 1, r, m, 0) == 0
			if x != larsen(r, m, false) {
				d1++
				if d1 <= 5 {
					fmt.Printf("DISAGREE (1,1) r=%d m=%d\n", r, m)
				}
			}
			if x != larsen(r, m, true) {
				ctl++
			}
			y := compat(-1, -1, r, m, 0) == 0
			if y != lcCompat(r, m) {
				d2++
				if d2 <= 5 {
					fmt.Printf("DISAGREE (-1,-1) r=%d m=%d\n", r, m)
				}
			}
			if x {
				nc1++
			}
			if y {
				nc2++
			}
		}
	}
	fmt.Printf("classes=%d (1 <= m <= %d); disagreements: (1,1) vs Larsen %d, (-1,-1) vs Def 1.13 %d; "+
		"compatible: %d and %d; control (Larsen without his third condition) disagrees %d times\n",
		n, *M, d1, d2, nc1, nc2, ctl)
}

func cmdCor(args []string) {
	fs := flag.NewFlagSet("cor", flag.ExitOnError)
	M := fs.Int64("M", 144, "largest modulus")
	B := fs.Int64("bmax", 201, "odd |b| <= bmax")
	fs.Parse(args)
	var dis, ctl, pairsAll, pairsZero int64
	for _, pr := range pairsUpTo(*B) {
		var fails int64
		for m := int64(1); m <= *M; m++ {
			for r := int64(0); r < m; r++ {
				if gcd(r, m) != 1 {
					continue
				}
				if compat(pr.a, pr.b, r, m, 0) != 0 {
					fails++
				}
			}
		}
		bm := md(pr.b, 12)
		pred := (pr.a == 1 && (bm == 1 || bm == 11)) || (pr.a == -1 && bm == 11)
		wrong := (pr.a == 1 && bm == 1) || (pr.a == -1 && (bm == 1 || bm == 11)) // a wrong prediction (control)
		if pred != (fails == 0) {
			dis++
			fmt.Printf("DISAGREE a=%d b=%d fails=%d\n", pr.a, pr.b, fails)
		}
		if wrong != (fails == 0) {
			ctl++
		}
		pairsAll++
		if fails == 0 {
			pairsZero++
		}
	}
	fmt.Printf("pairs=%d (odd |b| <= %d), m <= %d: pairs with every reduced class compatible = %d; "+
		"disagreements with Cor. 1.18 = %d; control (wrong prediction) disagreements = %d\n",
		pairsAll, *B, *M, pairsZero, dis, ctl)
}

func cmdCensus(args []string) {
	fs := flag.NewFlagSet("census", flag.ExitOnError)
	M := fs.Int64("M", 300, "largest modulus")
	ps := fs.String("pairs", "sixty", "sixty | all | a:b,...")
	B := fs.Int64("bmax", 51, "for -pairs all")
	lists := fs.String("lists", "", "optional: directory of lists (enum format); count classes holding a number prime to b")
	fs.Parse(args)
	var cat [4]int64
	var withNum, incWithNum int64
	for _, pr := range parsePairs(*ps, *B) {
		var ns []int64
		if *lists != "" {
			for _, e := range loadList(*lists, pr) {
				if e.cop {
					ns = append(ns, e.n)
				}
			}
		}
		for m := int64(1); m <= *M; m++ {
			has := make([]bool, m)
			for _, n := range ns {
				has[n%m] = true
			}
			for r := int64(0); r < m; r++ {
				f := compat(pr.a, pr.b, r, m, 0)
				cat[f]++
				if has[r] {
					if f == 0 {
						withNum++
					} else {
						incWithNum++
					}
				}
			}
		}
	}
	fmt.Printf("m <= %d: compatible %d, incompatible by C1 %d, C2 %d, C3 %d, total %d\n", *M, cat[0], cat[1], cat[2],
		cat[3], cat[0]+cat[1]+cat[2]+cat[3])
	if *lists != "" {
		fmt.Printf("  with the lists of %s: compatible classes holding a listed number %d; incompatible classes holding one %d\n",
			*lists, withNum, incWithNum)
	}
}

// ---------------------------------------------------------------- big-integer progression data (for red)

var (
	b0 = big.NewInt(0)
	b1 = big.NewInt(1)
	b2 = big.NewInt(2)
	b3 = big.NewInt(3)
	b4 = big.NewInt(4)
)

func bi(x int64) *big.Int { return big.NewInt(x) }

func bmod(x *big.Int, m int64) int64 {
	return new(big.Int).Mod(x, bi(m)).Int64()
}

func bgcd(x, y *big.Int) *big.Int {
	return new(big.Int).GCD(nil, nil, new(big.Int).Abs(x), new(big.Int).Abs(y))
}

func blcm(x, y *big.Int) *big.Int {
	g := bgcd(x, y)
	z := new(big.Int).Div(x, g)
	return z.Mul(z, y)
}

// crt2: x = r1 mod m1, x = r2 mod m2 (moduli not necessarily coprime); ok false if inconsistent
func crt2(r1, m1, r2, m2 *big.Int) (*big.Int, *big.Int, bool) {
	d := bgcd(m1, m2)
	diff := new(big.Int).Sub(r2, r1)
	if new(big.Int).Mod(diff, d).Sign() != 0 {
		return nil, nil, false
	}
	m1d := new(big.Int).Div(m1, d)
	m2d := new(big.Int).Div(m2, d)
	L := new(big.Int).Mul(m1, m2d)
	if m2d.Cmp(b1) == 0 {
		return new(big.Int).Mod(r1, L), L, true
	}
	inv := new(big.Int).ModInverse(new(big.Int).Mod(m1d, m2d), m2d)
	k := new(big.Int).Div(diff, d)
	k.Mul(k, inv)
	k.Mod(k, m2d)
	x := new(big.Int).Mul(m1, k)
	x.Add(x, r1)
	x.Mod(x, L)
	return x, L, true
}

type cls struct {
	gOK        bool // product of the given primes = (r, m)
	c1, c2, c3 bool
	g, mp, rp  *big.Int
	lam, q, A  *big.Int
	hasA       bool
}

// analyse r mod m (big), with gp the claimed list of distinct primes of g = (r, m). Everything recomputed from
// the definitions: g by gcd, C1 and C2 by gcd, the class A mod q by CRT, C3 from N3, N4.
func analyse(a, b int64, r, m *big.Int, gp []*big.Int) (cls, error) {
	var c cls
	rr := new(big.Int).Mod(r, m)
	g := bgcd(rr, m)
	if g.Sign() == 0 {
		g = new(big.Int).Set(m)
	}
	prod := big.NewInt(1)
	seen := map[string]bool{}
	for _, p := range gp {
		if seen[p.String()] {
			return c, fmt.Errorf("repeated prime")
		}
		seen[p.String()] = true
		prod.Mul(prod, p)
	}
	// the given primes are the distinct primes of g; g is squarefree iff their product is g
	c.gOK = prod.Cmp(g) == 0
	c.g = g
	B := bi(b)
	lam := big.NewInt(2)
	if len(gp) > 0 {
		lam = big.NewInt(1)
		for _, p := range gp {
			lam = blcm(lam, new(big.Int).Sub(p, bi(a)))
		}
	}
	c.lam = lam
	gb := new(big.Int).Mul(g, B)
	c.c1 = c.gOK && g.Bit(0) == 1 && bgcd(g, B).Cmp(b1) == 0 && bgcd(gb, lam).Cmp(b1) == 0
	h := bgcd(lam, m)
	c.c2 = new(big.Int).Mod(new(big.Int).Sub(rr, B), h).Sign() == 0
	c.mp = new(big.Int).Div(m, g)
	c.rp = new(big.Int).Mod(new(big.Int).Div(rr, g), c.mp)
	N4 := bmod(m, 4) == 0 && md(bmod(rr, 4)-b, 4) != 0
	N3 := md(b, 3) == 0 || (bmod(m, 3) == 0 && md(bmod(rr, 3)-b, 3) != 0)
	rp12 := bmod(c.rp, 12)
	c.c3 = true
	mp3 := bmod(c.mp, 3) == 0
	if a == -1 {
		if N4 && rp12%4 != 1 {
			c.c3 = false
		}
		if N3 && mp3 && rp12%3 != 1 {
			c.c3 = false
		}
	} else if N4 && N3 && mp3 && rp12 != 1 && rp12 != 11 {
		c.c3 = false
	}
	if c.c1 && c.c2 {
		gi := new(big.Int).ModInverse(new(big.Int).Mod(g, lam), lam)
		if gi == nil && lam.Cmp(b1) != 0 {
			return c, fmt.Errorf("g not invertible mod lambda")
		}
		x := new(big.Int).Mul(new(big.Int).Mod(B, lam), gi)
		x.Mod(x, lam)
		A, q, ok := crt2(c.rp, c.mp, x, lam)
		if ok {
			c.A, c.q, c.hasA = A, q, true
		}
	}
	return c, nil
}

// the class condition (T_a mod 12): a = -1: A = 1 mod 3 if 3 | q, A = 1 mod 4 if 4 | q;  a = 1: A = ±1 mod 12 if 12 | q
func meetsTa12(a int64, c cls) bool {
	q12 := bgcd(c.q, bi(12)).Int64()
	A12 := bmod(c.A, 12)
	if a == -1 {
		if q12%3 == 0 && A12%3 != 1 {
			return false
		}
		if q12%4 == 0 && A12%4 != 1 {
			return false
		}
		return true
	}
	if q12 == 12 && A12 != 1 && A12 != 11 {
		return false
	}
	return true
}

// primes found by search: K least primes p > lo with p = res_i mod mod_i (coprime moduli) and !skip(p)
func findPrimes(res, mods []int64, extra []*big.Int, extraRes int64, lo *big.Int, skip func(p *big.Int) bool, K int) []*big.Int {
	x, M := big.NewInt(0), big.NewInt(1)
	for i := range res {
		var ok bool
		x, M, ok = crt2(x, M, bi(md(res[i], mods[i])), bi(mods[i]))
		if !ok {
			panic("findPrimes: inconsistent conditions")
		}
	}
	for _, e := range extra {
		var ok bool
		x, M, ok = crt2(x, M, bi(extraRes), e)
		if !ok {
			panic("findPrimes: inconsistent extra condition")
		}
	}
	p := new(big.Int).Set(x)
	if p.Cmp(lo) <= 0 {
		k := new(big.Int).Sub(lo, p)
		k.Div(k, M)
		k.Add(k, b1)
		p.Add(p, k.Mul(k, M))
	}
	var out []*big.Int
	for len(out) < K {
		if p.ProbablyPrime(25) && (skip == nil || !skip(p)) {
			out = append(out, new(big.Int).Set(p))
		}
		p = new(big.Int).Add(p, M)
	}
	return out
}

// the subprogression r0 mod P0 m (r0 = r mod m, r0 = 0 mod P0)
func subprog(r, m *big.Int, P0 []*big.Int) (*big.Int, *big.Int) {
	P := big.NewInt(1)
	for _, p := range P0 {
		P.Mul(P, p)
	}
	x, L, ok := crt2(new(big.Int).Mod(r, m), m, b0, P)
	if !ok {
		panic("subprog")
	}
	return x, L
}

type redStats struct {
	classes, obst3, obst4, obstA, obstAlpha, obstBeta, obstGamma int64
	shape                                                        [3]int64
	fail, assertFail, newC3fail, bigSmallDisagree                int64
	ctlMutFail, ctlMutTried                                      int64
	ctlC3Classes, ctlC3Tries, ctlC3Hits                          int64
	msgs                                                         []string
}

func (s *redStats) add(t *redStats) {
	s.classes += t.classes
	s.obst3 += t.obst3
	s.obst4 += t.obst4
	s.obstA += t.obstA
	s.obstAlpha += t.obstAlpha
	s.obstBeta += t.obstBeta
	s.obstGamma += t.obstGamma
	for i := range s.shape {
		s.shape[i] += t.shape[i]
	}
	s.fail += t.fail
	s.assertFail += t.assertFail
	s.newC3fail += t.newC3fail
	s.bigSmallDisagree += t.bigSmallDisagree
	s.ctlMutFail += t.ctlMutFail
	s.ctlMutTried += t.ctlMutTried
	s.ctlC3Classes += t.ctlC3Classes
	s.ctlC3Tries += t.ctlC3Tries
	s.ctlC3Hits += t.ctlC3Hits
	if len(s.msgs) < 40 {
		s.msgs = append(s.msgs, t.msgs...)
	}
}

func (s *redStats) note(f string, x ...any) {
	if len(s.msgs) < 40 {
		s.msgs = append(s.msgs, fmt.Sprintf(f, x...))
	}
}

func bigPrimes(ps []int64) []*big.Int {
	out := make([]*big.Int, len(ps))
	for i, p := range ps {
		out[i] = bi(p)
	}
	return out
}

// run Lemma 9.29 on one compatible class, with the j-th admissible prime at each step (mut: mutated residues, a
// control). Returns the P0 primes used, the final analysis, and whether the class missed T_a mod 12 at the start.
func reduce(a, b int64, r, m int64, j int, mut bool, st *redStats, record bool) ([]*big.Int, cls, bool) {
	gps, _ := primesSq(gcd(r, m))
	if gcd(r, m) == 1 {
		gps = nil
	}
	R, Mb := bi(r), bi(m)
	c, err := analyse(a, b, R, Mb, bigPrimes(gps))
	if err != nil {
		panic(err)
	}
	if meetsTa12(a, c) {
		return nil, c, false
	}
	// primes l >= 5 of m b
	var big5 []int64
	{
		mb := m * b
		if mb < 0 {
			mb = -mb
		}
		ps, _ := primesSq(mb)
		for _, p := range ps {
			if p >= 5 {
				big5 = append(big5, p)
			}
		}
	}
	lo := bi(m + abs(b) + 1)
	assert := func(ok bool, what string) {
		if !ok {
			st.assertFail++
			st.note("ASSERT %s: a=%d b=%d r=%d m=%d", what, a, b, r, m)
		}
	}
	var P0 []*big.Int
	g := gcd(r, m)
	if a == -1 {
		q3 := bmod(c.q, 3) == 0
		if q3 && bmod(c.A, 3) == 2 {
			if record {
				st.obst3++
			}
			// facts 1-3 and g = 2b (mod 3)
			assert(g%3 != 0, "fact1 3∤g")
			assert(md(b, 3) != 0, "fact2 3∤b")
			assert(md(r-b, gcd(3, m)) == 0, "fact3 r=b mod (3,m)")
			assert(md(g-2*b, 3) == 0, "g=2b mod 3")
			res, mods := []int64{5}, []int64{12}
			if mut {
				res[0] = 1 // control: p3 = 1 (mod 12) leaves the obstruction at 3
			}
			for _, l := range big5 {
				res, mods = append(res, 1), append(mods, l)
			}
			p3 := findPrimes(res, mods, nil, 0, lo, func(p *big.Int) bool { return bmod(p, 9) == 8 }, j)[j-1]
			P0 = append(P0, p3)
			R2, M2 := subprog(R, Mb, P0)
			c, err = analyse(a, b, R2, M2, append(bigPrimes(gps), P0...))
			if err != nil || !c.gOK {
				panic(fmt.Sprint("g0 != g P0 ", err))
			}
			if !(c.c1 && c.c2 && c.hasA) {
				return P0, c, true
			}
		}
		if bmod(c.q, 4) == 0 && bmod(c.A, 4) == 3 {
			if record {
				st.obst4++
			}
			assert(md(r-b, gcd(4, m)) == 0, "step4 r=b mod (4,m)")
			assert(md(bmod(c.g, 4)+b, 4) == 0, "step4 g=-b mod 4")
			res, mods := []int64{3, 1}, []int64{8, 3}
			if mut {
				res[0] = 1 // control: p4 = 1 (mod 8) leaves the obstruction at 4
			}
			for _, l := range big5 {
				res, mods = append(res, 1), append(mods, l)
			}
			var ex []*big.Int
			if len(P0) == 1 {
				ex = append(ex, P0[0])
			}
			p4 := findPrimes(res, mods, ex, 1, lo, nil, j)[j-1]
			P0 = append(P0, p4)
			R2, M2 := subprog(R, Mb, P0)
			c, err = analyse(a, b, R2, M2, append(bigPrimes(gps), P0...))
			if err != nil || !c.gOK {
				panic(fmt.Sprint("g0 != g P0 ", err))
			}
		}
	} else {
		if record {
			st.obstA++
		}
		N4 := m%4 == 0 && md(r-b, 4) != 0
		N3 := md(b, 3) == 0 || (m%3 == 0 && md(r-b, 3) != 0)
		var res, mods []int64
		var skip func(*big.Int) bool
		switch {
		case !N4:
			if record {
				st.obstAlpha++
			}
			res, mods = []int64{5}, []int64{24}
			if mut {
				res[0] = 1 // control: p = 1 (mod 24) changes nothing modulo 12
			}
		case !N3:
			if record {
				st.obstBeta++
			}
			assert(g%3 != 0 && md(b, 3) != 0, "beta 3∤gb")
			assert(bmod(c.lam, 4) != 0, "beta 4∤λ(g)")
			res, mods = []int64{7}, []int64{12}
			if mut {
				res[0] = 1 // control: p = 1 (mod 12) changes nothing modulo 12
			}
			skip = func(p *big.Int) bool { return bmod(p, 9) == 1 }
		default:
			if record {
				st.obstGamma++
			}
			st.fail++
			st.note("GAMMA OBSTRUCTION (claimed impossible): a=%d b=%d r=%d m=%d", a, b, r, m)
			return nil, c, true
		}
		for _, l := range big5 {
			res, mods = append(res, 2), append(mods, l)
		}
		p := findPrimes(res, mods, nil, 0, lo, skip, j)[j-1]
		P0 = append(P0, p)
		R2, M2 := subprog(R, Mb, P0)
		c, err = analyse(a, b, R2, M2, append(bigPrimes(gps), P0...))
		if err != nil || !c.gOK {
			panic(fmt.Sprint("g0 != g P0 ", err))
		}
	}
	return P0, c, true
}

func abs(x int64) int64 {
	if x < 0 {
		return -x
	}
	return x
}

func cmdRed(args []string) {
	fs := flag.NewFlagSet("red", flag.ExitOnError)
	M := fs.Int64("M", 300, "largest modulus")
	ps := fs.String("pairs", "all", "sixty | all | a:b,...")
	B := fs.Int64("bmax", 51, "for -pairs all")
	K := fs.Int("K", 2, "use the j-th admissible prime, j = 1..K")
	Mc := fs.Int64("Mctl", 120, "largest modulus for the C3-violator control")
	Kc := fs.Int("Kctl", 40, "single primes tried in the C3-violator control (pairs among the first Kctl/4)")
	threads := fs.Int("threads", 8, "threads")
	fs.Parse(args)
	pairs := parsePairs(*ps, *B)
	type job struct {
		pr pair
		m  int64
	}
	jobs := make(chan job, 256)
	var mu sync.Mutex
	var tot redStats
	perPairShape := map[pair]*[3]int64{}
	var wg sync.WaitGroup
	for t := 0; t < *threads; t++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for jb := range jobs {
				var st redStats
				var shape [3]int64
				a, b, m := jb.pr.a, jb.pr.b, jb.m
				for r := int64(0); r < m; r++ {
					f := compat(a, b, r, m, 0)
					// the big-integer analysis must agree with compat on C1, C2, C3
					gps, _ := primesSq(gcd(r, m))
					if gcd(r, m) == 1 {
						gps = nil
					}
					c0, err := analyse(a, b, bi(r), bi(m), bigPrimes(gps))
					if err != nil {
						panic(err)
					}
					fb := 0
					if !c0.c1 {
						fb = 1
					} else if !c0.c2 {
						fb = 2
					} else if !c0.c3 {
						fb = 3
					}
					if f != fb {
						st.bigSmallDisagree++
						st.note("big/small disagree a=%d b=%d r=%d m=%d: %d vs %d", a, b, r, m, f, fb)
					}
					if f == 3 && m <= *Mc {
						// control: no auxiliary P0 makes a C3-violating class satisfy C1, C2 and the T_a condition
						st.ctlC3Classes++
						var cand []*big.Int
						p := new(big.Int).SetInt64(m + abs(b) + 1)
						for len(cand) < *Kc {
							p.Add(p, b1)
							if p.ProbablyPrime(25) {
								cand = append(cand, new(big.Int).Set(p))
							}
						}
						tries := [][]*big.Int{}
						for _, x := range cand {
							tries = append(tries, []*big.Int{x})
						}
						for i := 0; i < *Kc/4; i++ {
							for k := i + 1; k < *Kc/4; k++ {
								tries = append(tries, []*big.Int{cand[i], cand[k]})
							}
						}
						for _, P0 := range tries {
							R2, M2 := subprog(bi(r), bi(m), P0)
							c, err := analyse(a, b, R2, M2, append(bigPrimes(gps), P0...))
							if err != nil {
								panic(err)
							}
							st.ctlC3Tries++
							if c.c1 && c.c2 && c.hasA && meetsTa12(a, c) {
								st.ctlC3Hits++
								st.note("CTL-C3 HIT a=%d b=%d r=%d m=%d P0=%v", a, b, r, m, P0)
							}
						}
					}
					if f != 0 {
						continue
					}
					st.classes++
					if !c0.hasA {
						st.fail++
						st.note("NO CLASS a=%d b=%d r=%d m=%d", a, b, r, m)
						continue
					}
					for j := 1; j <= *K; j++ {
						P0, c, obst := reduce(a, b, r, m, j, false, &st, j == 1)
						if j == 1 {
							shape[len(P0)]++
						}
						ok := c.c1 && c.c2 && c.hasA && meetsTa12(a, c) && c.mp.Cmp(c0.mp) == 0
						if ok {
							// g0 = g P0 was checked inside analyse (product of the primes = gcd)
						}
						if !ok {
							st.fail++
							st.note("FAIL a=%d b=%d r=%d m=%d j=%d P0=%v c1=%v c2=%v", a, b, r, m, j, P0, c.c1, c.c2)
						}
						if ok && !c.c3 {
							st.newC3fail++
							st.note("new progression not C3: a=%d b=%d r=%d m=%d", a, b, r, m)
						}
						if obst && j == 1 {
							// control: mutated residues must break the lemma
							st.ctlMutTried++
							_, cm, _ := reduce(a, b, r, m, 1, true, &redStats{}, false)
							if !(cm.c1 && cm.c2 && cm.hasA && meetsTa12(a, cm)) {
								st.ctlMutFail++
							}
						}
						if !obst {
							break
						}
					}
				}
				mu.Lock()
				tot.add(&st)
				if perPairShape[jb.pr] == nil {
					perPairShape[jb.pr] = &[3]int64{}
				}
				for i := range shape {
					perPairShape[jb.pr][i] += shape[i]
					tot.shape[i] += shape[i]
				}
				mu.Unlock()
			}
		}()
	}
	for _, pr := range pairs {
		for m := int64(1); m <= *M; m++ {
			jobs <- job{pr, m}
		}
	}
	close(jobs)
	wg.Wait()
	for _, s := range tot.msgs {
		fmt.Println(s)
	}
	fmt.Printf("pairs=%d, 1 <= m <= %d, K=%d\n", len(pairs), *M, *K)
	fmt.Printf("compatible classes %d; obstructions: a=-1 at 3: %d, a=-1 at 4: %d; a=1: %d (alpha %d, beta %d, gamma %d)\n",
		tot.classes, tot.obst3, tot.obst4, tot.obstA, tot.obstAlpha, tot.obstBeta, tot.obstGamma)
	fmt.Printf("P0 shape (j=1): empty %d, one prime %d, two primes %d\n", tot.shape[0], tot.shape[1], tot.shape[2])
	fmt.Printf("FAILURES of Lemma 9.29 (C1, C2, class meets T_a mod 12, g0 = g P0, m0' = m'): %d; assertion failures (facts of the proof): %d\n",
		tot.fail, tot.assertFail)
	fmt.Printf("reduced progressions failing C3: %d (expected 0: C1, C2 and a class meeting T_a mod 12 imply C3)\n", tot.newC3fail)
	fmt.Printf("big/small compatibility disagreements: %d\n", tot.bigSmallDisagree)
	fmt.Printf("CONTROL mutated residues: %d of %d obstructed classes not repaired (must be all)\n", tot.ctlMutFail,
		tot.ctlMutTried)
	fmt.Printf("CONTROL C3-violators (m <= %d): %d classes, %d choices of P0, hits %d (must be 0)\n", *Mc,
		tot.ctlC3Classes, tot.ctlC3Tries, tot.ctlC3Hits)
}

// ---------------------------------------------------------------- witnesses

// factor n > 0 completely (trial division, then Pollard–Brent rho); ok false if a cofactor resists
func factorBig(n *big.Int, budget int) (map[string]*big.Int, map[string]int, bool) {
	fac := map[string]*big.Int{}
	exp := map[string]int{}
	x := new(big.Int).Set(n)
	add := func(p *big.Int) {
		k := p.String()
		fac[k] = new(big.Int).Set(p)
		exp[k]++
	}
	for p := int64(2); p < 100000; p++ {
		bp := bi(p)
		for new(big.Int).Mod(x, bp).Sign() == 0 {
			add(bp)
			x.Div(x, bp)
		}
		if x.Cmp(b1) == 0 {
			return fac, exp, true
		}
		if p*p > 1<<62 {
			break
		}
	}
	stack := []*big.Int{x}
	for len(stack) > 0 {
		y := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if y.Cmp(b1) == 0 {
			continue
		}
		if y.ProbablyPrime(30) {
			add(y)
			continue
		}
		d := rho(y, budget)
		if d == nil {
			return fac, exp, false
		}
		stack = append(stack, d, new(big.Int).Div(y, d))
	}
	return fac, exp, true
}

func rho(n *big.Int, budget int) *big.Int {
	for c := int64(1); c < 20; c++ {
		C := bi(c)
		y, x, q := big.NewInt(2), big.NewInt(2), big.NewInt(1)
		g := big.NewInt(1)
		ys := new(big.Int)
		rr := 1
		it := 0
		f := func(z *big.Int) *big.Int {
			z2 := new(big.Int).Mul(z, z)
			z2.Add(z2, C)
			return z2.Mod(z2, n)
		}
		for g.Cmp(b1) == 0 && it < budget {
			x.Set(y)
			for i := 0; i < rr; i++ {
				y = f(y)
			}
			k := 0
			for k < rr && g.Cmp(b1) == 0 {
				ys.Set(y)
				lim := 128
				if rr-k < lim {
					lim = rr - k
				}
				for i := 0; i < lim; i++ {
					y = f(y)
					d := new(big.Int).Sub(x, y)
					d.Abs(d)
					q.Mul(q, d)
					q.Mod(q, n)
				}
				g = bgcd(q, n)
				k += lim
				it += lim
			}
			rr *= 2
		}
		if g.Cmp(n) == 0 {
			g = big.NewInt(1)
			for g.Cmp(b1) == 0 {
				ys = f(ys)
				d := new(big.Int).Sub(x, ys)
				g = bgcd(d.Abs(d), n)
			}
		}
		if g.Cmp(b1) != 0 && g.Cmp(n) != 0 {
			return g
		}
	}
	return nil
}

// parse "[a, b, r, m, [p1, p2, ...], k, np0, j]"
func parseWit(s string) (int64, int64, int64, int64, []*big.Int, bool) {
	a, b, r, m, ps, _, ok := parseWit2(s)
	return a, b, r, m, ps, ok
}

func parseWit2(s string) (int64, int64, int64, int64, []*big.Int, int64, bool) {
	s = strings.TrimSpace(s)
	i := strings.Index(s, "[")
	j := strings.Index(s[i+1:], "[") + i + 1
	k := strings.Index(s[j:], "]") + j
	head := strings.Split(strings.Trim(s[i+1:j], " ,"), ",")
	if len(head) != 4 {
		return 0, 0, 0, 0, nil, 0, false
	}
	v := make([]int64, 4)
	for t := range head {
		v[t], _ = strconv.ParseInt(strings.TrimSpace(head[t]), 10, 64)
	}
	var ps []*big.Int
	for _, f := range strings.Split(s[j+1:k], ",") {
		if strings.TrimSpace(f) == "" {
			continue // empty list: M = 1
		}
		p, ok := new(big.Int).SetString(strings.TrimSpace(f), 10)
		if !ok {
			return 0, 0, 0, 0, nil, 0, false
		}
		ps = append(ps, p)
	}
	var typ int64 = -1
	rest := strings.Split(strings.Trim(s[k+1:], " ,]"), ",")
	if len(rest) > 0 {
		if x, err := strconv.ParseInt(strings.TrimSpace(rest[0]), 10, 64); err == nil {
			typ = x
		}
	}
	return v[0], v[1], v[2], v[3], ps, typ, true
}

func inE(t *big.Int) bool { // t in E = {-s^2, -3 s^2 : s odd}
	if t.Sign() >= 0 {
		return false
	}
	u := new(big.Int).Neg(t)
	if u.Bit(0) == 0 {
		return false
	}
	s := new(big.Int).Sqrt(u)
	if new(big.Int).Mul(s, s).Cmp(u) == 0 {
		return true
	}
	if new(big.Int).Mod(u, b3).Sign() == 0 {
		w := new(big.Int).Div(u, b3)
		s = new(big.Int).Sqrt(w)
		return new(big.Int).Mul(s, s).Cmp(w) == 0
	}
	return false
}

// checkWitness: (W1)–(W3) from the definition; returns status "ok", "skip" (factorisation budget) or a failure
// reason; with ctl, the solution t is multiplied by a non-residue at one odd prime of Q (must then fail).
func checkWitness(a, b, r, m int64, ps []*big.Int, budget int, ctl bool) string {
	return checkWitness2(a, b, r, m, ps, budget, ctl, false)
}

// checkWitness2: as checkWitness; with odd, also that t has odd order modulo Q (t^(odd part of phi(Q)) = 1).
func checkWitness2(a, b, r, m int64, ps []*big.Int, budget int, ctl, odd bool) string {
	B := bi(b)
	M := big.NewInt(1)
	seen := map[string]bool{}
	for _, p := range ps {
		if seen[p.String()] {
			return "repeated prime"
		}
		seen[p.String()] = true
		if p.Bit(0) == 0 || !p.ProbablyPrime(30) {
			return "not an odd prime"
		}
		M.Mul(M, p)
	}
	g := gcd(r, m)
	if g == 0 {
		g = m
	}
	G := bi(g)
	// (W2)
	if bgcd(M, bi(m)).Cmp(G) != 0 {
		return "W2"
	}
	// (W1)
	lam := big.NewInt(1)
	qf := map[string]*big.Int{}
	qe := map[string]int{}
	for _, p := range ps {
		d := new(big.Int).Sub(p, bi(a))
		lam = blcm(lam, d)
		f, e, ok := factorBig(d, budget)
		if !ok {
			return "skip"
		}
		for k, v := range f {
			qf[k] = v
			if e[k] > qe[k] {
				qe[k] = e[k]
			}
		}
	}
	if bgcd(M, B).Cmp(b1) != 0 || bgcd(M, lam).Cmp(b1) != 0 || bgcd(B, lam).Cmp(b1) != 0 {
		return "W1 gcd"
	}
	if inE(new(big.Int).Mul(B, M)) {
		return "W1 E"
	}
	// (W3)
	mp := m / g
	rp := md(r/g, mp)
	Mg := new(big.Int).Div(M, G)
	t1 := new(big.Int).ModInverse(new(big.Int).Mod(M, lam), lam)
	if t1 == nil {
		return "W3 inverse"
	}
	t1.Mul(t1, new(big.Int).Mod(B, lam))
	t1.Mod(t1, lam)
	var t2 *big.Int
	if mp == 1 {
		t2 = big.NewInt(0)
	} else {
		t2 = new(big.Int).ModInverse(new(big.Int).Mod(Mg, bi(mp)), bi(mp))
		if t2 == nil {
			return "W3 inverse mod m'"
		}
		t2.Mul(t2, bi(rp))
		t2.Mod(t2, bi(mp))
	}
	t, Q, ok := crt2(t1, lam, t2, bi(mp))
	if !ok {
		return "W3 unsolvable"
	}
	if mp > 1 {
		pm, _ := primesSq(mp)
		for _, p := range pm {
			e, x := 0, mp
			for x%p == 0 {
				x /= p
				e++
			}
			k := strconv.FormatInt(p, 10)
			qf[k] = bi(p)
			if e > qe[k] {
				qe[k] = e
			}
		}
	}
	// check the factorisation of Q
	chk := big.NewInt(1)
	for k, p := range qf {
		chk.Mul(chk, new(big.Int).Exp(p, bi(int64(qe[k])), nil))
	}
	if chk.Cmp(Q) != 0 {
		return "factorisation of Q"
	}
	if bgcd(t, Q).Cmp(b1) != 0 {
		return "t not a unit"
	}
	if ctl {
		// multiply t by u = non-residue mod the largest odd prime l of Q, u = 1 mod Q / l^e
		var lstar *big.Int
		for _, p := range qf {
			if p.Cmp(b2) != 0 && (lstar == nil || p.Cmp(lstar) > 0) {
				lstar = p
			}
		}
		if lstar == nil {
			return "ctl: no odd prime"
		}
		le := new(big.Int).Exp(lstar, bi(int64(qe[lstar.String()])), nil)
		n := big.NewInt(2)
		for big.Jacobi(n, lstar) != -1 {
			n.Add(n, b1)
		}
		rest := new(big.Int).Div(Q, le)
		u, _, _ := crt2(n, le, b1, rest)
		t.Mul(t, u)
		t.Mod(t, Q)
	}
	for k, p := range qf {
		e := qe[k]
		if p.Cmp(b2) == 0 {
			if e >= 3 && bmod(t, 8) != 1 {
				return "not a square mod 8"
			}
			if e == 2 && bmod(t, 4) != 1 {
				return "not a square mod 4"
			}
			continue
		}
		if big.Jacobi(new(big.Int).Mod(t, p), p) != 1 {
			return "not a square mod " + k
		}
	}
	if odd {
		phi := big.NewInt(1)
		for k, p := range qf {
			pe := new(big.Int).Exp(p, bi(int64(qe[k]-1)), nil)
			phi.Mul(phi, pe.Mul(pe, new(big.Int).Sub(p, b1)))
		}
		for phi.Bit(0) == 0 {
			phi.Rsh(phi, 1)
		}
		if new(big.Int).Exp(t, phi, Q).Cmp(new(big.Int).Mod(b1, Q)) != 0 {
			return "not of odd order"
		}
	}
	return "ok"
}

func cmdWit(args []string) {
	fs := flag.NewFlagSet("wit", flag.ExitOnError)
	in := fs.String("in", "", "witness file (gzip or plain), lines [a, b, r, m, [primes], k, np0, j]")
	budget := fs.Int("budget", 200000, "Pollard rho iterations per cofactor")
	every := fs.Int("every", 1, "check every n-th line")
	typecol := fs.Bool("typecol", false, "the number after the prime list is 1 for an odd-order witness (then checked)")
	threads := fs.Int("threads", 8, "threads")
	fs.Parse(args)
	fh, err := os.Open(*in)
	if err != nil {
		panic(err)
	}
	var rd *bufio.Scanner
	if strings.HasSuffix(*in, ".gz") {
		z, err := gzip.NewReader(fh)
		if err != nil {
			panic(err)
		}
		rd = bufio.NewScanner(z)
	} else {
		rd = bufio.NewScanner(fh)
	}
	rd.Buffer(make([]byte, 1<<20), 1<<20)
	lines := make(chan string, 256)
	var mu sync.Mutex
	counts := map[string]int{}
	ctlCounts := map[string]int{}
	var compatFail int
	var wg sync.WaitGroup
	for t := 0; t < *threads; t++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for s := range lines {
				a, b, r, m, ps, typ, ok := parseWit2(s)
				oddReq := *typecol && typ == 1
				if !ok {
					mu.Lock()
					counts["parse"]++
					mu.Unlock()
					continue
				}
				cf := compat(a, b, r, m, 0) != 0
				st := checkWitness2(a, b, r, m, ps, *budget, false, oddReq)
				if oddReq && st == "ok" {
					mu.Lock()
					counts["of which odd order"]++
					mu.Unlock()
				}
				cst := ""
				if st == "ok" {
					cst = checkWitness(a, b, r, m, ps, *budget, true)
				}
				mu.Lock()
				if cf {
					compatFail++
				}
				counts[st]++
				if st == "ok" {
					switch cst {
					case "ok":
						ctlCounts["ACCEPTED (bad)"]++
					case "ctl: no odd prime":
						ctlCounts["not applicable"]++
					default:
						ctlCounts["rejected"]++
					}
				}
				if st != "ok" && st != "skip" {
					fmt.Printf("FAIL %s: %s\n", st, s)
				}
				mu.Unlock()
			}
		}()
	}
	n := 0
	for rd.Scan() {
		if n%*every == 0 {
			lines <- rd.Text()
		}
		n++
	}
	close(lines)
	wg.Wait()
	keys := make([]string, 0, len(counts))
	for k := range counts {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	fmt.Printf("lines read %d, checked every %d-th; classes not compatible by Def. 1.16: %d\n", n, *every, compatFail)
	for _, k := range keys {
		fmt.Printf("  %s: %d\n", k, counts[k])
	}
	fmt.Printf("control (t times a non-residue at one odd prime of Q): rejected %d, accepted %d, not applicable (Q a power of 2) %d\n",
		ctlCounts["rejected"], ctlCounts["ACCEPTED (bad)"], ctlCounts["not applicable"])
}

// ---------------------------------------------------------------- explicit numbers

func cmdBig(args []string) {
	fs := flag.NewFlagSet("big", flag.ExitOnError)
	dir := fs.String("dir", ".", "directory of ab-carmichael/erdos/out/*.txt")
	M := fs.Int64("M", 2000, "necessity check up to this modulus")
	fs.Parse(args)
	// file name -> (a, b, the class claimed: residue mod 12 or 36)
	spec := map[string][4]int64{
		"carm11":     {1, 1, 11, 12},
		"carm3mod36": {1, 1, 3, 36},
		"lc1":        {-1, -1, 1, 12},
		"a208728_1":  {1, -1, 1, 12},
		"p1_3_1":     {1, 3, 1, 12},
		"p1_m3_11":   {1, -3, 11, 12},
		"pm1_3_1":    {-1, 3, 1, 12},
		"p1_5_3":     {1, 5, 3, 36},
		"p1_9_11":    {1, 9, 11, 12},
		"p1_m9_1":    {1, -9, 1, 12},
		"p1_15_1":    {1, 15, 1, 12},
		"pm1_m9_1":   {-1, -9, 1, 12},
		"pm1_45_1":   {-1, 45, 1, 12},
		"p1_35_11":   {1, 35, 11, 12},
		"p1_35_1":    {1, 35, 1, 12},
	}
	names := make([]string, 0, len(spec))
	for k := range spec {
		names = append(names, k)
	}
	sort.Strings(names)
	var tot, bad, necPairs, necExc, ctlRej int
	for _, nm := range names {
		sp := spec[nm]
		a, b := sp[0], sp[1]
		fh, err := os.Open(filepath.Join(*dir, nm+".txt"))
		if err != nil {
			fmt.Printf("%s: missing\n", nm)
			bad++
			continue
		}
		sc := bufio.NewScanner(fh)
		k := 0
		for sc.Scan() {
			f := strings.Fields(sc.Text())
			if len(f) < 3 {
				continue
			}
			n, _ := new(big.Int).SetString(f[0], 10)
			var ps []*big.Int
			for _, x := range f[1:] {
				p, _ := new(big.Int).SetString(x, 10)
				ps = append(ps, p)
			}
			tot++
			k++
			ok := true
			why := ""
			prod := big.NewInt(1)
			seen := map[string]bool{}
			for _, p := range ps {
				if seen[p.String()] || !p.ProbablyPrime(30) {
					ok = false
					why = "prime list"
				}
				seen[p.String()] = true
				prod.Mul(prod, p)
			}
			if prod.Cmp(n) != 0 {
				ok, why = false, "product"
			}
			B := bi(b)
			if n.Cmp(B) == 0 || bgcd(n, B).Cmp(b1) != 0 {
				ok, why = false, "n = b or not prime to b"
			}
			nb := new(big.Int).Sub(n, B)
			for _, p := range ps {
				if new(big.Int).Mod(nb, new(big.Int).Sub(p, bi(a))).Sign() != 0 {
					ok, why = false, "p - a does not divide n - b"
				}
			}
			// control: the same n tested for (a, b + 2) must fail
			nb2 := new(big.Int).Sub(n, bi(b+2))
			rej := false
			for _, p := range ps {
				if new(big.Int).Mod(nb2, new(big.Int).Sub(p, bi(a))).Sign() != 0 {
					rej = true
				}
			}
			if rej {
				ctlRej++
			}
			cl := bmod(n, sp[3])
			if cl != sp[2] {
				ok, why = false, fmt.Sprintf("class %d mod %d, claimed %d", cl, sp[3], sp[2])
			}
			for m := int64(2); m <= *M; m++ {
				necPairs++
				if compat(a, b, bmod(n, m), m, 0) != 0 {
					necExc++
					fmt.Printf("NEC EXCEPTION %s n=%v m=%d\n", nm, n, m)
				}
			}
			if !ok {
				bad++
			}
			fmt.Printf("%-11s (a,b)=(%d,%d) #%d: %s%s; digits %d, omega %d, n mod 12 = %d, n mod 36 = %d\n", nm, a, b,
				k, map[bool]string{true: "ok", false: "FAIL "}[ok], why, len(n.String()), len(ps), bmod(n, 12), bmod(n, 36))
		}
		fh.Close()
	}
	fmt.Printf("numbers %d, failures %d; necessity pairs (n, m), m <= %d: %d, exceptions %d; control (b+2) rejected %d of %d\n",
		tot, bad, *M, necPairs, necExc, ctlRej, tot)
}

// ---------------------------------------------------------------- main

func main() {
	if len(os.Args) < 2 {
		fmt.Fprintln(os.Stderr, "usage: sec97 enum|nec|equiv|cor|census|red|wit|big [flags]")
		os.Exit(2)
	}
	cmd, args := os.Args[1], os.Args[2:]
	switch cmd {
	case "enum":
		cmdEnum(args)
	case "nec":
		cmdNec(args)
	case "equiv":
		cmdEquiv(args)
	case "cor":
		cmdCor(args)
	case "census":
		cmdCensus(args)
	case "red":
		cmdRed(args)
	case "wit":
		cmdWit(args)
	case "big":
		cmdBig(args)
	default:
		fmt.Fprintln(os.Stderr, "unknown command", cmd)
		os.Exit(2)
	}
}
