// Computation C1: which Carmichael-compatible residue classes r mod m (m <= N)
// need Larsen's Lemma 18, and does each of them contain a Carmichael number below 2^64?
//
// Categories of a class r mod m (g = gcd(r, m), with gcd(0, m) = m):
//   I  incompatible (Larsen p. 5): (g, 2 phi(g)) > 1, or h = (lambda(g), m) does not divide r - 1,
//      or 36 | m, r = 3 (mod 12) and r/g = 5, 7 (mod 12).
//   A  compatible, g = 1 (reduced class): covered by Theorem 1.6 of the paper, no Lemma 18.
//   B  compatible, g > 1, and M = g is a witness: the target t = g^{-1} (mod lambda(g)),
//      t = r/g (mod m/g) has odd order modulo Q = lcm(lambda(g), m/g). Covered with P = 1.
//   C  compatible, g > 1, M = g is not a witness: Larsen's route needs Lemma 18 here.
// For every class the program records the least Carmichael number in it (from the input list).
// The witness lemma (Lemma 9.9 of the paper): a class that contains one Carmichael number contains more than
// x^{1/168 - eps} of them (given Larsen's Proposition 1), with no Lemma 18.
//
// Output: one summary line per modulus to stdout; with -wit FILE, the lines "m r n0" for every
// class of category C, n0 the least Carmichael number in the class (0 if none); with -bad FILE,
// "m r n" for every input number that falls in an incompatible class (the must-fail control).
package main

import (
	"bufio"
	"flag"
	"fmt"
	"os"
	"runtime"
	"sort"
	"strconv"
	"sync"
)

func gcd(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func lcm(a, b uint64) uint64 { return a / gcd(a, b) * b }

// factor by trial division (small numbers only)
func factor(n uint64) map[uint64]int {
	f := map[uint64]int{}
	for p := uint64(2); p*p <= n; p++ {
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

func phiOf(f map[uint64]int) uint64 {
	r := uint64(1)
	for p, e := range f {
		r *= p - 1
		for i := 1; i < e; i++ {
			r *= p
		}
	}
	return r
}

// Carmichael lambda
func carLambda(f map[uint64]int) uint64 {
	r := uint64(1)
	for p, e := range f {
		var l uint64
		if p == 2 {
			switch {
			case e == 1:
				l = 1
			case e == 2:
				l = 2
			default:
				l = 1 << uint(e-2)
			}
		} else {
			l = p - 1
			for i := 1; i < e; i++ {
				l *= p
			}
		}
		r = lcm(r, l)
	}
	return r
}

func mulmod(a, b, m uint64) uint64 {
	// m < 2^32 here, so a*b < 2^64
	return a * b % m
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

// inverse of a mod m (gcd(a,m)=1), extended Euclid with signed ints
func invmod(a, m uint64) (uint64, bool) {
	if m == 1 {
		return 0, true
	}
	var t, newt int64 = 0, 1
	var r, newr int64 = int64(m), int64(a % m)
	for newr != 0 {
		q := r / newr
		t, newt = newt, t-q*newt
		r, newr = newr, r-q*newr
	}
	if r != 1 {
		return 0, false
	}
	if t < 0 {
		t += int64(m)
	}
	return uint64(t), true
}

// CRT: x = a1 mod m1, x = a2 mod m2; returns x mod lcm, ok
func crt(a1, m1, a2, m2 uint64) (uint64, uint64, bool) {
	g := gcd(m1, m2)
	if (a1%g) != (a2%g) {
		return 0, 0, false
	}
	l := lcm(m1, m2)
	// x = a1 + m1 * k, m1 k = a2 - a1 mod m2  -> k = (a2-a1)/g * inv(m1/g) mod m2/g
	m2g := m2 / g
	diff := (a2%m2 + m2 - a1%m2) % m2
	diff /= g
	inv, ok := invmod((m1/g)%m2g, m2g)
	if !ok {
		return 0, 0, false
	}
	k := diff % m2g * inv % m2g
	x := (a1 + m1*k) % l
	return x, l, true
}

type classInfo struct {
	cat byte // 'I','A','B','C'
}

// squareMode: category B means "M = g is a square-witness" (target t a square modulo Q;
// Definition 9.8 of the paper), used with Proposition 1 for every l0 (Section 9.1) instead of Proposition 1.
var squareMode bool

func isSquareMod(t, Q uint64) bool {
	for p, e := range factor(Q) {
		pe := uint64(1)
		for i := 0; i < e; i++ {
			pe *= p
		}
		x := t % pe
		if p == 2 {
			if (e == 2 && x%4 != 1) || (e >= 3 && x%8 != 1) {
				return false
			}
			continue
		}
		ph := pe / p * (p - 1)
		if powmod(x, ph/2, pe) != 1 {
			return false
		}
	}
	return true
}

func classify(m, r uint64) byte {
	g := gcd(r, m)
	if r == 0 {
		g = m
	}
	fg := factor(g)
	phig := phiOf(fg)
	if gcd(g, 2*phig) != 1 {
		return 'I'
	}
	lg := carLambda(fg)
	h := gcd(lg, m)
	// h | r - 1 ; r in [0,m)
	if ((r+m-1)%m)%h != 0 { // (r-1) mod m, and h | m
		return 'I'
	}
	if m%36 == 0 && r%12 == 3 {
		q := (r / g) % 12
		if q == 5 || q == 7 {
			return 'I'
		}
	}
	if g == 1 {
		return 'A'
	}
	// M = g as witness: t = g^{-1} mod lambda(g), t = r/g mod m/g
	ginv, ok := invmod(g%lg, lg)
	if !ok {
		panic("g not invertible mod lambda(g)")
	}
	t, Q, ok := crt(ginv, lg, (r/g)%(m/g), m/g)
	if !ok {
		panic(fmt.Sprintf("CRT inconsistent for compatible class m=%d r=%d", m, r))
	}
	if gcd(t, Q) != 1 {
		panic("target not a unit")
	}
	if squareMode {
		if isSquareMod(t, Q) {
			return 'B'
		}
		return 'C'
	}
	lQ := carLambda(factor(Q))
	o := lQ
	for o%2 == 0 {
		o /= 2
	}
	if powmod(t, o, Q) == 1%Q {
		return 'B'
	}
	return 'C'
}

func readList(path string) []uint64 {
	f, err := os.Open(path)
	if err != nil {
		panic(err)
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	var v []uint64
	for sc.Scan() {
		s := sc.Text()
		if s == "" {
			continue
		}
		x, err := strconv.ParseUint(s, 10, 64)
		if err != nil {
			panic(err)
		}
		v = append(v, x)
	}
	return v
}

func main() {
	listPath := flag.String("list", "", "file of numbers (one per line, increasing)")
	N := flag.Uint64("N", 1000, "largest modulus")
	m0 := flag.Uint64("m0", 2, "smallest modulus")
	threads := flag.Int("threads", 8, "threads")
	witPath := flag.String("wit", "", "write category-C classes with least witness")
	badPath := flag.String("bad", "", "write list members lying in incompatible classes")
	cntPath := flag.String("counts", "", "write per-modulus counts: m I A B C hitI hitA hitB hitC Cmissing")
	sq := flag.Bool("square", false, "category B = M = g is a square-witness (Proposition 1 for every l0)")
	flag.Parse()
	squareMode = *sq
	runtime.GOMAXPROCS(*threads)
	nums := readList(*listPath)
	if !sort.SliceIsSorted(nums, func(i, j int) bool { return nums[i] < nums[j] }) {
		panic("list not sorted")
	}
	fmt.Printf("# list %s: %d numbers, min %d, max %d; moduli %d..%d\n", *listPath, len(nums), nums[0], nums[len(nums)-1], *m0, *N)

	type result struct {
		m                  uint64
		cnt                [4]int // I, A, B, C class counts
		hit                [4]int // classes with >= 1 list member
		badMembers         int    // list members in incompatible classes
		cMissing           int
		witLines, badLines []string
	}
	catIdx := map[byte]int{'I': 0, 'A': 1, 'B': 2, 'C': 3}
	results := make([]result, *N+1)
	var wg sync.WaitGroup
	jobs := make(chan uint64, 64)
	for w := 0; w < *threads; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for m := range jobs {
				first := make([]uint64, m)
				cnt := make([]int, m)
				for _, n := range nums {
					r := n % m
					if cnt[r] == 0 {
						first[r] = n
					}
					cnt[r]++
				}
				res := result{m: m}
				for r := uint64(0); r < m; r++ {
					c := classify(m, r)
					k := catIdx[c]
					res.cnt[k]++
					if cnt[r] > 0 {
						res.hit[k]++
					}
					if c == 'I' && cnt[r] > 0 {
						res.badMembers += cnt[r]
						if *badPath != "" {
							res.badLines = append(res.badLines, fmt.Sprintf("%d %d %d %d", m, r, first[r], cnt[r]))
						}
					}
					if c == 'C' {
						if cnt[r] == 0 {
							res.cMissing++
						}
						res.witLines = append(res.witLines, fmt.Sprintf("%d %d %d", m, r, first[r]))
					}
				}
				results[m] = res
			}
		}()
	}
	for m := *m0; m <= *N; m++ {
		jobs <- m
	}
	close(jobs)
	wg.Wait()

	var tot result
	var wf, bf *bufio.Writer
	if *witPath != "" {
		f, err := os.Create(*witPath)
		if err != nil {
			panic(err)
		}
		defer f.Close()
		wf = bufio.NewWriter(f)
		defer wf.Flush()
	}
	if *badPath != "" {
		f, err := os.Create(*badPath)
		if err != nil {
			panic(err)
		}
		defer f.Close()
		bf = bufio.NewWriter(f)
		defer bf.Flush()
	}
	var cf *bufio.Writer
	if *cntPath != "" {
		f, err := os.Create(*cntPath)
		if err != nil {
			panic(err)
		}
		defer f.Close()
		cf = bufio.NewWriter(f)
		defer cf.Flush()
	}
	missingMods := []uint64{}
	for m := *m0; m <= *N; m++ {
		res := results[m]
		for k := 0; k < 4; k++ {
			tot.cnt[k] += res.cnt[k]
			tot.hit[k] += res.hit[k]
		}
		tot.badMembers += res.badMembers
		tot.cMissing += res.cMissing
		if res.cMissing > 0 {
			missingMods = append(missingMods, m)
		}
		if m <= 60 || m%100 == 0 || res.cMissing > 0 {
			fmt.Printf("m=%d I=%d A=%d B=%d C=%d | hit I=%d A=%d B=%d C=%d | C without witness=%d\n",
				m, res.cnt[0], res.cnt[1], res.cnt[2], res.cnt[3], res.hit[0], res.hit[1], res.hit[2], res.hit[3], res.cMissing)
		}
		if cf != nil {
			fmt.Fprintf(cf, "%d %d %d %d %d %d %d %d %d %d\n", m, res.cnt[0], res.cnt[1], res.cnt[2], res.cnt[3],
				res.hit[0], res.hit[1], res.hit[2], res.hit[3], res.cMissing)
		}
		if wf != nil {
			for _, s := range res.witLines {
				fmt.Fprintln(wf, s)
			}
		}
		if bf != nil {
			for _, s := range res.badLines {
				fmt.Fprintln(bf, s)
			}
		}
	}
	fmt.Printf("TOTAL classes: I=%d A=%d B=%d C=%d (all %d)\n", tot.cnt[0], tot.cnt[1], tot.cnt[2], tot.cnt[3], tot.cnt[0]+tot.cnt[1]+tot.cnt[2]+tot.cnt[3])
	fmt.Printf("TOTAL classes containing >=1 list member: I=%d A=%d B=%d C=%d\n", tot.hit[0], tot.hit[1], tot.hit[2], tot.hit[3])
	fmt.Printf("list members in incompatible classes (summed over moduli): %d\n", tot.badMembers)
	fmt.Printf("category-C classes with no list member: %d, in %d moduli\n", tot.cMissing, len(missingMods))
	if len(missingMods) > 0 {
		lim := len(missingMods)
		if lim > 40 {
			lim = 40
		}
		fmt.Printf("first moduli with a C class lacking a witness: %v\n", missingMods[:lim])
	}
}
