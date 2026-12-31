// census: Lucas–Carmichael compatibility of the progressions r mod m, 2 <= m <= Mmax.
//
// For a progression r mod m let g = (r, m) (g = m for r = 0), lam(g) = lcm{p+1 : p | g} (lam(1) = 1) and
// h = (lam(g), m). The progression is called LC-compatible here if
//   (C1) g is odd and squarefree and (g, p+1) = 1 for every prime p | g, i.e. (g, 2 psi(g)) = 1;
//   (C2) h | r + 1;
//   (C3) if 3 | g and 9 | m, then r = 3 (mod 9).
// Proposition 9.17 of the paper proves these necessary. This program
//   (1) checks every Lucas–Carmichael number n <= N of the input list against every m <= Mmax: the class
//       n mod m must be LC-compatible (the necessity check), and runs the same test with Larsen's Carmichael
//       compatibility as a control that must fail;
//   (2) classifies every progression with m <= Mmax: incompatible (by which condition), reduced (g = 1),
//       containing a listed Lucas–Carmichael number, having an odd-order witness, having a square witness, or
//       none found;
//   (3) checks that no incompatible progression contains a listed number or has a witness.
// A witness for r mod m (Definition 9.18 of the paper) is M = g*P, P a product of distinct odd primes from
// a candidate list (primes <= B not dividing m), with M not in {1, 3}, (M, psi(M)) = 1, (M, m) = g, such that the
// system t = -M^{-1} (mod lam(M)), t = (r/g)(M/g)^{-1} (mod m/g) is solvable and its solution t is a square
// (square witness) or has odd order (odd-order witness) in (Z/QZ)^x, Q = lcm(lam(M), m/g).
// Witnesses are written to witnesses.txt for an independent check.
//
// Usage: census -lc lc1e11.txt -Mmax 300 -B 200 -k 3 -out DIR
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
	"sync"
	"sync/atomic"
)

func gcd(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func lcm(a, b uint64) uint64 {
	if a == 0 || b == 0 {
		return 0
	}
	g := gcd(a, b)
	hi, lo := bits.Mul64(a/g, b)
	if hi != 0 {
		panic("lcm overflow")
	}
	return lo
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

// modinv by extended Euclid on int64-safe values (m < 2^62)
func modinv(a, m uint64) (uint64, bool) {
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

var spf []uint32

func initSpf(n int) {
	spf = make([]uint32, n+1)
	for i := 2; i <= n; i++ {
		if spf[i] == 0 {
			for j := i; j <= n; j += i {
				if spf[j] == 0 {
					spf[j] = uint32(i)
				}
			}
		}
	}
}

func factorize(n uint64) map[uint64]int {
	f := map[uint64]int{}
	if n < uint64(len(spf)) {
		for n > 1 {
			p := uint64(spf[n])
			f[p]++
			n /= p
		}
		return f
	}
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

func primeFactors(n uint64) []uint64 {
	var ps []uint64
	for p := range factorize(n) {
		ps = append(ps, p)
	}
	sort.Slice(ps, func(i, j int) bool { return ps[i] < ps[j] })
	return ps
}

func isSquarefree(n uint64) bool {
	for _, e := range factorize(n) {
		if e > 1 {
			return false
		}
	}
	return true
}

// lamPlus(g) = lcm{p+1 : p | g}, 1 for g = 1
func lamPlus(primes []uint64) uint64 {
	l := uint64(1)
	for _, p := range primes {
		l = lcm(l, p+1)
	}
	return l
}

// Carmichael's lambda(g) for squarefree g: lcm{p-1}
func lamMinus(primes []uint64) uint64 {
	l := uint64(1)
	for _, p := range primes {
		l = lcm(l, p-1)
	}
	return l
}

// compatibility code: 0 compatible, 1 C1 fails, 2 C2 fails, 3 C3 fails
func lcCompat(r, m uint64) int {
	g := gcd(r, m)
	if g == 0 {
		g = m
	}
	if g%2 == 0 || !isSquarefree(g) {
		return 1
	}
	ps := primeFactors(g)
	for _, p := range ps {
		if gcd(g, p+1) != 1 {
			return 1
		}
	}
	h := gcd(lamPlus(ps), m)
	if (r+1)%h != 0 {
		return 2
	}
	if g%3 == 0 && m%9 == 0 && r%9 != 3 {
		return 3
	}
	return 0
}

// Larsen's Carmichael compatibility (control): 0 compatible, else incompatible
func carCompat(r, m uint64) int {
	g := gcd(r, m)
	if g == 0 {
		g = m
	}
	if g%2 == 0 || !isSquarefree(g) {
		return 1
	}
	ps := primeFactors(g)
	for _, p := range ps {
		if gcd(g, p-1) != 1 {
			return 1
		}
	}
	h := gcd(lamMinus(ps), m)
	// h | r - 1
	if (r+m*h-1)%h != 0 {
		return 2
	}
	if m%36 == 0 && r%12 == 3 {
		rg := (r / g) % 12
		if rg == 5 || rg == 7 {
			return 3
		}
	}
	return 0
}

type witRes struct {
	ok, sq, odd bool
	t, Q    uint64
}

// check a witness M = g * prod(Ps) for r mod m. gps: primes of g; Ps: extra primes (coprime to m).
func checkWitness(r, m uint64, gps, Ps []uint64) witRes {
	var res witRes
	all := append(append([]uint64{}, gps...), Ps...)
	M := uint64(1)
	for _, p := range all {
		if p == 2 {
			return res
		}
		hi, lo := bits.Mul64(M, p)
		if hi != 0 || lo > 1<<61 {
			return res
		}
		M = lo
	}
	if M == 1 || M == 3 {
		return res
	}
	// distinct primes
	seen := map[uint64]bool{}
	for _, p := range all {
		if seen[p] {
			return res
		}
		seen[p] = true
	}
	// (M, psi(M)) = 1
	for _, p := range all {
		if gcd(M, p+1) != 1 {
			return res
		}
	}
	g := gcd(r, m)
	if g == 0 {
		g = m
	}
	if gcd(M, m) != g {
		return res
	}
	lam := lamPlus(all)
	mg := m / g
	Q := lcm(lam, mg)
	if Q > 1<<61 {
		return res
	}
	// t1 = -M^{-1} mod lam
	Mi, ok := modinv(M%lam, lam)
	if !ok {
		return res
	}
	t1 := (lam - Mi%lam) % lam
	// t2 = (r/g) (M/g)^{-1} mod mg
	t2 := uint64(0)
	if mg > 1 {
		inv, ok2 := modinv((M/g)%mg, mg)
		if !ok2 {
			return res
		}
		t2 = mulmod((r/g)%mg, inv, mg)
	}
	// CRT
	d := gcd(lam, mg)
	if t1%d != t2%d {
		return res
	}
	// t = t1 + lam * k, k = (t2 - t1)/d * (lam/d)^{-1} mod (mg/d)
	t := t1
	if mg/d > 1 {
		md := mg / d
		diff := (t2 + mg - t1%mg) % mg / d % md
		inv, ok3 := modinv((lam/d)%md, md)
		if !ok3 {
			return res
		}
		k := mulmod(diff, inv, md)
		hi, lo := bits.Mul64(lam, k)
		if hi != 0 {
			return res
		}
		t = (t1 + lo) % Q
	}
	if gcd(t, Q) != 1 && Q > 1 {
		return res
	}
	res.ok = true
	res.t, res.Q = t, Q
	sq, odd := true, true
	// factorisation of Q from those of m/g and of the p+1 (all small)
	qf := factorize(mg)
	for _, p := range all {
		for l, e := range factorize(p + 1) {
			if e > qf[l] {
				qf[l] = e
			}
		}
	}
	chk := uint64(1)
	for l, e := range qf {
		for i := 0; i < e; i++ {
			chk *= l
		}
	}
	if chk != Q {
		panic("Q factorisation mismatch")
	}
	for l, e := range qf {
		pe := uint64(1)
		for i := 0; i < e; i++ {
			pe *= l
		}
		if l == 2 {
			if e >= 3 && t%8 != 1 {
				sq = false
			}
			if e == 2 && t%4 != 1 {
				sq = false
			}
			if t%pe != 1 {
				odd = false
			}
			continue
		}
		// Legendre symbol via Euler
		if powmod(t%l, (l-1)/2, l) != 1 {
			sq = false
		}
		u := (l - 1)
		for u%2 == 0 {
			u /= 2
		}
		ex := u
		for i := 1; i < e; i++ {
			ex *= l
		}
		if powmod(t%pe, ex, pe) != 1 {
			odd = false
		}
	}
	res.sq, res.odd = sq, odd
	return res
}

func main() {
	lcFile := flag.String("lc", "lc1e11.txt", "list of Lucas-Carmichael numbers with factors")
	Mmax := flag.Uint64("Mmax", 300, "max modulus")
	Mmin := flag.Uint64("Mmin", 2, "min modulus (classification only; the necessity check always uses 2..Mmax)")
	B := flag.Uint64("B", 200, "candidate primes bound for witnesses")
	K := flag.Int("k", 3, "max number of extra primes")
	B2 := flag.Uint64("B2", 0, "second-pass candidate bound for odd-order witnesses (0: none)")
	out := flag.String("out", ".", "output dir")
	threads := flag.Int("threads", 8, "threads")
	flag.Parse()
	initSpf(1 << 22)

	// read LC list
	f, err := os.Open(*lcFile)
	if err != nil {
		panic(err)
	}
	var lcs []uint64
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		fs := strings.Fields(sc.Text())
		if len(fs) == 0 {
			continue
		}
		n, _ := strconv.ParseUint(fs[0], 10, 64)
		lcs = append(lcs, n)
	}
	f.Close()
	fmt.Printf("LC numbers read: %d, largest %d\n", len(lcs), lcs[len(lcs)-1])

	// (1) necessity check and Carmichael-compatibility control
	viol := 0
	carViol := 0
	carViolExamples := []string{}
	for _, n := range lcs {
		for m := uint64(2); m <= *Mmax; m++ {
			if c := lcCompat(n%m, m); c != 0 {
				viol++
				if viol <= 10 {
					fmt.Printf("NECESSITY VIOLATION: n=%d m=%d r=%d cond C%d\n", n, m, n%m, c)
				}
			}
			if c := carCompat(n%m, m); c != 0 {
				carViol++
				if len(carViolExamples) < 5 {
					carViolExamples = append(carViolExamples, fmt.Sprintf("n=%d in %d mod %d (Carmichael cond %d)", n, n%m, m, c))
				}
			}
		}
	}
	fmt.Printf("necessity check: %d LC numbers x %d moduli = %d pairs; LC-incompatible pairs: %d\n",
		len(lcs), *Mmax-1, uint64(len(lcs))*(*Mmax-1), viol)
	fmt.Printf("control (must fail): pairs in Carmichael-incompatible classes: %d; e.g. %v\n", carViol, carViolExamples)

	// candidate primes
	var cand []uint64
	for p := uint64(3); p <= *B; p += 2 {
		if isSquarefree(p) && len(primeFactors(p)) == 1 {
			cand = append(cand, p)
		}
	}

	type rowT struct {
		m      uint64
		counts [10]int
		lines  []string
	}
	// categories
	const (
		cIncC1 = iota
		cIncC2
		cIncC3
		cReduced
		cHasLC
		cOddWit
		cSqWit
		cNone
		cIncWithLC   // must be 0
		cIncWithWit  // must be 0
	)
	names := []string{"incompatible(C1)", "incompatible(C2)", "incompatible(C3)", "reduced", "contains LC<=N",
		"odd-order witness", "square witness only", "none found", "INCOMPATIBLE WITH LC (must be 0)",
		"INCOMPATIBLE WITH WITNESS (must be 0)"}

	rows := make([]rowT, *Mmax+1)
	var next uint64 = *Mmin - 1
	var wg sync.WaitGroup
	for th := 0; th < *threads; th++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				m := atomic.AddUint64(&next, 1)
				if m > *Mmax {
					return
				}
				row := rowT{m: m}
				has := make([]bool, m)
				for _, n := range lcs {
					has[n%m] = true
				}
				var mc, mc2 []uint64
				for _, p := range cand {
					if m%p != 0 {
						mc = append(mc, p)
					}
				}
				for p := uint64(3); p <= *B2; p += 2 {
					if m%p != 0 && len(primeFactors(p)) == 1 && isSquarefree(p) {
						mc2 = append(mc2, p)
					}
				}
				for r := uint64(0); r < m; r++ {
					c := lcCompat(r, m)
					g := gcd(r, m)
					if g == 0 {
						g = m
					}
					var gps []uint64
					if c != 1 {
						gps = primeFactors(g)
					}
					// witness search
					findWit := func(wantOdd bool, mc []uint64) ([]uint64, witRes, bool) {
						var best []uint64
						var bres witRes
						found := false
						var rec func(start, depth int, cur []uint64) bool
						rec = func(start, depth int, cur []uint64) bool {
							if depth == 0 {
								w := checkWitness(r, m, gps, cur)
								if w.ok && ((wantOdd && w.odd) || (!wantOdd && w.sq)) {
									best = append([]uint64{}, cur...)
									bres = w
									found = true
									return true
								}
								return false
							}
							for i := start; i < len(mc); i++ {
								if rec(i+1, depth-1, append(cur, mc[i])) {
									return true
								}
							}
							return false
						}
						for k := 0; k <= *K && !found; k++ {
							rec(0, k, nil)
						}
						return best, bres, found
					}
					if c != 0 {
						row.counts[c-1]++
						if has[r] {
							row.counts[cIncWithLC]++
							row.lines = append(row.lines, fmt.Sprintf("ERROR incompatible %d mod %d contains LC", r, m))
						}
						if c != 1 {
							if P, w, ok := findWit(false, mc); ok {
								row.counts[cIncWithWit]++
								row.lines = append(row.lines, fmt.Sprintf("ERROR incompatible %d mod %d witness %v t=%d Q=%d", r, m, P, w.t, w.Q))
							}
						}
						continue
					}
					if g == 1 {
						row.counts[cReduced]++
						continue
					}
					if has[r] {
						row.counts[cHasLC]++
						continue
					}
					if P, w, ok := findWit(true, mc); ok {
						row.counts[cOddWit]++
						row.lines = append(row.lines, fmt.Sprintf("W %d %d odd g=%v P=%v t=%d Q=%d", r, m, gps, P, w.t, w.Q))
						continue
					}
					if *B2 > 0 {
						if P, w, ok := findWit(true, mc2); ok {
							row.counts[cOddWit]++
							row.lines = append(row.lines, fmt.Sprintf("W %d %d odd g=%v P=%v t=%d Q=%d", r, m, gps, P, w.t, w.Q))
							continue
						}
					}
					if P, w, ok := findWit(false, mc); ok {
						row.counts[cSqWit]++
						row.lines = append(row.lines, fmt.Sprintf("W %d %d square g=%v P=%v t=%d Q=%d", r, m, gps, P, w.t, w.Q))
						continue
					}
					row.counts[cNone]++
					row.lines = append(row.lines, fmt.Sprintf("NONE %d mod %d g=%v", r, m, gps))
				}
				rows[m] = row
			}
		}()
	}
	wg.Wait()
	var tot [10]int
	wf, _ := os.Create(*out + "/witnesses.txt")
	ww := bufio.NewWriter(wf)
	for m := *Mmin; m <= *Mmax; m++ {
		for i := range tot {
			tot[i] += rows[m].counts[i]
		}
		for _, l := range rows[m].lines {
			ww.WriteString(l + "\n")
		}
	}
	ww.Flush()
	wf.Close()
	all := 0
	for _, v := range tot[:8] {
		all += v
	}
	fmt.Printf("progressions r mod m, 0 <= r < m, %d <= m <= %d: %d\n", *Mmin, *Mmax, all)
	for i, nm := range names {
		fmt.Printf("  %-40s %d\n", nm, tot[i])
	}
	// per-m summary for small m
	sf, _ := os.Create(*out + "/per_m.txt")
	sw := bufio.NewWriter(sf)
	for m := *Mmin; m <= *Mmax; m++ {
		fmt.Fprintf(sw, "%d", m)
		for _, v := range rows[m].counts {
			fmt.Fprintf(sw, " %d", v)
		}
		fmt.Fprintln(sw)
	}
	sw.Flush()
	sf.Close()
}
