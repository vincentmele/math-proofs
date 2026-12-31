// compat: the (a, b)-compatibility of Definition 1.16 of the paper, checked against the lists of abcsieve, and a census of the
// compatible progressions with witnesses.
//
// Compatibility of r mod m (a = ±1, b odd), g := (r, m), (0, m) := m, λ := λ_a(g) = lcm{p - a : p | g}, λ_a(1) = 2:
//   (C1) g odd, squarefree, (g, b) = 1, (g, λ) = 1, (b, λ) = 1;
//   (C2) (λ, m) | r - b;
//   (C3) N4 := [4 | m and r ≢ b (mod 4)], N3 := [3 | b, or 3 | m and r ≢ b (mod 3)], m' := m/g, r' := r/g:
//        a = -1: N4 ⇒ r' ≡ 1 (mod 4);  N3 and 3 | m' ⇒ r' ≡ 1 (mod 3);
//        a = +1: N4 and N3 and 3 | m' ⇒ r' ≡ ±1 (mod 12).
//
// Witness (Definition 9.26 of the paper): M = g P, P a product of distinct primes prime to m b, with
//   (W1) M odd squarefree, (M, b) = 1, (M, λ_a(M)) = 1, (b, λ_a(M)) = 1, bM ∉ E;
//   (W2) (M, m) = g;
//   (W3) t ≡ b M^{-1} (mod λ_a(M)), t ≡ r'(M/g)^{-1} (mod m') solvable, t a square (resp. of odd order) mod
//        Q = lcm(λ_a(M), m').
//
// Modes:
//   -mode nec    : for every listed n of every pair and every 2 <= m <= Mmax, the class n mod m must be compatible.
//                  Also the must-fail controls (variants V2, V3, V4 below) and the C3 statistics.
//   -mode census : every class r mod m, 1 <= m <= Mmax: category; for compatible classes with no listed number a
//                  witness search (odd order first, then square); writes witnesses to -wout. With -ctl, the same
//                  search is also run on every class excluded by C2 or C3 only (control: must find nothing).
package main

import (
	"bufio"
	"flag"
	"fmt"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
)

func gcd(x, y uint64) uint64 {
	for y != 0 {
		x, y = y, x%y
	}
	return x
}
func absI(x int64) uint64 {
	if x < 0 {
		return uint64(-x)
	}
	return uint64(x)
}
func modI(x int64, m uint64) uint64 { // x mod m in [0, m)
	r := x % int64(m)
	if r < 0 {
		r += int64(m)
	}
	return uint64(r)
}

// factor small n: map prime -> exponent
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

func primesOf(n uint64) []uint64 {
	var ps []uint64
	for p := range factor(n) {
		ps = append(ps, p)
	}
	sort.Slice(ps, func(i, j int) bool { return ps[i] < ps[j] })
	return ps
}

func squarefree(n uint64) bool {
	for _, e := range factor(n) {
		if e > 1 {
			return false
		}
	}
	return true
}

// lambdaA as a factorisation (prime -> exponent), for squarefree odd g given by its primes
func lambdaFac(a int64, ps []uint64) map[uint64]int {
	L := map[uint64]int{}
	if len(ps) == 0 {
		L[2] = 1
		return L
	}
	for _, p := range ps {
		for q, e := range factor(uint64(int64(p) - a)) {
			if e > L[q] {
				L[q] = e
			}
		}
	}
	return L
}

func facVal(f map[uint64]int) uint64 {
	v := uint64(1)
	for q, e := range f {
		for i := 0; i < e; i++ {
			v *= q
		}
	}
	return v
}

// reason codes
const (
	OK = iota
	C1
	C2
	C3
)

type Compat struct {
	a, b int64
}

// variant: 0 = the conditions C1-C3 of Definition 1.16; 2 = C3 flipped (too strong, must fail); 3 = b replaced by a in C1-C3
// (the Carmichael / LC compatibility, must fail for b != a); 4 = C1 without (b, λ) = 1 (weaker; for statistics)
func compat(a, b int64, r, m uint64, variant int) int {
	if variant == 3 {
		b = a
	}
	g := gcd(r, m)
	if g == 0 {
		g = m
	}
	if g%2 == 0 || !squarefree(g) || gcd(g, absI(b)) != 1 {
		return C1
	}
	ps := primesOf(g)
	if g == 1 {
		ps = nil
	}
	Lf := lambdaFac(a, ps)
	L := facVal(Lf)
	if gcd(g, L) != 1 {
		return C1
	}
	if variant != 4 && gcd(absI(b), L) != 1 {
		return C1
	}
	h := gcd(L, m)
	if modI(int64(r)-b, h) != 0 {
		return C2
	}
	N4 := m%4 == 0 && modI(int64(r)-b, 4) != 0
	N3 := b%3 == 0 || (m%3 == 0 && modI(int64(r)-b, 3) != 0)
	mg := m / g
	rg := r / g
	if a == -1 {
		if variant == 2 {
			if N4 && rg%4 != 3 {
				return C3
			}
			if N3 && mg%3 == 0 && rg%3 != 2 {
				return C3
			}
		} else {
			if N4 && rg%4 != 1 {
				return C3
			}
			if N3 && mg%3 == 0 && rg%3 != 1 {
				return C3
			}
		}
	} else {
		if N4 && N3 && mg%3 == 0 {
			x := rg % 12
			if variant == 2 {
				if x != 5 && x != 7 {
					return C3
				}
			} else if x != 1 && x != 11 {
				return C3
			}
		}
	}
	return OK
}

type pairT struct{ a, b int64 }

func loadList(dir string, a, b int64) []uint64 {
	fh, err := os.Open(fmt.Sprintf("%s/ab_%d_%d.txt", dir, a, b))
	if err != nil {
		panic(err)
	}
	defer fh.Close()
	var ns []uint64
	sc := bufio.NewScanner(fh)
	for sc.Scan() {
		f := strings.Fields(sc.Text())
		if len(f) == 0 {
			continue
		}
		n, _ := strconv.ParseUint(f[0], 10, 64)
		ns = append(ns, n)
	}
	return ns
}

// ---------- witnesses ----------

func powmod(x, e, m uint64) uint64 {
	r := uint64(1) % m
	x %= m
	for e > 0 {
		if e&1 == 1 {
			r = mulmod(r, x, m)
		}
		x = mulmod(x, x, m)
		e >>= 1
	}
	return r
}
func mulmod(x, y, m uint64) uint64 {
	// moduli here are < 2^32
	return x * y % m
}
func inv(x, m uint64) (uint64, bool) {
	// extended Euclid
	if m == 1 {
		return 0, true
	}
	a0, b0 := int64(x%m), int64(m)
	x0, x1 := int64(1), int64(0)
	for b0 != 0 {
		q := a0 / b0
		a0, b0 = b0, a0-q*b0
		x0, x1 = x1, x0-q*x1
	}
	if a0 != 1 {
		return 0, false
	}
	if x0 < 0 {
		x0 += int64(m)
	}
	return uint64(x0), true
}
func legendre(x, p uint64) int {
	v := powmod(x%p, (p-1)/2, p)
	if v == 1 {
		return 1
	}
	if v == 0 {
		return 0
	}
	return -1
}

// isE: bM in E, for M squarefree prime to b
func inE(b int64, M uint64) bool {
	if b > 0 {
		return false
	}
	// sqf(|b|) * M in {1, 3}
	s := uint64(1)
	for q, e := range factor(absI(b)) {
		if e%2 == 1 {
			s *= q
		}
	}
	s *= M
	return s == 1 || s == 3
}

// witness test. gp: primes of g; P: extra primes. Returns (valid, square, oddorder).
func witness(a, b int64, r, m uint64, gp []uint64, P []uint64) (bool, bool, bool) {
	g := uint64(1)
	for _, p := range gp {
		g *= p
	}
	M := g
	for _, p := range P {
		if m%p == 0 || absI(b)%p == 0 || p == 2 {
			return false, false, false
		}
		M *= p
	}
	all := append(append([]uint64{}, gp...), P...)
	Lf := lambdaFac(a, all)
	for _, p := range all {
		if Lf[p] > 0 {
			return false, false, false
		}
	}
	for q := range Lf {
		if absI(b)%q == 0 {
			return false, false, false
		}
	}
	if inE(b, M) {
		return false, false, false
	}
	mg := m / g
	rg := r / g
	mgf := factor(mg)
	if mg == 1 {
		mgf = map[uint64]int{}
	}
	Mg := M / g
	sq, odd := true, true
	primes := map[uint64]bool{}
	for q := range Lf {
		primes[q] = true
	}
	for q := range mgf {
		primes[q] = true
	}
	for q := range primes {
		eL, eM := Lf[q], mgf[q]
		var tL, tM, modL, modM uint64
		if eL > 0 {
			modL = 1
			for i := 0; i < eL; i++ {
				modL *= q
			}
			iv, ok := inv(M%modL, modL)
			if !ok {
				return false, false, false
			}
			tL = modI(b, modL) * iv % modL
		}
		if eM > 0 {
			modM = 1
			for i := 0; i < eM; i++ {
				modM *= q
			}
			iv, ok := inv(Mg%modM, modM)
			if !ok {
				return false, false, false
			}
			tM = (rg % modM) * iv % modM
		}
		var t, mod uint64
		if eL >= eM {
			t, mod = tL, modL
			if eM > 0 && t%modM != tM {
				return false, false, false
			}
		} else {
			t, mod = tM, modM
			if eL > 0 && t%modL != tL {
				return false, false, false
			}
		}
		e := eL
		if eM > e {
			e = eM
		}
		if gcd(t, q) != 1 {
			return false, false, false
		}
		if q == 2 {
			if e >= 3 && t%8 != 1 {
				sq = false
			}
			if e == 2 && t%4 != 1 {
				sq = false
			}
			if t%mod != 1%mod {
				odd = false
			}
		} else {
			if legendre(t, q) != 1 {
				sq = false
			}
			phi := mod / q * (q - 1)
			for phi%2 == 0 {
				phi /= 2
			}
			if powmod(t, phi, mod) != 1 {
				odd = false
			}
		}
	}
	return true, sq, odd
}

func main() {
	mode := flag.String("mode", "nec", "nec|census")
	dir := flag.String("lists", ".", "directory of ab_<a>_<b>.txt")
	pairsF := flag.String("pairs", "1:1", "pairs a:b")
	Mmax := flag.Uint64("Mmax", 200, "largest modulus")
	B1 := flag.Uint64("B1", 3000, "pool bound for one prime")
	B2 := flag.Uint64("B2", 400, "pool bound for two primes")
	B3 := flag.Uint64("B3", 100, "pool bound for three primes")
	wout := flag.String("wout", "", "witness output file")
	ctl := flag.Bool("ctl", false, "census: also search witnesses in the C2/C3-excluded classes (control)")
	threads := flag.Int("threads", 8, "threads")
	flag.Parse()

	var pairs []pairT
	for _, s := range strings.Split(*pairsF, ",") {
		f := strings.Split(strings.TrimSpace(s), ":")
		a, _ := strconv.ParseInt(f[0], 10, 64)
		b, _ := strconv.ParseInt(f[1], 10, 64)
		pairs = append(pairs, pairT{a, b})
	}

	switch *mode {
	case "nec":
		fmt.Printf("# necessity: every listed n, every 2 <= m <= %d\n", *Mmax)
		fmt.Printf("# a b numbers pairs(n,m) exc_note exc_V2_flipped exc_V3_b=a exc_V4\n")
		var tot [4]uint64
		var totPairs uint64
		for _, pr := range pairs {
			ns := loadList(*dir, pr.a, pr.b)
			var exc [5]uint64
			var cnt uint64
			var mu sync.Mutex
			var wg sync.WaitGroup
			ch := make(chan uint64, 64)
			for t := 0; t < *threads; t++ {
				wg.Add(1)
				go func() {
					defer wg.Done()
					var e [5]uint64
					var c uint64
					for n := range ch {
						for m := uint64(2); m <= *Mmax; m++ {
							r := n % m
							c++
							for _, v := range []int{0, 2, 3, 4} {
								if compat(pr.a, pr.b, r, m, v) != OK {
									e[v]++
									if v == 0 {
										fmt.Fprintf(os.Stderr, "EXCEPTION a=%d b=%d n=%d m=%d\n", pr.a, pr.b, n, m)
									}
								}
							}
						}
					}
					mu.Lock()
					for i := range e {
						exc[i] += e[i]
					}
					cnt += c
					mu.Unlock()
				}()
			}
			for _, n := range ns {
				ch <- n
			}
			close(ch)
			wg.Wait()
			fmt.Printf("%d %d %d %d %d %d %d %d\n", pr.a, pr.b, len(ns), cnt, exc[0], exc[2], exc[3], exc[4])
			tot[0] += exc[0]
			tot[1] += exc[2]
			tot[2] += exc[3]
			tot[3] += exc[4]
			totPairs += cnt
		}
		fmt.Printf("TOTAL pairs(n,m)=%d exc_note=%d exc_V2=%d exc_V3=%d exc_V4=%d\n", totPairs, tot[0], tot[1],
			tot[2], tot[3])
	case "census":
		var wf *bufio.Writer
		if *wout != "" {
			fh, err := os.Create(*wout)
			if err != nil {
				panic(err)
			}
			defer fh.Close()
			wf = bufio.NewWriter(fh)
			defer wf.Flush()
		}
		// prime pool
		var pool []uint64
		{
			s := make([]bool, *B1+1)
			for i := uint64(2); i <= *B1; i++ {
				if !s[i] {
					if i > 3 {
						pool = append(pool, i)
					}
					for j := i * i; j <= *B1; j += i {
						s[j] = true
					}
				}
			}
		}
		fmt.Printf("# census, 1 <= m <= %d; pools: 1 prime <= %d, 2 primes <= %d, 3 primes <= %d (primes >= 5)\n",
			*Mmax, *B1, *B2, *B3)
		fmt.Printf("# a b classes incC1 incC2 incC3 inc_with_number compat compat_number odd_witness sq_witness uncovered ctl_searched ctl_found\n")
		for _, pr := range pairs {
			ns := loadList(*dir, pr.a, pr.b)
			type job struct{ m uint64 }
			type res struct {
				cat                                    [12]uint64
				lines                                  []string
				unc                                    []string
			}
			jobs := make(chan uint64, 64)
			results := make(chan res, 64)
			var wg sync.WaitGroup
			for t := 0; t < *threads; t++ {
				wg.Add(1)
				go func() {
					defer wg.Done()
					for m := range jobs {
						var R res
						has := make([]bool, m)
						for _, n := range ns {
							has[n%m] = true
						}
						for r := uint64(0); r < m; r++ {
							R.cat[0]++
							c := compat(pr.a, pr.b, r, m, 0)
							if c != OK {
								R.cat[c]++
								if has[r] {
									R.cat[4]++
									R.unc = append(R.unc, fmt.Sprintf("INCOMPAT-WITH-NUMBER %d %d r=%d m=%d", pr.a, pr.b, r, m))
								}
							}
							search := false
							if c == OK {
								R.cat[5]++
								if has[r] {
									R.cat[6]++
									continue
								}
								search = true
							} else if *ctl && (c == C2 || c == C3) {
								search = true
							}
							if !search {
								continue
							}
							g := gcd(r, m)
							if g == 0 {
								g = m
							}
							var gp []uint64
							if g > 1 {
								gp = primesOf(g)
							}
							// class pool: primes p with p ∤ mb, (p - a, b) = 1 and (p - a, m) | r - b (each is
							// necessary for p to divide a witness M = gP)
							var cp []uint64
							for _, p := range pool {
								if m%p == 0 || absI(pr.b)%p == 0 {
									continue
								}
								d := uint64(int64(p) - pr.a)
								if gcd(d, absI(pr.b)) != 1 {
									continue
								}
								if modI(int64(r)-pr.b, gcd(d, m)) != 0 {
									continue
								}
								cp = append(cp, p)
							}
							found := false
							var fP []uint64
							fodd := false
							tryP := func(P []uint64) bool {
								ok, sq, odd := witness(pr.a, pr.b, r, m, gp, P)
								if ok && (sq || odd) {
									found, fP, fodd = true, append([]uint64{}, P...), odd
									return true
								}
								return false
							}
							// odd-order or square witness, smallest first: P = 1 (only if g itself works), one,
							// two, three primes
							if !tryP(nil) {
								for _, p := range cp {
									if tryP([]uint64{p}) {
										break
									}
								}
							}
							if !found {
							out2:
								for i, p := range cp {
									if p > *B2 {
										break
									}
									for _, q := range cp[i+1:] {
										if q > *B2 {
											break
										}
										if tryP([]uint64{p, q}) {
											break out2
										}
									}
								}
							}
							if !found {
							out3:
								for i, p := range cp {
									if p > *B3 {
										break
									}
									for j := i + 1; j < len(cp) && cp[j] <= *B3; j++ {
										for k := j + 1; k < len(cp) && cp[k] <= *B3; k++ {
											if tryP([]uint64{p, cp[j], cp[k]}) {
												break out3
											}
										}
									}
								}
							}
							if c != OK {
								R.cat[10]++
								if found {
									R.cat[11]++
									R.unc = append(R.unc, fmt.Sprintf("CTL-WITNESS-IN-INCOMPAT %d %d r=%d m=%d P=%v", pr.a, pr.b, r, m, fP))
								}
								continue
							}
							if !found {
								R.cat[9]++
								R.unc = append(R.unc, fmt.Sprintf("UNCOVERED %d %d r=%d m=%d", pr.a, pr.b, r, m))
								continue
							}
							typ := "sq"
							if fodd {
								R.cat[7]++
								typ = "odd"
							} else {
								R.cat[8]++
							}
							ps := make([]string, len(fP))
							for i, p := range fP {
								ps[i] = strconv.FormatUint(p, 10)
							}
							R.lines = append(R.lines, fmt.Sprintf("%d %d %d %d %d %s [%s]", pr.a, pr.b, r, m, g, typ,
								strings.Join(ps, " ")))
						}
						results <- R
					}
				}()
			}
			go func() {
				for m := uint64(1); m <= *Mmax; m++ {
					jobs <- m
				}
				close(jobs)
			}()
			go func() { wg.Wait(); close(results) }()
			var tot [12]uint64
			for R := range results {
				for i := range tot {
					tot[i] += R.cat[i]
				}
				if wf != nil {
					for _, l := range R.lines {
						fmt.Fprintln(wf, l)
					}
				}
				for _, u := range R.unc {
					fmt.Fprintln(os.Stderr, u)
				}
			}
			fmt.Printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d\n", pr.a, pr.b, tot[0], tot[1], tot[2], tot[3],
				tot[4], tot[5], tot[6], tot[7], tot[8], tot[9], tot[10], tot[11])
		}
	}
}
