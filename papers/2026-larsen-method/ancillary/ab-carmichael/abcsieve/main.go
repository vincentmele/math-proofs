// abcsieve: enumerate the (a, b)-Carmichael numbers n <= N that are prime to b, for a in {1, -1} and odd b
// An (a, b)-Carmichael number is a squarefree composite n > 1, n != b, with p - a | n - b for every
// prime p | n.
//
// Facts used (each with its proof):
//   - n is odd (b odd: an even n would have an odd prime p with the even p - a dividing the odd n - b).
//   - For a prime p | n write n = p j. Then p - a | n - b  <=>  j ≡ ab (mod p - a)  (as p ≡ a mod p - a, a^2 = 1).
//   - If n is composite and prime to b, then j != ab, so j >= p - 1 - |b| and p <= sqrt(N) + |b| + 1. So every
//     prime factor of every listed n is at most B := isqrt(N) + |b| + 2.
//
// Method: segmented over odd n. For each pair and each odd prime p <= B with p ∤ b, the "good" multiples of p are
// n ≡ p*j0 (mod p(p-a)), j0 = ab mod (p-a); for each good multiple with p^2 ∤ n and n != p, prod[n] *= p. Then n
// is listed iff prod[n] == n (n is then a product of distinct good primes, i.e. squarefree, every prime factor
// good, and composite since n != p), and n != b.
//
// Output: for each pair a file ab_<a>_<b>.txt, one line per number: "n p1 p2 ... pk". Summary to stderr.
//
// Usage: abcsieve -N 10000000000 -pairs "1:1,-1:-1,1:-1" -threads 8 -out DIR
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

func primesUpTo(n int) []uint64 {
	s := make([]bool, n+1)
	var ps []uint64
	for i := 2; i <= n; i++ {
		if !s[i] {
			ps = append(ps, uint64(i))
			for j := i * i; j <= n; j += i {
				s[j] = true
			}
		}
	}
	return ps
}

type pair struct {
	a, b int64
}

type pprime struct {
	p    uint64
	step uint64 // p*(p-a)
	n0   uint64 // p*j0, the least good multiple (j0 in [0, p-a))
}

func isqrt(n uint64) uint64 {
	s := uint64(math.Sqrt(float64(n)))
	for (s+1)*(s+1) <= n {
		s++
	}
	for s*s > n {
		s--
	}
	return s
}

func absI(x int64) int64 {
	if x < 0 {
		return -x
	}
	return x
}

func main() {
	N := flag.Uint64("N", 1000000000, "upper bound")
	pairsF := flag.String("pairs", "1:1", "comma-separated a:b pairs")
	threads := flag.Int("threads", 8, "threads")
	segOdd := flag.Uint64("seg", 1<<20, "odd numbers per segment")
	outDir := flag.String("out", ".", "output directory")
	flag.Parse()

	var pairs []pair
	for _, s := range strings.Split(*pairsF, ",") {
		f := strings.Split(strings.TrimSpace(s), ":")
		a, _ := strconv.ParseInt(f[0], 10, 64)
		b, _ := strconv.ParseInt(f[1], 10, 64)
		if (a != 1 && a != -1) || b%2 == 0 {
			fmt.Fprintf(os.Stderr, "bad pair %s\n", s)
			os.Exit(2)
		}
		pairs = append(pairs, pair{a, b})
	}
	var maxB int64
	for _, pr := range pairs {
		if absI(pr.b) > maxB {
			maxB = absI(pr.b)
		}
	}
	sq := isqrt(*N)
	all := primesUpTo(int(sq) + int(maxB) + 3)

	// per pair: its primes
	pp := make([][]pprime, len(pairs))
	for k, pr := range pairs {
		B := sq + uint64(absI(pr.b)) + 2
		for _, p := range all {
			if p == 2 || p > B {
				continue
			}
			if pr.b%int64(p) == 0 {
				continue
			}
			D := int64(p) - pr.a // even, >= 2
			j0 := ((pr.a*pr.b)%D + D) % D
			pp[k] = append(pp[k], pprime{p: p, step: p * uint64(D), n0: p * uint64(j0)})
		}
	}

	S := *segOdd
	totalOdd := (*N + 1) / 2 // odd numbers 1..N
	nseg := (totalOdd + S - 1) / S

	found := make([][]uint64, len(pairs))
	var mu sync.Mutex
	var next int64 = -1
	var wg sync.WaitGroup
	start := time.Now()
	var done int64
	for t := 0; t < *threads; t++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			prod := make([]uint64, S)
			loc := make([][]uint64, len(pairs))
			for {
				s := uint64(atomic.AddInt64(&next, 1))
				if s >= nseg {
					break
				}
				base := s * S
				lo := 2*base + 1
				cnt := S
				if base+cnt > totalOdd {
					cnt = totalOdd - base
				}
				hi := lo + 2*(cnt-1)
				for k, pr := range pairs {
					for i := uint64(0); i < cnt; i++ {
						prod[i] = 1
					}
					for _, q := range pp[k] {
						p := q.p
						if p*3 > hi { // n = p j with j >= 3 odd
							break
						}
						f := q.n0
						if f < lo {
							f += (lo - f + q.step - 1) / q.step * q.step
						}
						for n := f; n <= hi; n += q.step {
							j := n / p
							if j <= 1 || j%p == 0 {
								continue
							}
							prod[(n-lo)/2] *= p
						}
					}
					for i := uint64(0); i < cnt; i++ {
						n := lo + 2*i
						if prod[i] == n && n > 1 && int64(n) != pr.b {
							loc[k] = append(loc[k], n)
						}
					}
				}
				if d := atomic.AddInt64(&done, 1); d%2000 == 0 {
					el := time.Since(start).Seconds()
					fmt.Fprintf(os.Stderr, "progress %d/%d segments, %.0fs, eta %.0fs\n", d, nseg, el,
						el/float64(d)*float64(int64(nseg)-d))
				}
			}
			mu.Lock()
			for k := range pairs {
				found[k] = append(found[k], loc[k]...)
			}
			mu.Unlock()
		}()
	}
	wg.Wait()
	fmt.Fprintf(os.Stderr, "N=%d pairs=%d wall %.1fs\n", *N, len(pairs), time.Since(start).Seconds())
	for k, pr := range pairs {
		ns := found[k]
		sort.Slice(ns, func(i, j int) bool { return ns[i] < ns[j] })
		fn := fmt.Sprintf("%s/ab_%d_%d.txt", *outDir, pr.a, pr.b)
		fh, err := os.Create(fn)
		if err != nil {
			panic(err)
		}
		w := bufio.NewWriter(fh)
		for _, n := range ns {
			// factor by trial division over this pair's primes (all prime factors are among them)
			fmt.Fprintf(w, "%d", n)
			r := n
			for _, q := range pp[k] {
				if r == 1 {
					break
				}
				if r%q.p == 0 {
					fmt.Fprintf(w, " %d", q.p)
					r /= q.p
				}
			}
			if r != 1 {
				panic(fmt.Sprintf("factorisation failed for %d", n))
			}
			fmt.Fprintln(w)
		}
		w.Flush()
		fh.Close()
		fmt.Fprintf(os.Stderr, "pair (%d,%d): %d numbers\n", pr.a, pr.b, len(ns))
	}
}
