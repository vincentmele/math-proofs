// lcsieve: enumerate the Lucas–Carmichael numbers n <= N (squarefree composite n with p+1 | n+1 for every
// prime p | n).
//
// Method: segmented sieve over odd n (every Lucas–Carmichael number is odd: an odd prime p | n gives an even
// p+1 dividing n+1). For each odd prime p <= sqrt(N) and each odd multiple n of p in the segment, n is marked bad
// if p^2 | n or (n+1) mod (p+1) != 0; the residue (n+1) mod (p+1) is updated incrementally (step 2p changes it by
// 2p = -2 mod p+1). The product of the small primes found is kept; at the end the cofactor R = n/prod is 1 or a
// prime > sqrt(N), and n is accepted if prod > 1 (n not prime), R == 1 or (n+1) mod (R+1) == 0.
//
// Output: one line per number, "n p1 p2 ... pk" (its prime factors, increasing), to stdout. Progress to stderr.
//
// Usage: lcsieve -N 100000000000 -threads 8 > lc.txt
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math"
	"os"
	"sort"
	"sync"
	"sync/atomic"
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

type result struct {
	seg  int
	rows []string
}

func main() {
	N := flag.Uint64("N", 1000000000, "upper bound")
	threads := flag.Int("threads", 8, "threads")
	segOdd := flag.Int("seg", 1<<20, "odd numbers per segment")
	flag.Parse()

	sq := uint64(math.Sqrt(float64(*N)))
	for (sq+1)*(sq+1) <= *N {
		sq++
	}
	for sq*sq > *N {
		sq--
	}
	ps := primesUpTo(int(sq))
	odd := ps[1:] // odd primes <= sqrt(N)

	S := uint64(*segOdd)
	// segment s covers odd n = 2*(s*S + i) + 1, i in [0, S)
	totalOdd := (*N + 1) / 2 // odd numbers 1,3,...,<=N
	nseg := int((totalOdd + S - 1) / S)

	var next int64 = -1
	results := make(chan result, 64)
	var wg sync.WaitGroup
	var done int64
	for t := 0; t < *threads; t++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			bad := make([]bool, S)
			prod := make([]uint64, S)
			for {
				s := int(atomic.AddInt64(&next, 1))
				if s >= nseg {
					return
				}
				base := uint64(s) * S // index of first odd number
				lo := 2*base + 1      // first odd n in segment
				cnt := S
				if base+cnt > totalOdd {
					cnt = totalOdd - base
				}
				hi := lo + 2*(cnt-1) // last odd n in segment
				for i := uint64(0); i < cnt; i++ {
					bad[i] = false
					prod[i] = 1
				}
				for _, p := range odd {
					if p > hi {
						break
					}
					// first odd multiple of p >= lo
					f := (lo + p - 1) / p * p
					if f%2 == 0 {
						f += p
					}
					if f > hi {
						continue
					}
					// squarefree: odd multiples of p^2
					pp := p * p
					if pp <= hi {
						g := (lo + pp - 1) / pp * pp
						if g%2 == 0 {
							g += pp
						}
						for ; g <= hi; g += 2 * pp {
							bad[(g-lo)/2] = true
						}
					}
					m := p + 1
					res := (f + 1) % m // (n+1) mod (p+1)
					step := 2 * p % m  // = p-1
					for n := f; n <= hi; n += 2 * p {
						idx := (n - lo) / 2
						if res != 0 {
							bad[idx] = true
						}
						prod[idx] *= p
						// res += 2p mod m
						res += step
						if res >= m {
							res -= m
						}
					}
				}
				var rows []string
				for i := uint64(0); i < cnt; i++ {
					if bad[i] || prod[i] == 1 {
						continue
					}
					n := lo + 2*i
					if n == 1 {
						continue
					}
					R := n / prod[i]
					if R == n {
						continue
					}
					if R > 1 && (n+1)%(R+1) != 0 {
						continue
					}
					// n composite: prod > 1 and (R > 1 or prod has >= 2 primes); prod is a product of distinct
					// primes; if R == 1 and prod is a single prime then n = p is prime, handled by R==n? no: R = 1.
					// factor prod by the small primes to list factors and to exclude n prime.
					var fs []uint64
					x := prod[i]
					for _, p := range odd {
						if p*p > x {
							break
						}
						if x%p == 0 {
							fs = append(fs, p)
							x /= p
						}
					}
					if x > 1 {
						fs = append(fs, x)
					}
					if R > 1 {
						fs = append(fs, R)
					}
					if len(fs) < 2 {
						continue
					}
					sort.Slice(fs, func(a, b int) bool { return fs[a] < fs[b] })
					row := fmt.Sprintf("%d", n)
					for _, q := range fs {
						row += fmt.Sprintf(" %d", q)
					}
					rows = append(rows, row)
				}
				results <- result{s, rows}
				d := atomic.AddInt64(&done, 1)
				if d%200 == 0 {
					fmt.Fprintf(os.Stderr, "segments %d/%d\n", d, nseg)
				}
			}
		}()
	}
	go func() { wg.Wait(); close(results) }()
	pending := map[int][]string{}
	w := bufio.NewWriterSize(os.Stdout, 1<<20)
	nextOut := 0
	total := 0
	for r := range results {
		pending[r.seg] = r.rows
		for {
			rows, ok := pending[nextOut]
			if !ok {
				break
			}
			for _, row := range rows {
				w.WriteString(row)
				w.WriteByte('\n')
				total++
			}
			delete(pending, nextOut)
			nextOut++
		}
	}
	w.Flush()
	fmt.Fprintf(os.Stderr, "N=%d: %d Lucas-Carmichael numbers\n", *N, total)
}
