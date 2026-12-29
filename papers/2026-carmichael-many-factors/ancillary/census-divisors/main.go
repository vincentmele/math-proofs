// First counting program: primes among shifted divisors of L_z = lcm[1..z].
//
// For Y = 2^b and z = floor((ln Y)^B) it counts
//   Dall  = #{d | L_z : d <= Y}                      (unconditional count, GP (13) regime)
//   N     = #{p prime : sqrt(Y) < p <= Y, p-1 | L_z} (the supply of VS(B))
//   M     = sum over even d | L_z with sqrt(Y) < d+1 <= Y of S(d)/ln(d+1),
//           S(d) = 2*C2*prod_{l | d, l > 2} (l-1)/(l-2)  (Hardy-Littlewood local factors)
//   M0    = the same sum with S(d) replaced by 2 (no local factors; a model that should be off)
// and prints N/M, N/M0, log N / log Y, log Dall / log Y and the asymptotic 1 - 1/B.
//
// Mode "brute": for small Y, recount N by sieving all primes p <= Y and testing p-1 | L_z by
// division (independent code path).
package main

import (
	"flag"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"os"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"

)

const C2 = 0.66016181584686957392781211001455577843262336028473341331944941 // twin prime constant

func sieve(n int) []int {
	comp := make([]bool, n+1)
	var ps []int
	for i := 2; i <= n; i++ {
		if !comp[i] {
			ps = append(ps, i)
			for j := i * i; j <= n; j += i {
				comp[j] = true
			}
		}
	}
	return ps
}

func mulmod(a, b, m uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	_, r := bits.Div64(hi, lo, m) // requires hi < m, true since a, b < m
	return r
}

func powmod(a, e, m uint64) uint64 {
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

var smallPrimes = []uint64{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}

// isPrime: deterministic Miller-Rabin for n < 2^64 (bases of Jim Sinclair).
func isPrime(n uint64) bool {
	if n < 2 {
		return false
	}
	if n%2 == 0 {
		return n == 2
	}
	for _, p := range smallPrimes {
		if n == p {
			return true
		}
		if n%p == 0 {
			return false
		}
	}
	d := n - 1
	s := 0
	for d%2 == 0 {
		d /= 2
		s++
	}
	for _, a := range []uint64{2, 325, 9375, 28178, 450775, 9780504, 1795265022} {
		a %= n
		if a == 0 {
			continue
		}
		x := powmod(a, d, n)
		if x == 1 || x == n-1 {
			continue
		}
		comp := true
		for r := 1; r < s; r++ {
			x = mulmod(x, x, n)
			if x == n-1 {
				comp = false
				break
			}
		}
		if comp {
			return false
		}
	}
	return true
}

type pp struct {
	l    uint64 // prime
	maxe int    // max exponent with l^e <= z
	fac  float64
}

type task struct {
	i int
	d uint64
	s float64
}

type acc struct {
	dall, deven, n, checked, cnt int64
	m, m0                   float64
}

var corrupt bool // must-fail control: drop the prime 3 from L_z in the enumeration only

func run(Y uint64, z int, primes []int, threads int, sampleEvery int64) acc {
	var list []pp
	for _, p := range primes {
		if p > z {
			break
		}
		if corrupt && p == 3 {
			continue
		}
		e := 0
		v := 1
		for v*p <= z {
			v *= p
			e++
		}
		f := 1.0
		if p > 2 {
			f = float64(p-1) / float64(p-2)
		}
		list = append(list, pp{uint64(p), e, f})
	}
	// ascending order: the exponent choices of the smallest primes split the tree into tasks
	sort.Slice(list, func(a, b int) bool { return list[a].l < list[b].l })
	sqrtY := uint64(math.Sqrt(float64(Y)))
	for (sqrtY+1)*(sqrtY+1) <= Y {
		sqrtY++
	}
	for sqrtY*sqrtY > Y {
		sqrtY--
	}
	two := -1
	for i, q := range list {
		if q.l == 2 {
			two = i
		}
	}
	_ = two
	cut := 0
	for cut < len(list) && cut < 7 {
		cut++
	}
	tasks := make(chan task, 4096)
	var mu sync.Mutex
	var total acc
	var wg sync.WaitGroup

	var rec func(i int, d uint64, s float64, a *acc)
	rec = func(i int, d uint64, s float64, a *acc) {
		// ascending order: if the next prime cannot be multiplied in, no later one can
		if i == len(list) || d > Y/list[i].l {
			a.dall++
			if d%2 == 0 {
				p := d + 1
				if p > sqrtY && p <= Y {
					a.deven++
					lp := math.Log(float64(p))
					a.m += 2 * C2 * s / lp
					a.m0 += 2 / lp
					if isPrime(p) {
						a.n++
						// independent check of a sample of primes, ten times denser above 2^32 (128-bit products)
						a.cnt++; c := a.cnt
						if (p > 1<<32 && c%(sampleEvery/10+1) == 0) || c%sampleEvery == 0 {
							if !new(big.Int).SetUint64(p).ProbablyPrime(10) {
								fmt.Fprintf(os.Stderr, "MISMATCH prime %d\n", p)
								os.Exit(2)
							}
							a.checked++
						}
					} else {
						a.cnt++; c := a.cnt
						if c%sampleEvery == 0 {
							if new(big.Int).SetUint64(p).ProbablyPrime(10) {
								fmt.Fprintf(os.Stderr, "MISMATCH composite %d\n", p)
								os.Exit(2)
							}
							a.checked++
						}
					}
				}
			}
			return
		}
		q := list[i]
		rec(i+1, d, s, a)
		dd := d
		for e := 1; e <= q.maxe; e++ {
			if dd > Y/q.l {
				break
			}
			dd *= q.l
			rec(i+1, dd, s*q.fac, a)
		}
	}
	for w := 0; w < threads; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			var a acc
			for t := range tasks {
				rec(t.i, t.d, t.s, &a)
			}
			mu.Lock()
			total.dall += a.dall
			total.deven += a.deven
			total.n += a.n
			total.checked += a.checked
			total.m += a.m
			total.m0 += a.m0
			mu.Unlock()
		}()
	}
	var gen func(i int, d uint64, s float64)
	gen = func(i int, d uint64, s float64) {
		if i == cut {
			tasks <- task{i, d, s}
			return
		}
		q := list[i]
		gen(i+1, d, s)
		dd := d
		for e := 1; e <= q.maxe; e++ {
			if dd > Y/q.l {
				break
			}
			dd *= q.l
			gen(i+1, dd, s*q.fac)
		}
	}
	gen(0, 1, 1)
	close(tasks)
	wg.Wait()
	return total
}

// brute: count primes p in (sqrt Y, Y] with p-1 | lcm[1..z] by sieving p and dividing p-1.
func brute(Y uint64, z int, primes []int) int64 {
	comp := make([]bool, Y+1)
	for i := uint64(2); i*i <= Y; i++ {
		if !comp[i] {
			for j := i * i; j <= Y; j += i {
				comp[j] = true
			}
		}
	}
	var lim []uint64
	var pr []uint64
	for _, p := range primes {
		if p > z {
			break
		}
		v := uint64(1)
		for v*uint64(p) <= uint64(z) {
			v *= uint64(p)
		}
		pr = append(pr, uint64(p))
		lim = append(lim, v)
	}
	sq := uint64(math.Sqrt(float64(Y)))
	for sq*sq > Y {
		sq--
	}
	var n int64
	for p := sq + 1; p <= Y; p++ {
		if comp[p] || p < 3 {
			continue
		}
		m := p - 1
		ok := true
		for i, l := range pr {
			pw := uint64(1)
			for m%l == 0 {
				m /= l
				pw *= l
			}
			if pw > lim[i] {
				ok = false
				break
			}
			if m == 1 {
				break
			}
		}
		if ok && m == 1 {
			n++
		}
	}
	return n
}

func main() {
	mode := flag.String("mode", "census", "census | brute")
	bitsList := flag.String("bits", "16,20,24,28,32", "comma-separated log2 Y")
	bList := flag.String("B", "1.5,2,2.5", "comma-separated B (z = floor((ln Y)^B))")
	threads := flag.Int("threads", 8, "worker threads")
	sample := flag.Int64("sample", 1000, "big.Int check every this many tests")
	flag.BoolVar(&corrupt, "corrupt", false, "control: drop the prime 3 from the enumeration")
	flag.Parse()
	runtime.GOMAXPROCS(*threads)
	var bs []int
	for _, s := range strings.Split(*bitsList, ",") {
		v, _ := strconv.Atoi(s)
		bs = append(bs, v)
	}
	var Bs []float64
	for _, s := range strings.Split(*bList, ",") {
		v, _ := strconv.ParseFloat(s, 64)
		Bs = append(Bs, v)
	}
	maxZ := 2
	for _, b := range bs {
		for _, B := range Bs {
			z := int(math.Floor(math.Pow(float64(b)*math.Ln2, B)))
			if z > maxZ {
				maxZ = z
			}
		}
	}
	primes := sieve(maxZ + 10)
	if *mode == "brute" {
		fmt.Println("bits B z N_enum N_brute")
		for _, b := range bs {
			for _, B := range Bs {
				Y := uint64(1) << uint(b)
				z := int(math.Floor(math.Pow(float64(b)*math.Ln2, B)))
				a := run(Y, z, primes, *threads, *sample)
				nb := brute(Y, z, primes)
				fmt.Printf("%d %.2f %d %d %d %v\n", b, B, z, a.n, nb, a.n == nb)
			}
		}
		return
	}
	fmt.Println("bits B z Dall Deven N M N/M M0 N/M0 logN/logY logDall/logY 1-1/B checked")
	for _, B := range Bs {
		for _, b := range bs {
			Y := uint64(1) << uint(b)
			z := int(math.Floor(math.Pow(float64(b)*math.Ln2, B)))
			a := run(Y, z, primes, *threads, *sample)
			lY := math.Log(float64(Y))
			fmt.Printf("%d %.2f %d %d %d %d %.1f %.4f %.1f %.4f %.4f %.4f %.4f %d\n",
				b, B, z, a.dall, a.deven, a.n, a.m, float64(a.n)/a.m, a.m0, float64(a.n)/a.m0,
				math.Log(float64(a.n))/lY, math.Log(float64(a.dall))/lY, 1-1/B, a.checked)
		}
	}
}
