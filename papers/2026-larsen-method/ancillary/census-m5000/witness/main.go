// Computation C1b: for residue classes r mod m that need Lemma 18 and contain no
// Carmichael number below 2^64, search for a witness M = g*P (g = gcd(r, m), P a product of
// distinct primes coprime to m) in the sense of Definition 9.8 of the paper:
//   (W1) M odd squarefree, gcd(M, phi(M)) = 1;
//   (W2) gcd(M, m) = g (P coprime to m);
//   (W3) the target t, t = M^{-1} (mod lambda(M)) and t = (r/g) P^{-1} (mod m/g), exists and has odd
//        order modulo lcm(lambda(M), m/g).
// Decomposition used here (the proof of Lemma 9.9 of the paper): (W3) holds iff
//   (a) r = 1 (mod gcd(p - 1, m/g)) for every prime p | P (consistency; for p | g it is compatibility);
//   (b) M is good: for every prime p | M, M/p has odd order modulo p - 1;
//   (c) for every prime power l^e || m/g: (r/g) P^{-1} has odd order mod l^e (l odd), = 1 mod 2^e (l = 2).
// The independent check (verify-census.gp) recomputes t by the Chinese remainder theorem and znorder.
//
// Input: lines "m r 0" (the category-C classes without a Carmichael witness, from census -wit).
// Output: "m r M p1 p2 ..." for each class solved (M = g * p1 * p2 ...), or "m r NONE".
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math/big"
	"os"
	"runtime"
	"strconv"
	"strings"
	"sync"
)

func gcd(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}
func lcm(a, b uint64) uint64 { return a / gcd(a, b) * b }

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

func powmod(a, e, m uint64) uint64 { // m < 2^32
	if m == 1 {
		return 0
	}
	r := uint64(1)
	a %= m
	for e > 0 {
		if e&1 == 1 {
			r = r * a % m
		}
		a = a * a % m
		e >>= 1
	}
	return r
}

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

func oddPart(n uint64) uint64 {
	for n%2 == 0 {
		n /= 2
	}
	return n
}

// x has odd order modulo n (gcd(x,n)=1), n small
func oddOrder(x, n uint64, lamOdd uint64) bool {
	if n <= 2 {
		return true
	}
	return powmod(x, lamOdd, n) == 1
}

func sieve(n int) []uint64 {
	c := make([]bool, n+1)
	var ps []uint64
	for i := 2; i <= n; i++ {
		if !c[i] {
			ps = append(ps, uint64(i))
			for j := i * i; j <= n; j += i {
				c[j] = true
			}
		}
	}
	return ps
}

type cand struct {
	p      uint64
	lamOdd uint64 // odd part of lambda(p-1)
}

type task struct {
	m, r uint64
}

func solve(m, r uint64, primes []uint64, bounds []uint64) (bool, []uint64) {
	g := gcd(r, m)
	if r == 0 {
		g = m
	}
	mg := m / g
	rg := (r / g) % mg
	gf := factor(g)
	var gPrimes []uint64
	for p := range gf {
		gPrimes = append(gPrimes, p)
	}
	phig := uint64(1)
	for _, p := range gPrimes {
		phig *= p - 1
	}
	// prime powers of m/g
	mgf := factor(mg)
	type pp struct{ l, le, lamOdd uint64 }
	var mgpp []pp
	for l, e := range mgf {
		le := uint64(1)
		for i := 0; i < e; i++ {
			le *= l
		}
		lo := uint64(1)
		if l != 2 {
			lo = oddPart(carLambda(map[uint64]int{l: e}))
		}
		mgpp = append(mgpp, pp{l, le, lo})
	}
	// candidate primes: odd, coprime to m, not dividing phi(g), no prime of g divides p-1,
	// consistency (a): r = 1 mod gcd(p-1, m/g)
	var cs []cand
	for _, p := range primes {
		if p == 2 || m%p == 0 || phig%p == 0 {
			continue
		}
		bad := false
		for _, q := range gPrimes {
			if (p-1)%q == 0 {
				bad = true
				break
			}
		}
		if bad {
			continue
		}
		d := gcd(p-1, mg)
		if (r%d+d-1)%d != 0 { // need d | r - 1
			continue
		}
		cs = append(cs, cand{p, oddPart(carLambda(factor(p - 1)))})
	}
	// leaf test for the multiset chosen (indices into cs)
	test := func(sel []int) bool {
		// M = g * prod p
		// (b) goodness: for each prime p of M, M/p odd order mod p-1
		all := append([]uint64{}, gPrimes...)
		for _, i := range sel {
			all = append(all, cs[i].p)
		}
		for _, p := range all {
			n := p - 1
			if n <= 2 {
				continue
			}
			x := uint64(1)
			for _, q := range all {
				if q != p {
					x = x * (q % n) % n
				}
			}
			var lo uint64
			if contains(gPrimes, p) {
				lo = oddPart(carLambda(factor(n)))
			} else {
				for _, i := range sel {
					if cs[i].p == p {
						lo = cs[i].lamOdd
					}
				}
			}
			if !oddOrder(x, n, lo) {
				return false
			}
		}
		// (c) conditions mod m/g
		for _, q := range mgpp {
			P := uint64(1)
			for _, i := range sel {
				P = P * (cs[i].p % q.le) % q.le
			}
			Pinv, ok := invmod(P, q.le)
			if !ok {
				return false
			}
			y := (rg % q.le) * Pinv % q.le
			if q.l == 2 {
				if y%q.le != 1%q.le {
					return false
				}
			} else if !oddOrder(y, q.le, q.lamOdd) {
				return false
			}
		}
		return true
	}
	// gcd(M, phi(M)) = 1 among chosen primes: p_i does not divide p_j - 1
	var sel []int
	var found []uint64
	var dfs func(start, depth, k int, bound uint64) bool
	dfs = func(start, depth, k int, bound uint64) bool {
		if depth == k {
			if test(sel) {
				for _, i := range sel {
					found = append(found, cs[i].p)
				}
				return true
			}
			return false
		}
		for i := start; i < len(cs) && cs[i].p <= bound; i++ {
			ok := true
			for _, j := range sel {
				if (cs[i].p-1)%cs[j].p == 0 { // cs[j].p < cs[i].p
					ok = false
					break
				}
			}
			if !ok {
				continue
			}
			sel = append(sel, i)
			if dfs(i+1, depth+1, k, bound) {
				return true
			}
			sel = sel[:len(sel)-1]
		}
		return false
	}
	// k = 0 (P = 1) is category B, excluded by the input; start at k = 1
	for k := 1; k <= len(bounds); k++ {
		sel = sel[:0]
		if dfs(0, 0, k, bounds[k-1]) {
			return true, found
		}
	}
	return false, nil
}

func contains(v []uint64, x uint64) bool {
	for _, y := range v {
		if y == x {
			return true
		}
	}
	return false
}

func main() {
	in := flag.String("in", "", "input: lines m r 0")
	threads := flag.Int("threads", 8, "threads")
	bstr := flag.String("bounds", "100000,20000,3000,600", "prime bounds for k = 1, 2, 3, ...")
	flag.Parse()
	runtime.GOMAXPROCS(*threads)
	var bounds []uint64
	maxB := uint64(0)
	for _, s := range strings.Split(*bstr, ",") {
		b, _ := strconv.ParseUint(s, 10, 64)
		bounds = append(bounds, b)
		if b > maxB {
			maxB = b
		}
	}
	primes := sieve(int(maxB))
	f, err := os.Open(*in)
	if err != nil {
		panic(err)
	}
	sc := bufio.NewScanner(f)
	var tasks []task
	for sc.Scan() {
		fs := strings.Fields(sc.Text())
		if len(fs) < 3 || fs[2] != "0" {
			continue
		}
		m, _ := strconv.ParseUint(fs[0], 10, 64)
		r, _ := strconv.ParseUint(fs[1], 10, 64)
		tasks = append(tasks, task{m, r})
	}
	out := make([]string, len(tasks))
	var wg sync.WaitGroup
	ch := make(chan int, 64)
	for w := 0; w < *threads; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range ch {
				t := tasks[i]
				ok, ps := solve(t.m, t.r, primes, bounds)
				if !ok {
					out[i] = fmt.Sprintf("%d %d NONE", t.m, t.r)
					continue
				}
				g := gcd(t.r, t.m)
				if t.r == 0 {
					g = t.m
				}
				M := new(big.Int).SetUint64(g)
				var sb strings.Builder
				for _, p := range ps {
					M.Mul(M, new(big.Int).SetUint64(p))
					fmt.Fprintf(&sb, " %d", p)
				}
				out[i] = fmt.Sprintf("%d %d %s g=%d P:%s", t.m, t.r, M.String(), g, sb.String())
			}
		}()
	}
	for i := range tasks {
		ch <- i
	}
	close(ch)
	wg.Wait()
	none := 0
	for _, s := range out {
		fmt.Println(s)
		if strings.HasSuffix(s, "NONE") {
			none++
		}
	}
	fmt.Fprintf(os.Stderr, "classes %d, solved %d, none %d\n", len(tasks), len(tasks)-none, none)
}
