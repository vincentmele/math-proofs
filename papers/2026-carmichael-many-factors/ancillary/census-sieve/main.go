// Second counting program: an independent recount of the first program's census (written from the
// definitions, not from the first program). For Y = 2^b and z = floor((b ln 2)^B):
//
//	Dall  = #{1 <= d <= Y : d | lcm[1..z]}
//	Deven = #{even d | lcm[1..z] : floor(sqrt Y) < d+1 <= Y}
//	N     = #{p prime : floor(sqrt Y) < p <= Y, p - 1 | lcm[1..z]}
//	M     = sum over the Deven values of d of 2 C2 prod_{l | d, l > 2} (l-1)/(l-2) / ln(d+1)
//	M0    = the same sum with the local factor replaced by 2
//
// Method (different from the first program's divisor enumeration and Miller-Rabin): a segmented sieve over
// all n <= Y. For each prime l <= z and each e with l^e <= z, every multiple of l^e gets its
// "z-powersmooth part" multiplied by l; every multiple of l^(emax+1) is marked bad. Then n | lcm[1..z]
// iff n is not bad and its powersmooth part equals n. Primality of n+1 by a segmented sieve of
// Eratosthenes. No Miller-Rabin and no divisor enumeration.
//
// Control that must disagree with the first program (-smooth): count z-smooth d (largest prime factor <= z,
// exponents unrestricted) instead of the divisors of lcm[1..z].
package main

import (
	"flag"
	"fmt"
	"math"
	"os"
	"runtime"
	"strconv"
	"strings"
	"sync"
)

const C2 = 0.66016181584686957392781211001455577843262336028473341331944941

func sieve(n int) []uint64 {
	comp := make([]bool, n+1)
	var ps []uint64
	for i := 2; i <= n; i++ {
		if !comp[i] {
			ps = append(ps, uint64(i))
			for j := i * i; j <= n; j += i {
				comp[j] = true
			}
		}
	}
	return ps
}

type res struct {
	dall, deven, n int64
	m, m0          float64
}

func run(b int, B float64, threads int, smooth bool) (int, res) {
	Y := uint64(1) << uint(b)
	z := int(math.Floor(math.Pow(float64(b)*math.Ln2, B)))
	sq := uint64(math.Sqrt(float64(Y)))
	for sq*sq > Y {
		sq--
	}
	for (sq+1)*(sq+1) <= Y {
		sq++
	}
	lp := sieve(z)
	base := sieve(int(math.Sqrt(float64(Y+1))) + 2)
	// prime powers: for each l, the list l, l^2, ..., up to the cap (z, or Y+1 in smooth mode)
	type pw struct {
		l   uint64
		pws []uint64
		bad uint64 // first power above z (0 if beyond Y+1 or in smooth mode)
		fac float64
	}
	var tab []pw
	for _, l := range lp {
		var ps []uint64
		cap := uint64(z)
		if smooth {
			cap = Y + 1
		}
		v := l
		for v <= cap {
			ps = append(ps, v)
			if v > (Y+1)/l {
				v = 0 // the next power exceeds Y+1: no multiple of it in range
				break
			}
			v *= l
		}
		// here v is the first power of l above cap (and at most Y+1), or 0
		var badp uint64
		if !smooth && v != 0 && v <= Y+1 {
			badp = v
		}
		f := 1.0
		if l > 2 {
			f = float64(l-1) / float64(l-2)
		}
		tab = append(tab, pw{l, ps, badp, f})
	}
	const S = 1 << 22
	nblocks := int((Y + S) / S) // blocks cover n in [0, Y]
	jobs := make(chan int, nblocks)
	for i := 0; i < nblocks; i++ {
		jobs <- i
	}
	close(jobs)
	var mu sync.Mutex
	var tot res
	var wg sync.WaitGroup
	for w := 0; w < threads; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			part := make([]uint64, S)
			bad := make([]bool, S)
			fac := make([]float64, S)
			comp := make([]bool, S) // comp[i]: lo+i+1 is composite
			var r res
			for blk := range jobs {
				lo := uint64(blk) * S
				hi := lo + S - 1
				if hi > Y {
					hi = Y
				}
				cnt := int(hi - lo + 1)
				for i := 0; i < cnt; i++ {
					part[i] = 1
					bad[i] = false
					fac[i] = 1
					comp[i] = false
				}
				for _, t := range tab {
					for _, q := range t.pws {
						st := (lo + q - 1) / q * q
						for n := st; n <= hi; n += q {
							part[n-lo] *= t.l
						}
					}
					if t.l > 2 {
						st := (lo + t.l - 1) / t.l * t.l
						for n := st; n <= hi; n += t.l {
							fac[n-lo] *= t.fac
						}
					}
					if t.bad != 0 {
						st := (lo + t.bad - 1) / t.bad * t.bad
						for n := st; n <= hi; n += t.bad {
							bad[n-lo] = true
						}
					}
				}
				// sieve p = n + 1 over [lo+1, hi+1]
				plo, phi := lo+1, hi+1
				for _, p := range base {
					if p*p > phi {
						break
					}
					st := (plo + p - 1) / p * p
					if st < p*p {
						st = p * p
					}
					for x := st; x <= phi; x += p {
						comp[x-plo] = true
					}
				}
				for i := 0; i < cnt; i++ {
					n := lo + uint64(i)
					if n == 0 || bad[i] || part[i] != n {
						continue
					}
					r.dall++
					if n%2 != 0 {
						continue
					}
					p := n + 1
					if p <= sq || p > Y {
						continue
					}
					r.deven++
					l := math.Log(float64(p))
					r.m += 2 * C2 * fac[i] / l
					r.m0 += 2 / l
					if p >= 2 && !comp[i] {
						r.n++
					}
				}
			}
			mu.Lock()
			tot.dall += r.dall
			tot.deven += r.deven
			tot.n += r.n
			tot.m += r.m
			tot.m0 += r.m0
			mu.Unlock()
		}()
	}
	wg.Wait()
	return z, tot
}

func main() {
	bitsList := flag.String("bits", "16,20", "comma-separated log2 Y")
	bList := flag.String("B", "1.5,2", "comma-separated B")
	threads := flag.Int("threads", 8, "threads")
	smooth := flag.Bool("smooth", false, "control: count z-smooth d instead of divisors of lcm[1..z]")
	flag.Parse()
	runtime.GOMAXPROCS(*threads)
	var bs []int
	for _, s := range strings.Split(*bitsList, ",") {
		v, err := strconv.Atoi(s)
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		bs = append(bs, v)
	}
	var Bs []float64
	for _, s := range strings.Split(*bList, ",") {
		v, _ := strconv.ParseFloat(s, 64)
		Bs = append(Bs, v)
	}
	fmt.Printf("# smooth=%v\nbits B z Dall Deven N M N/M M0 N/M0 logN/logY\n", *smooth)
	for _, B := range Bs {
		for _, b := range bs {
			z, r := run(b, B, *threads, *smooth)
			lY := float64(b) * math.Ln2
			fmt.Printf("%d %.2f %d %d %d %d %.1f %.4f %.1f %.4f %.4f\n", b, B, z, r.dall, r.deven, r.n, r.m,
				float64(r.n)/r.m, r.m0, float64(r.n)/r.m0, math.Log(float64(r.n))/lY)
		}
	}
}
