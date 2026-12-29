// First census program: census of the odd composites n <= X by whether L2^-(n) (Fiori-Shallue,
// Jacobi symbol -1 quadratic Frobenius liars) vanishes.
//
// Every odd n in [3, X] is factored by a segmented sieve. For each odd composite n the
// criterion of the paper (Lemma 2.3 and Theorem 2.4) decides L2^-(n) != 0:
//
//	s = v2(n-1); for p^e || n:  u_p > 0  iff  v2(p-1) > s  or  gcd(n+1, p-1) has an odd prime factor
//	                            v_p > 0  iff  v2(p-1) = s  or  gcd(n+1, p+1) has an odd prime factor
//	L2^-(n) != 0  iff  (a) u_p + v_p > 0 for every p | n, and
//	                   (b) some p with e odd has u_p v_p > 0, or #{p : e odd, v_p > 0} is odd.
//
// Cross-check (independent code path): for every n <= -full and every n = 1 (mod -stride) above,
// L2^-(n) is evaluated exactly from FS Theorem 16 with the three gcds
// a_p = (n-1, p-1), A_p = (n^2-1, p-1), G_p = (n^2-1, p^2-1, n-p) (128-bit modular arithmetic,
// math/big products), and its vanishing is compared with the criterion.
//
// No list of individual n is written: the output is counts only.
//
// Usage: census -X 1000000000 -t 8 -full 10000000 -stride 1009 -o prefix
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"os"
	"runtime"
	"sort"
	"sync"
	"sync/atomic"
	"time"
)

const maxW = 10 // max distinct prime factors stored per n (odd n < 2^64 has at most 15; checked)

func gcd(a, b uint64) uint64 {
	if a == 0 {
		return b
	}
	if b == 0 {
		return a
	}
	sh := bits.TrailingZeros64(a | b)
	a >>= bits.TrailingZeros64(a)
	for b != 0 {
		b >>= bits.TrailingZeros64(b)
		if a > b {
			a, b = b, a
		}
		b -= a
	}
	return a << sh
}

func oddpart(x uint64) uint64 { return x >> bits.TrailingZeros64(x) }

func mulmod(a, b, m uint64) uint64 {
	hi, lo := bits.Mul64(a%m, b%m)
	_, r := bits.Div64(hi, lo, m)
	return r
}

// (x^2 - 1) mod m, m >= 1
func sqm1mod(x, m uint64) uint64 {
	if m == 1 {
		return 0
	}
	r := mulmod(x, x, m)
	return (r + m - 1) % m
}

type tally struct {
	comp, nz [12]uint64 // by n mod 12 (odd classes used)
	primes   uint64
	// class 1 mod 12 detail
	c1sqfT, c1sqfNZ, c1nsT, c1nsNZ uint64
	reasonA, reasonSq, reasonPar  [12]uint64 // why L2^- = 0, by class
	// (s-class, mask over 5,7,11,13) for n = 1 mod 12
	sq [5][16][2]uint64
	// cross-check
	checked, agree, oddDiff, neg uint64
	// must-fail controls at scale
	ctlReport, ctlNoParity uint64 // disagreements of the two wrong criteria with the criterion
}

func (t *tally) add(o *tally) {
	for i := 0; i < 12; i++ {
		t.comp[i] += o.comp[i]
		t.nz[i] += o.nz[i]
		t.reasonA[i] += o.reasonA[i]
		t.reasonSq[i] += o.reasonSq[i]
		t.reasonPar[i] += o.reasonPar[i]
	}
	t.primes += o.primes
	t.c1sqfT += o.c1sqfT
	t.c1sqfNZ += o.c1sqfNZ
	t.c1nsT += o.c1nsT
	t.c1nsNZ += o.c1nsNZ
	for a := 0; a < 5; a++ {
		for b := 0; b < 16; b++ {
			t.sq[a][b][0] += o.sq[a][b][0]
			t.sq[a][b][1] += o.sq[a][b][1]
		}
	}
	t.checked += o.checked
	t.agree += o.agree
	t.oddDiff += o.oddDiff
	t.neg += o.neg
	t.ctlReport += o.ctlReport
	t.ctlNoParity += o.ctlNoParity
}

// exact L2^- from FS Thm 16; returns (value != 0, value >= 0, difference even)
func fsValue(n uint64, ps []uint64, es []uint8) (bool, bool, bool) {
	all := big.NewInt(1)
	ev := big.NewInt(1)
	od := big.NewInt(1)
	tmp := new(big.Int)
	tmp2 := new(big.Int)
	for i, p := range ps {
		a := gcd(n-1, p-1)
		A := gcd(sqm1mod(n%(p-1), p-1), p-1)
		d := n - p
		g := gcd(d, sqm1mod(p%d, d))
		G := gcd(g, sqm1mod(n%g, g))
		// u = (A-a)/2, v = (G-a)/2 as big
		u := new(big.Int).SetUint64(A - a)
		u.Rsh(u, 1)
		v := new(big.Int).SetUint64(G - a)
		v.Rsh(v, 1)
		tmp.Add(u, v)
		all.Mul(all, tmp)
		if es[i]%2 == 0 {
			ev.Mul(ev, tmp)
		} else {
			tmp2.Sub(u, v)
			od.Mul(od, tmp2)
		}
	}
	t := new(big.Int).Mul(ev, od)
	t.Sub(all, t)
	even := t.Bit(0) == 0
	return t.Sign() != 0, t.Sign() >= 0, even
}

func main() {
	X := flag.Uint64("X", 10000000, "largest n")
	T := flag.Int("t", runtime.NumCPU(), "threads")
	blk := flag.Uint64("block", 1<<18, "odd numbers per block")
	full := flag.Uint64("full", 10000000, "cross-check every n up to this")
	stride := flag.Uint64("stride", 1009, "cross-check n = 1 mod stride above -full (0: none)")
	out := flag.String("o", "census", "output prefix")
	showpar := flag.Int("showpar", 0, "print the first k n where (a) holds but L2^- = 0 (use with -t 1 on small X)")
	flag.Parse()
	var shown int64

	// checkpoints: 1-2-5 from 1000, plus X
	var cps []uint64
	for d := uint64(1000); d <= *X; d *= 10 {
		for _, m := range []uint64{1, 2, 5} {
			if c := d * m; c <= *X {
				cps = append(cps, c)
			}
		}
		if d > math.MaxUint64/10 {
			break
		}
	}
	if len(cps) == 0 || cps[len(cps)-1] != *X {
		cps = append(cps, *X)
	}
	K := len(cps)

	// primes up to sqrt(X)
	lim := uint64(math.Sqrt(float64(*X))) + 2
	comp := make([]bool, lim+1)
	var sp []uint64
	for i := uint64(3); i <= lim; i += 2 {
		if !comp[i] {
			sp = append(sp, i)
			for j := i * i; j <= lim; j += 2 * i {
				comp[j] = true
			}
		}
	}

	// blocks over odd n: block b covers n = lo + 2i, lo = 3 + 2*b*blk, i < blk
	nOdd := (*X - 1) / 2 // odd numbers in [3, X]
	nBlocks := (nOdd + *blk - 1) / *blk
	tallies := make([]tally, K)
	var mu sync.Mutex
	var nextB int64 = -1
	var done int64
	start := time.Now()
	var wg sync.WaitGroup
	for w := 0; w < *T; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			B := *blk
			rem := make([]uint64, B)
			fp := make([]uint64, B*maxW)
			fe := make([]uint8, B*maxW)
			cnt := make([]uint8, B)
			loc := make([]tally, K)
			for {
				b := uint64(atomic.AddInt64(&nextB, 1))
				if b >= nBlocks {
					break
				}
				lo := 3 + 2*b*B
				hi := lo + 2*B // exclusive
				if hi > *X+1 {
					hi = *X + 1
					if hi%2 == 0 {
						hi++
					}
				}
				m := (hi - lo + 1) / 2
				for i := uint64(0); i < m; i++ {
					rem[i] = lo + 2*i
					cnt[i] = 0
				}
				for _, p := range sp {
					if p*p > hi {
						break
					}
					st := (lo + p - 1) / p * p
					if st%2 == 0 {
						st += p
					}
					for n := st; n < hi; n += 2 * p {
						i := (n - lo) / 2
						e := uint8(0)
						r := rem[i]
						for r%p == 0 {
							r /= p
							e++
						}
						rem[i] = r
						k := cnt[i]
						if int(k) >= maxW {
							panic("too many prime factors")
						}
						fp[i*maxW+uint64(k)] = p
						fe[i*maxW+uint64(k)] = e
						cnt[i] = k + 1
					}
				}
				for i := uint64(0); i < m; i++ {
					n := lo + 2*i
					if n > *X {
						break
					}
					if rem[i] > 1 {
						k := cnt[i]
						if int(k) >= maxW {
							panic("too many prime factors")
						}
						fp[i*maxW+uint64(k)] = rem[i]
						fe[i*maxW+uint64(k)] = 1
						cnt[i] = k + 1
					}
					k := sort.Search(K, func(j int) bool { return cps[j] >= n })
					t := &loc[k]
					c := int(cnt[i])
					ps := fp[i*maxW : i*maxW+uint64(c)]
					es := fe[i*maxW : i*maxW+uint64(c)]
					if c == 1 && es[0] == 1 {
						t.primes++
						continue
					}
					// criterion
					s := bits.TrailingZeros64(n - 1)
					om := oddpart(n + 1)
					failA, hasOdd, free, par, sqf := false, false, false, 0, true
					allV := true
					for j := 0; j < c; j++ {
						p := ps[j]
						e2 := bits.TrailingZeros64(p - 1)
						g1 := gcd(om, oddpart(p-1)) > 1
						g2 := gcd(om, oddpart(p+1)) > 1
						u := e2 > s || g1
						v := e2 == s || g2
						if !v {
							allV = false
						}
						if !u && !v {
							failA = true
						}
						if es[j] > 1 {
							sqf = false
						}
						if es[j]%2 == 1 {
							hasOdd = true
							if u && v {
								free = true
							} else if v {
								par ^= 1
							}
						}
					}
					nz := !failA && hasOdd && (free || par == 1)
					cl := n % 12
					t.comp[cl]++
					if nz {
						t.nz[cl]++
					} else if failA {
						t.reasonA[cl]++
					} else if !hasOdd {
						t.reasonSq[cl]++
					} else {
						t.reasonPar[cl]++
					}
					if *showpar > 0 && !failA && !nz && atomic.AddInt64(&shown, 1) <= int64(*showpar) {
						fmt.Fprintf(os.Stderr, "parity/square case: n=%d hasOdd=%v factors=%v exps=%v\n", n, hasOdd, ps, es)
					}
					// controls: the report's reading (all p have v_p > 0) and the criterion without (b)
					if allV != nz {
						t.ctlReport++
					}
					if (!failA) != nz {
						t.ctlNoParity++
					}
					if cl == 1 {
						if sqf {
							t.c1sqfT++
							if nz {
								t.c1sqfNZ++
							}
						} else {
							t.c1nsT++
							if nz {
								t.c1nsNZ++
							}
						}
						sc := s - 2
						if sc > 4 {
							sc = 4
						}
						mask := 0
						for bi, l := range []uint64{5, 7, 11, 13} {
							if (n+1)%l == 0 {
								mask |= 1 << bi
							}
						}
						t.sq[sc][mask][0]++
						if nz {
							t.sq[sc][mask][1]++
						}
					}
					if n <= *full || (*stride > 0 && n%*stride == 1) {
						fz, pos, even := fsValue(n, ps, es)
						t.checked++
						if fz == nz {
							t.agree++
						}
						if !even {
							t.oddDiff++
						}
						if !pos {
							t.neg++
						}
					}
				}
				d := atomic.AddInt64(&done, 1)
				if d%512 == 0 {
					el := time.Since(start).Seconds()
					fmt.Fprintf(os.Stderr, "progress %d/%d blocks (%.1f%%), %.0f s, ETA %.0f s\n",
						d, nBlocks, 100*float64(d)/float64(nBlocks), el, el*float64(nBlocks-uint64(d))/float64(d))
				}
			}
			mu.Lock()
			for k := 0; k < K; k++ {
				tallies[k].add(&loc[k])
			}
			mu.Unlock()
		}()
	}
	wg.Wait()
	el := time.Since(start).Seconds()

	// cumulative
	cum := make([]tally, K)
	var run tally
	for k := 0; k < K; k++ {
		run.add(&tallies[k])
		cum[k] = run
	}
	f, _ := os.Create(*out + "-summary.tsv")
	bw := bufio.NewWriter(f)
	fmt.Fprintln(bw, "x\todd_comp\tV\tZ\tcomp1\tnz1\tcomp3\tnz3\tcomp5\tnz5\tcomp7\tnz7\tcomp9\tnz9\tcomp11\tnz11\tc1sqfT\tc1sqfNZ\tc1nsT\tc1nsNZ\tc1_failA\tc1_square\tc1_parity\tall_failA\tall_square\tall_parity\tchecked\tagree\toddDiff\tneg\tctlReport\tctlNoParity\todd_primes")
	for k := 0; k < K; k++ {
		c := &cum[k]
		var oc, v uint64
		var rA, rS, rP uint64
		for cl := 1; cl < 12; cl += 2 {
			oc += c.comp[cl]
			v += c.nz[cl]
			rA += c.reasonA[cl]
			rS += c.reasonSq[cl]
			rP += c.reasonPar[cl]
		}
		fmt.Fprintf(bw, "%d\t%d\t%d\t%d", cps[k], oc, v, oc-v)
		for cl := 1; cl < 12; cl += 2 {
			fmt.Fprintf(bw, "\t%d\t%d", c.comp[cl], c.nz[cl])
		}
		fmt.Fprintf(bw, "\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n",
			c.c1sqfT, c.c1sqfNZ, c.c1nsT, c.c1nsNZ, c.reasonA[1], c.reasonSq[1], c.reasonPar[1], rA, rS, rP,
			c.checked, c.agree, c.oddDiff, c.neg, c.ctlReport, c.ctlNoParity, c.primes)
	}
	bw.Flush()
	f.Close()
	g, _ := os.Create(*out + "-classes.tsv")
	bw = bufio.NewWriter(g)
	fmt.Fprintln(bw, "x\ts\tmask(5,7,11,13 | n+1)\ttotal\tnonzero")
	for k := 0; k < K; k++ {
		for a := 0; a < 5; a++ {
			for b := 0; b < 16; b++ {
				sl := fmt.Sprintf("%d", a+2)
				if a == 4 {
					sl = ">=6"
				}
				fmt.Fprintf(bw, "%d\t%s\t%d\t%d\t%d\n", cps[k], sl, b, cum[k].sq[a][b][0], cum[k].sq[a][b][1])
			}
		}
	}
	bw.Flush()
	g.Close()
	c := &cum[K-1]
	fmt.Fprintf(os.Stderr, "X=%d done in %.1f s; checked %d, agree %d, oddDiff %d, neg %d; controls: report %d, noParity %d\n",
		*X, el, c.checked, c.agree, c.oddDiff, c.neg, c.ctlReport, c.ctlNoParity)
}
