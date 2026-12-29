// Mechanism tests for the order of V1(x) (Section 8.3 of the paper), and the comparison of
// L2^-(n) with L2^+(n) (Fiori-Shallue's third question, typical size).
//
// A segmented sieve factors every integer m in [lo-1, lo+B] of each block, so that n-1, n and
// n+1 are all factored for every n in [lo, lo+B). Counts only; no list of n is written.
//
// Notation (the paper): for odd n, s = v2(n-1); Q(n) = odd primes dividing n+1.
// Criterion (a) at p | n: v2(p-1) >= s, or some odd l in Q(n) divides p^2-1.
//
// Tallies, at checkpoints 10^k <= X:
//
//	E  exact check: L2^-(n) from FS Theorem 16 (int64 path) is nonzero iff the criterion says so,
//	   at every odd composite n (disagreements must be 0).
//	A  L2^-(n) against L2^+(n) (FS Theorems 16 and 12), every odd composite n, by n mod 12:
//	   #{<}, #{=}, #{>}, sums of L2^- and L2^+ (128-bit accumulators, cross-checked with math/big
//	   on the n = 0 mod 101 subsequence), and sums of log L over the n with L != 0.
//	M1 per-prime failure of (a) for n = 1 (mod 12) composite and p | n, by size band of p:
//	   observed failures against the model probability
//	       pi(p, n) = (1 - 2^{1-s}) * prod_{l in Q(n), 5 <= l <= (p+1)/2} (1 - 2/(l-1)),
//	   and the must-fail control pi_ctl, the same with the odd primes of n-1 in place of Q(n).
//	M2 rescue by large l: for n = 1 (mod 12) composite with (a) (and with L2^- != 0), the least
//	   y such that (a) still holds with Q(n) cut to [5, y]: Y(n) = max over failing candidates p
//	   of min{l in Q(n) : l | p^2-1}. Histogram of Y(n).
//	M3 initial segments: n = 13 (mod 24) composite (s = 2), by k(n) = the largest k such that
//	   5, 7, 11, ..., (k-th prime >= 5) all divide n+1: count, (a), L2^- != 0, and the "pure"
//	   count ((a) with Q(n) cut to the initial segment).
//
// Usage: mech -X 1000000000 -t 8 -block 262144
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
	"sync"
	"sync/atomic"
	"time"
)

const maxW = 16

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

func mulmod(a, b, m uint64) uint64 {
	hi, lo := bits.Mul64(a%m, b%m)
	_, r := bits.Div64(hi, lo, m)
	return r
}

// (x^2-1) mod m
func sqm1mod(x, m uint64) uint64 {
	if m == 1 {
		return 0
	}
	r := mulmod(x, x, m)
	return (r + m - 1) % m
}

// 128-bit unsigned accumulator
type u128 struct{ hi, lo uint64 }

func (a *u128) addU(x uint64) {
	var c uint64
	a.lo, c = bits.Add64(a.lo, x, 0)
	a.hi += c
}
func (a *u128) add(b u128) {
	var c uint64
	a.lo, c = bits.Add64(a.lo, b.lo, 0)
	a.hi, _ = bits.Add64(a.hi, b.hi, c)
}
func (a u128) big() *big.Int {
	r := new(big.Int).SetUint64(a.hi)
	r.Lsh(r, 64)
	return r.Add(r, new(big.Int).SetUint64(a.lo))
}

var segPrimes = []uint64{5, 7, 11, 13, 17, 19, 23, 29}

const nBands = 6
const nPiBins = 10
const nYBins = 12 // Y(n) bins: 0 (no rescue needed), <=5,<=7,<=13,<=31,<=101,<=1009,<=10007,<=100003,<=1e6,<=1e7,>1e7
var yEdges = []uint64{0, 5, 7, 13, 31, 101, 1009, 10007, 100003, 1000000, 10000000}

type tally struct {
	// E
	comp, mism uint64
	// A, by n mod 12
	cntA, lt, eq, gt [12]uint64
	sumM, sumP       [12]u128
	logM, logP       [12]float64
	nzM, nzP         [12]uint64
	// cross-check subsequence n = 0 (mod 101)
	subM, subP u128
	subBigM    *big.Int
	subBigP    *big.Int
	// math/big shadow of the class sums (independent adder)
	shM, shP [12]*big.Int
	// M1
	pairs, fails             [nBands]uint64
	sumPi, sumVar, sumPiCtl  [nBands]float64
	failsCtlVar              [nBands]float64
	binPairs, binFails       [nPiBins]uint64
	binSumPi                 [nPiBins]float64
	rpairs, rfails           [nBands]uint64
	rsumPi, rsumVar, rsumCtl [nBands]float64
	rsumCtlVar               [nBands]float64
	cbinPairs, cbinFails     [nPiBins]uint64
	cbinSumPi                [nPiBins]float64
	// M3': s = 2, pattern R = Q(n) cap {5,7,11,13}
	patCnt, patA, patNZ [16]uint64
	// M2
	c1comp, c1a, c1nz uint64
	yHistA, yHistNZ   [nYBins]uint64
	// M3
	segCnt, segA, segNZ, segPure [9]uint64
}

func newTally() tally {
	t := tally{subBigM: new(big.Int), subBigP: new(big.Int)}
	for i := 0; i < 12; i++ {
		t.shM[i] = new(big.Int)
		t.shP[i] = new(big.Int)
	}
	return t
}

func (t *tally) add(o *tally) {
	t.comp += o.comp
	t.mism += o.mism
	for i := 0; i < 12; i++ {
		t.cntA[i] += o.cntA[i]
		t.lt[i] += o.lt[i]
		t.eq[i] += o.eq[i]
		t.gt[i] += o.gt[i]
		t.sumM[i].add(o.sumM[i])
		t.sumP[i].add(o.sumP[i])
		t.logM[i] += o.logM[i]
		t.logP[i] += o.logP[i]
		t.nzM[i] += o.nzM[i]
		t.nzP[i] += o.nzP[i]
		t.shM[i].Add(t.shM[i], o.shM[i])
		t.shP[i].Add(t.shP[i], o.shP[i])
	}
	t.subM.add(o.subM)
	t.subP.add(o.subP)
	t.subBigM.Add(t.subBigM, o.subBigM)
	t.subBigP.Add(t.subBigP, o.subBigP)
	for b := 0; b < nBands; b++ {
		t.pairs[b] += o.pairs[b]
		t.fails[b] += o.fails[b]
		t.sumPi[b] += o.sumPi[b]
		t.sumVar[b] += o.sumVar[b]
		t.sumPiCtl[b] += o.sumPiCtl[b]
		t.failsCtlVar[b] += o.failsCtlVar[b]
	}
	for b := 0; b < nPiBins; b++ {
		t.binPairs[b] += o.binPairs[b]
		t.binFails[b] += o.binFails[b]
		t.binSumPi[b] += o.binSumPi[b]
		t.cbinPairs[b] += o.cbinPairs[b]
		t.cbinFails[b] += o.cbinFails[b]
		t.cbinSumPi[b] += o.cbinSumPi[b]
	}
	for b := 0; b < nBands; b++ {
		t.rpairs[b] += o.rpairs[b]
		t.rfails[b] += o.rfails[b]
		t.rsumPi[b] += o.rsumPi[b]
		t.rsumVar[b] += o.rsumVar[b]
		t.rsumCtl[b] += o.rsumCtl[b]
		t.rsumCtlVar[b] += o.rsumCtlVar[b]
	}
	for b := 0; b < 16; b++ {
		t.patCnt[b] += o.patCnt[b]
		t.patA[b] += o.patA[b]
		t.patNZ[b] += o.patNZ[b]
	}
	t.c1comp += o.c1comp
	t.c1a += o.c1a
	t.c1nz += o.c1nz
	for b := 0; b < nYBins; b++ {
		t.yHistA[b] += o.yHistA[b]
		t.yHistNZ[b] += o.yHistNZ[b]
	}
	for k := 0; k < 9; k++ {
		t.segCnt[k] += o.segCnt[k]
		t.segA[k] += o.segA[k]
		t.segNZ[k] += o.segNZ[k]
		t.segPure[k] += o.segPure[k]
	}
}

func band(p uint64) int {
	switch {
	case p < 100:
		return 0
	case p < 1000:
		return 1
	case p < 10000:
		return 2
	case p < 100000:
		return 3
	case p < 1000000:
		return 4
	}
	return 5
}

func ybin(y uint64) int {
	for j := len(yEdges) - 1; j >= 0; j-- {
		if y > yEdges[j] {
			return j + 1
		}
	}
	return 0
}

// exact L2^-(n), L2^+(n) from FS Theorems 16 and 12; int64 path with overflow panics.
func fsBoth(n uint64, ps []uint64, es []uint8) (int64, int64) {
	var allM, evM, odM int64 = 1, 1, 1
	var allP, evP, odP int64 = 1, 1, 1
	mul := func(x, y int64) int64 {
		hi, lo := bits.Mul64(uint64(absI(x)), uint64(absI(y)))
		if hi != 0 || lo > math.MaxInt64 {
			panic(fmt.Sprintf("overflow at n=%d", n))
		}
		r := int64(lo)
		if (x < 0) != (y < 0) {
			r = -r
		}
		return r
	}
	for i, p := range ps {
		a := gcd(n-1, p-1)
		A := gcd(sqm1mod(n%(p-1), p-1), p-1)
		d := n - p
		g := gcd(d, sqm1mod(p%d, d))
		G := gcd(g, sqm1mod(n%g, g))
		u := int64((A - a) / 2)
		v := int64((G - a) / 2)
		gp := gcd(n-1, (p*p-1)%(n-1))
		P := int64((a*a - a) / 2)
		M := int64((gp - a) / 2)
		allM = mul(allM, u+v)
		allP = mul(allP, P+M)
		if es[i]%2 == 0 {
			evM = mul(evM, u+v)
			evP = mul(evP, P+M)
		} else {
			odM = mul(odM, u-v)
			odP = mul(odP, P-M)
		}
	}
	lm := allM - mul(evM, odM)
	lp := allP + mul(evP, odP)
	if lm < 0 || lp < 0 || lm%2 != 0 || lp%2 != 0 {
		panic(fmt.Sprintf("bad parity/sign at n=%d: %d %d", n, lm, lp))
	}
	return lm / 2, lp / 2
}

// the same with math/big, written separately (for the cross-check subsequence)
func fsBothBig(n uint64, ps []uint64, es []uint8) (*big.Int, *big.Int) {
	bn := new(big.Int).SetUint64(n)
	one := big.NewInt(1)
	nm1 := new(big.Int).Sub(bn, one)
	n2m1 := new(big.Int).Mul(bn, bn)
	n2m1.Sub(n2m1, one)
	allM, evM, odM := big.NewInt(1), big.NewInt(1), big.NewInt(1)
	allP, evP, odP := big.NewInt(1), big.NewInt(1), big.NewInt(1)
	for i, pu := range ps {
		p := new(big.Int).SetUint64(pu)
		pm1 := new(big.Int).Sub(p, one)
		p2m1 := new(big.Int).Mul(p, p)
		p2m1.Sub(p2m1, one)
		a := new(big.Int).GCD(nil, nil, nm1, pm1)
		A := new(big.Int).GCD(nil, nil, n2m1, pm1)
		G := new(big.Int).GCD(nil, nil, n2m1, p2m1)
		G.GCD(nil, nil, G, new(big.Int).Sub(bn, p))
		gp := new(big.Int).GCD(nil, nil, nm1, p2m1)
		u := new(big.Int).Sub(A, a)
		u.Rsh(u, 1)
		v := new(big.Int).Sub(G, a)
		v.Rsh(v, 1)
		P := new(big.Int).Mul(a, a)
		P.Sub(P, a)
		P.Rsh(P, 1)
		M := new(big.Int).Sub(gp, a)
		M.Rsh(M, 1)
		uv := new(big.Int).Add(u, v)
		PM := new(big.Int).Add(P, M)
		allM.Mul(allM, uv)
		allP.Mul(allP, PM)
		if es[i]%2 == 0 {
			evM.Mul(evM, uv)
			evP.Mul(evP, PM)
		} else {
			odM.Mul(odM, new(big.Int).Sub(u, v))
			odP.Mul(odP, new(big.Int).Sub(P, M))
		}
	}
	lm := new(big.Int).Sub(allM, new(big.Int).Mul(evM, odM))
	lp := new(big.Int).Add(allP, new(big.Int).Mul(evP, odP))
	lm.Rsh(lm, 1)
	lp.Rsh(lp, 1)
	return lm, lp
}

func absI(x int64) int64 {
	if x < 0 {
		return -x
	}
	return x
}

func main() {
	X := flag.Uint64("X", 10000000, "largest n")
	T := flag.Int("t", runtime.NumCPU(), "threads")
	blk := flag.Uint64("block", 1<<18, "integers per block")
	noA := flag.Bool("noA", false, "skip the exact FS evaluation (tallies E and A); allows X > 3e9")
	flag.Parse()
	// control of the 128-bit adder: (2^64-1) + (2^64-1) + 5 must equal math/big; a carry-dropping adder must not
	{
		var a u128
		a.addU(math.MaxUint64)
		a.addU(math.MaxUint64)
		a.addU(5)
		ref := new(big.Int).SetUint64(math.MaxUint64)
		ref.Add(ref, new(big.Int).SetUint64(math.MaxUint64))
		ref.Add(ref, big.NewInt(5))
		mx := uint64(math.MaxUint64)
		bad := mx + mx + 5 // wraps: the carry is dropped
		fmt.Printf("# u128 adder test: %v (value %s); carry-dropping control equal: %v\n", a.big().Cmp(ref) == 0, ref.String(),
			new(big.Int).SetUint64(bad).Cmp(ref) == 0)
	}
	if *X > 3000000000 && !*noA {
		fmt.Fprintln(os.Stderr, "X too large for the int64 path")
		os.Exit(2)
	}

	var cps []uint64
	for d := uint64(1000000); d <= *X; d *= 10 {
		cps = append(cps, d)
	}
	if len(cps) == 0 || cps[len(cps)-1] != *X {
		cps = append(cps, *X)
	}
	K := len(cps)

	lim := uint64(math.Sqrt(float64(*X+2))) + 2
	compS := make([]bool, lim+1)
	var sp []uint64
	for i := uint64(2); i <= lim; i++ {
		if !compS[i] {
			sp = append(sp, i)
			for j := i * i; j <= lim; j += i {
				compS[j] = true
			}
		}
	}

	nBlocks := (*X - 9 + *blk) / *blk // blocks cover n in [9 + b*blk, 9 + (b+1)*blk)
	tallies := make([]tally, K)
	for k := range tallies {
		tallies[k] = newTally()
	}
	var mu sync.Mutex
	var nextB int64 = -1
	start := time.Now()
	var wg sync.WaitGroup
	for w := 0; w < *T; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			B := *blk
			S := B + 2 // m in [lo-1, lo+B]
			rem := make([]uint64, S)
			fp := make([]uint64, S*maxW)
			fe := make([]uint8, S*maxW)
			cnt := make([]uint8, S)
			loc := make([]tally, K)
			for k := range loc {
				loc[k] = newTally()
			}
			tmpB := new(big.Int)
			qbuf := make([]uint64, 0, maxW)
			cbuf := make([]uint64, 0, maxW)
			for {
				b := uint64(atomic.AddInt64(&nextB, 1))
				if b >= nBlocks {
					break
				}
				lo := 9 + b*B
				base := lo - 1
				for i := uint64(0); i < S; i++ {
					rem[i] = base + i
					cnt[i] = 0
				}
				top := base + S // exclusive
				for _, p := range sp {
					if p*p >= top {
						break
					}
					st := (base + p - 1) / p * p
					for m := st; m < top; m += p {
						i := m - base
						e := uint8(0)
						r := rem[i]
						for r%p == 0 {
							r /= p
							e++
						}
						rem[i] = r
						k := cnt[i]
						fp[i*maxW+uint64(k)] = p
						fe[i*maxW+uint64(k)] = e
						cnt[i] = k + 1
					}
				}
				for i := uint64(0); i < S; i++ {
					if rem[i] > 1 {
						k := cnt[i]
						fp[i*maxW+uint64(k)] = rem[i]
						fe[i*maxW+uint64(k)] = 1
						cnt[i] = k + 1
					}
				}
				for i := uint64(1); i <= B; i++ {
					n := base + i
					if n > *X {
						break
					}
					if n%2 == 0 {
						continue
					}
					c := int(cnt[i])
					ps := fp[i*maxW : i*maxW+uint64(c)]
					es := fe[i*maxW : i*maxW+uint64(c)]
					if c == 1 && es[0] == 1 {
						continue // prime
					}
					k := sort.Search(K, func(j int) bool { return cps[j] >= n })
					t := &loc[k]
					s := bits.TrailingZeros64(n - 1)
					// Q(n): odd primes of n+1 (index i+1); C(n): odd primes >= 5 of n-1 (index i-1)
					qbuf = qbuf[:0]
					c1 := int(cnt[i+1])
					for j := 0; j < c1; j++ {
						q := fp[(i+1)*maxW+uint64(j)]
						if q > 2 {
							qbuf = append(qbuf, q)
						}
					}
					// criterion
					failA, hasOdd, free, par := false, false, false, 0
					for j := 0; j < c; j++ {
						p := ps[j]
						e2 := bits.TrailingZeros64(p - 1)
						g1, g2 := false, false
						for _, q := range qbuf {
							if (p-1)%q == 0 {
								g1 = true
							}
							if (p+1)%q == 0 {
								g2 = true
							}
						}
						u := e2 > s || g1
						v := e2 == s || g2
						if !u && !v {
							failA = true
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
					var cl uint64
					// E and A
					if !*noA {
						lm, lp := fsBoth(n, ps, es)
						t.comp++
						if (lm != 0) != nz {
							t.mism++
						}
						cl = n % 12
						t.cntA[cl]++
						switch {
						case lm < lp:
							t.lt[cl]++
						case lm == lp:
							t.eq[cl]++
						default:
							t.gt[cl]++
						}
						t.sumM[cl].addU(uint64(lm))
						t.sumP[cl].addU(uint64(lp))
						t.shM[cl].Add(t.shM[cl], tmpB.SetUint64(uint64(lm)))
						t.shP[cl].Add(t.shP[cl], tmpB.SetUint64(uint64(lp)))
						if lm > 0 {
							t.logM[cl] += math.Log(float64(lm))
							t.nzM[cl]++
						}
						if lp > 0 {
							t.logP[cl] += math.Log(float64(lp))
							t.nzP[cl]++
						}
						if n%101 == 0 {
							t.subM.addU(uint64(lm))
							t.subP.addU(uint64(lp))
							bm, bp := fsBothBig(n, ps, es)
							t.subBigM.Add(t.subBigM, bm)
							t.subBigP.Add(t.subBigP, bp)
						}
					}
					if n%12 != 1 {
						continue
					}
					// class 1 mod 12: M1, M2, M3
					t.c1comp++
					if !failA {
						t.c1a++
					}
					if nz {
						t.c1nz++
					}
					cbuf = cbuf[:0]
					cm := int(cnt[i-1])
					for j := 0; j < cm; j++ {
						q := fp[(i-1)*maxW+uint64(j)]
						if q >= 5 {
							cbuf = append(cbuf, q)
						}
					}
					ps2 := 1 - math.Ldexp(1, 1-s)
					var Yn uint64
					for j := 0; j < c; j++ {
						p := ps[j]
						e2 := bits.TrailingZeros64(p - 1)
						// actual failure of (a) at p, and least rescuer
						var minL uint64
						for _, q := range qbuf {
							if (p-1)%q == 0 || (p+1)%q == 0 {
								if minL == 0 || q < minL {
									minL = q
								}
							}
						}
						candidate := e2 < s
						fail := candidate && minL == 0
						if candidate && minL > Yn {
							Yn = minL
						}
						// model
						pi := ps2
						for _, q := range qbuf {
							if q >= 5 && 2*q <= p+1 {
								pi *= 1 - 2/float64(q-1)
							}
						}
						pc := ps2
						for _, q := range cbuf {
							if 2*q <= p+1 {
								pc *= 1 - 2/float64(q-1)
							}
						}
						bd := band(p)
						t.pairs[bd]++
						if fail {
							t.fails[bd]++
						}
						t.sumPi[bd] += pi
						t.sumVar[bd] += pi * (1 - pi)
						t.sumPiCtl[bd] += pc
						t.failsCtlVar[bd] += pc * (1 - pc)
						// restricted pairs: cofactor m = n / p^e >= max(p, 1000)
						pe := p
						for q := uint8(1); q < es[j]; q++ {
							pe *= p
						}
						mco := n / pe
						if mco >= p && mco >= 1000 {
							t.rpairs[bd]++
							if fail {
								t.rfails[bd]++
							}
							t.rsumPi[bd] += pi
							t.rsumVar[bd] += pi * (1 - pi)
							t.rsumCtl[bd] += pc
							t.rsumCtlVar[bd] += pc * (1 - pc)
							if bd >= 1 {
								bi := int(pi * nPiBins)
								if bi >= nPiBins {
									bi = nPiBins - 1
								}
								t.binPairs[bi]++
								if fail {
									t.binFails[bi]++
								}
								t.binSumPi[bi] += pi
								ci := int(pc * nPiBins)
								if ci >= nPiBins {
									ci = nPiBins - 1
								}
								t.cbinPairs[ci]++
								if fail {
									t.cbinFails[ci]++
								}
								t.cbinSumPi[ci] += pc
							}
						}
					}
					if !failA {
						t.yHistA[ybin(Yn)]++
						if nz {
							t.yHistNZ[ybin(Yn)]++
						}
					}
					if n%24 == 13 {
						mask := 0
						for bI, q := range segPrimes[:4] {
							if (n+1)%q == 0 {
								mask |= 1 << bI
							}
						}
						t.patCnt[mask]++
						if !failA {
							t.patA[mask]++
						}
						if nz {
							t.patNZ[mask]++
						}
						kk := 0
						for kk < len(segPrimes) && (n+1)%segPrimes[kk] == 0 {
							kk++
						}
						t.segCnt[kk]++
						if !failA {
							t.segA[kk]++
						}
						if nz {
							t.segNZ[kk]++
						}
						// pure: (a) with Q cut to the initial segment segPrimes[:kk]
						pure := true
						for j := 0; j < c && pure; j++ {
							p := ps[j]
							if bits.TrailingZeros64(p-1) >= s {
								continue
							}
							ok := false
							for _, q := range segPrimes[:kk] {
								if (p-1)%q == 0 || (p+1)%q == 0 {
									ok = true
									break
								}
							}
							if !ok {
								pure = false
							}
						}
						if pure {
							t.segPure[kk]++
						}
					}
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
	el := time.Since(start)

	cum := newTally()
	fmt.Printf("# mech X=%d threads=%d block=%d elapsed=%.1fs\n", *X, *T, *blk, el.Seconds())
	for k := 0; k < K; k++ {
		cum.add(&tallies[k])
		x := cps[k]
		fmt.Printf("\n== x = %d (L = log log x = %.4f)\n", x, math.Log(math.Log(float64(x))))
		if !*noA {
			fmt.Printf("E: odd composites %d, criterion vs FS Thm 16 mismatches %d\n", cum.comp, cum.mism)
			// cross-check of 128-bit sums
			okM := cum.subM.big().Cmp(cum.subBigM) == 0
			okP := cum.subP.big().Cmp(cum.subBigP) == 0
			fmt.Printf("A: 128-bit vs math/big on n=0 mod 101: L- %v (%s), L+ %v (%s), exceeds 2^64: %v\n",
				okM, cum.subBigM.String(), okP, cum.subBigP.String(), cum.subBigP.BitLen() > 64)
			fmt.Printf("A: class  count  L-<L+  L-=L+  L->L+  sumL-  sumL+  ratio  mean-log-L-(nz)  mean-log-L+  nz-\n")
			var tot tally
			tot = newTally()
			for _, cl := range []int{1, 3, 5, 7, 9, 11} {
				sm, sp2 := cum.sumM[cl].big(), cum.sumP[cl].big()
				rf, _ := new(big.Rat).SetFrac(sm, sp2).Float64()
				mlm, mlp := 0.0, 0.0
				if cum.nzM[cl] > 0 {
					mlm = cum.logM[cl] / float64(cum.nzM[cl])
				}
				if cum.nzP[cl] > 0 {
					mlp = cum.logP[cl] / float64(cum.nzP[cl])
				}
				fmt.Printf("A: %2d  %d  %d  %d  %d  %s  %s  %.4f  %.4f  %.4f  %d\n", cl, cum.cntA[cl], cum.lt[cl], cum.eq[cl], cum.gt[cl],
					sm.String(), sp2.String(), rf, mlm, mlp, cum.nzM[cl])
				tot.cntA[0] += cum.cntA[cl]
				tot.lt[0] += cum.lt[cl]
				tot.eq[0] += cum.eq[cl]
				tot.gt[0] += cum.gt[cl]
				tot.sumM[0].add(cum.sumM[cl])
				tot.sumP[0].add(cum.sumP[cl])
			}
			rf, _ := new(big.Rat).SetFrac(tot.sumM[0].big(), tot.sumP[0].big()).Float64()
			for _, cl := range []int{1, 3, 5, 7, 9, 11} {
				if cum.sumM[cl].big().Cmp(cum.shM[cl]) != 0 || cum.sumP[cl].big().Cmp(cum.shP[cl]) != 0 {
					fmt.Printf("A: 128-bit class sum DISAGREES with math/big shadow at class %d\n", cl)
				}
			}
			shAll := new(big.Int)
			for _, cl := range []int{1, 3, 5, 7, 9, 11} {
				shAll.Add(shAll, cum.shP[cl])
			}
			fmt.Printf("A: total sum L+ 128-bit == math/big shadow: %v (exceeds 2^64: %v)\n", tot.sumP[0].big().Cmp(shAll) == 0, shAll.BitLen() > 64)
			fmt.Printf("A: all %d  %d  %d  %d  %s  %s  %.4f\n", tot.cntA[0], tot.lt[0], tot.eq[0], tot.gt[0],
				tot.sumM[0].big().String(), tot.sumP[0].big().String(), rf)
		}
		fmt.Printf("M1: band  pairs  fails  model  z  ctl-model  ctl-z\n")
		bn := []string{"[5,1e2)", "[1e2,1e3)", "[1e3,1e4)", "[1e4,1e5)", "[1e5,1e6)", ">=1e6"}
		for b := 0; b < nBands; b++ {
			if cum.pairs[b] == 0 {
				continue
			}
			z := (float64(cum.fails[b]) - cum.sumPi[b]) / math.Sqrt(cum.sumVar[b])
			zc := (float64(cum.fails[b]) - cum.sumPiCtl[b]) / math.Sqrt(cum.failsCtlVar[b])
			fmt.Printf("M1: %s  %d  %d  %.1f  %.2f  %.1f  %.2f\n", bn[b], cum.pairs[b], cum.fails[b], cum.sumPi[b], z, cum.sumPiCtl[b], zc)
		}
		fmt.Printf("M1r: restricted pairs (cofactor >= max(p,1000)): band  pairs  fails  model  z  ctl-model  ctl-z\n")
		for b := 0; b < nBands; b++ {
			if cum.rpairs[b] == 0 {
				continue
			}
			z := (float64(cum.rfails[b]) - cum.rsumPi[b]) / math.Sqrt(cum.rsumVar[b])
			zc := (float64(cum.rfails[b]) - cum.rsumCtl[b]) / math.Sqrt(cum.rsumCtlVar[b])
			fmt.Printf("M1r: %s  %d  %d  %.1f  %.2f  %.1f  %.2f\n", bn[b], cum.rpairs[b], cum.rfails[b], cum.rsumPi[b], z, cum.rsumCtl[b], zc)
		}
		fmt.Printf("M1r: calibration, restricted pairs with p >= 100: model-bin  pairs  observed  mean-model  |  ctl-bin  pairs  observed  mean-ctl\n")
		for b := 0; b < nPiBins; b++ {
			o1, m1, o2, m2 := 0.0, 0.0, 0.0, 0.0
			if cum.binPairs[b] > 0 {
				o1 = float64(cum.binFails[b]) / float64(cum.binPairs[b])
				m1 = cum.binSumPi[b] / float64(cum.binPairs[b])
			}
			if cum.cbinPairs[b] > 0 {
				o2 = float64(cum.cbinFails[b]) / float64(cum.cbinPairs[b])
				m2 = cum.cbinSumPi[b] / float64(cum.cbinPairs[b])
			}
			fmt.Printf("M1r: [%.1f,%.1f)  %d  %.5f  %.5f  |  %d  %.5f  %.5f\n", float64(b)/nPiBins, float64(b+1)/nPiBins,
				cum.binPairs[b], o1, m1, cum.cbinPairs[b], o2, m2)
		}
		fmt.Printf("M2: class-1 composites %d, (a) %d, L2- != 0 %d\n", cum.c1comp, cum.c1a, cum.c1nz)
		fmt.Printf("M2: Y-bin  (a)-count  nz-count   [bins: 0 = no rescue needed; then Y <= 5,7,13,31,101,1009,10007,100003,1e6,1e7, >1e7]\n")
		var accA, accNZ uint64
		for b := nYBins - 1; b >= 0; b-- {
			accA += cum.yHistA[b]
			accNZ += cum.yHistNZ[b]
			_ = accA
		}
		for b := 0; b < nYBins; b++ {
			fmt.Printf("M2: %d  %d  %d\n", b, cum.yHistA[b], cum.yHistNZ[b])
		}
		fmt.Printf("M2: y  share of (a) needing a rescuer > y   share of nz needing > y\n")
		for j := 1; j < len(yEdges); j++ {
			var na, nn uint64
			for b := j + 1; b < nYBins; b++ {
				na += cum.yHistA[b]
				nn += cum.yHistNZ[b]
			}
			fmt.Printf("M2: %d  %.6f  %.6f\n", yEdges[j], float64(na)/float64(cum.c1a), float64(nn)/float64(cum.c1nz))
		}
		fmt.Printf("M3p: s=2, pattern R = Q(n) cap {5,7,11,13}: mask  count  (a)  nz  nz-frac  theta_R\n")
		var sw, swx, swy, swxx, swxy float64
		for mask := 0; mask < 16; mask++ {
			thR := 0.5
			for bI, q := range segPrimes[:4] {
				if mask&(1<<bI) != 0 {
					thR *= 1 - 2/float64(q-1)
				}
			}
			if cum.patCnt[mask] == 0 {
				continue
			}
			f := float64(cum.patNZ[mask]) / float64(cum.patCnt[mask])
			fmt.Printf("M3p: %2d  %d  %d  %d  %.5f  %.5f\n", mask, cum.patCnt[mask], cum.patA[mask], cum.patNZ[mask], f, thR)
			if cum.patCnt[mask] >= 1000 && cum.patNZ[mask] > 0 {
				wgt := float64(cum.patNZ[mask]) // inverse variance of log f, approximately
				y := math.Log(f)
				sw += wgt
				swx += wgt * thR
				swy += wgt * y
				swxx += wgt * thR * thR
				swxy += wgt * thR * y
			}
		}
		if sw > 0 {
			slope := (sw*swxy - swx*swy) / (sw*swxx - swx*swx)
			fmt.Printf("M3p: weighted LS slope of log(nz-frac) on theta_R (patterns with >= 1000 members): %.4f (compare -(L + c), L = %.4f)\n", slope, math.Log(math.Log(float64(x))))
		}
		fmt.Printf("M3: k  segment-top  count  (a)  nz  pure  nz-frac  pure-frac  theta_k\n")
		th := 0.5
		for kk := 0; kk <= len(segPrimes); kk++ {
			top := uint64(0)
			if kk > 0 {
				top = segPrimes[kk-1]
				th *= 1 - 2/float64(top-1)
			}
			if cum.segCnt[kk] == 0 {
				continue
			}
			fmt.Printf("M3: %d  %d  %d  %d  %d  %d  %.5f  %.5f  %.5f\n", kk, top, cum.segCnt[kk], cum.segA[kk], cum.segNZ[kk], cum.segPure[kk],
				float64(cum.segNZ[kk])/float64(cum.segCnt[kk]), float64(cum.segPure[kk])/float64(cum.segCnt[kk]), th)
		}
	}
}
