// Second census program: for every odd composite n <= X, decide L2-(n) != 0 by evaluating Fiori–Shallue
// Theorem 16 exactly (gcds in 64-bit with bits.Mul64 reductions, products in uint64 with overflow
// fallback to math/big). Written independently of the first census program.
// Statement numbers in the comments of this file are those of an earlier working draft: its Lemma 2 and
// Theorem 3 are Lemma 2.3 and Theorem 2.4 of the paper.
// Also evaluates, per n: Lemma 2's characterisation of u_p > 0, v_p > 0 (compared with the gcds),
// Theorem 3's criterion (compared with the exact value), three must-fail controls, the Theorem 7
// families for k = 1, 2, 3 with their control, Corollary 4.4 and the key step of Theorem 6.
// Writes counts only.
package main

import (
	"flag"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"os"
	"sort"
	"sync"
)

const maxF = 12

func gcd(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// sqm1 returns (x^2 - 1) mod m for 0 <= x < m, m >= 1.
func sqm1(x, m uint64) uint64 {
	if m == 1 {
		return 0
	}
	hi, lo := bits.Mul64(x, x)
	_, r := bits.Div64(hi, lo, m)
	if r == 0 {
		return m - 1
	}
	return r - 1
}

func oddPart(x uint64) uint64 {
	if x == 0 {
		return 0
	}
	return x >> uint(bits.TrailingZeros64(x))
}

func v2(x uint64) int { return bits.TrailingZeros64(x) }

// per-checkpoint-bucket tallies
type tally struct {
	oddComp, nz             uint64
	comp12, nz12, prime12   [12]uint64
	parityCancel, sqA       uint64 // (a) holds and L = 0: non-squares, squares
	critMismatch            uint64 // Theorem 3 criterion vs exact FS16
	lemmaMismatch           uint64 // Lemma 2 booleans vs gcds, counted per (n,p)
	negOrOdd                uint64 // P1 - P2 negative or odd (must be 0)
	ctlNoB, ctlReport, ctlNm1 uint64 // controls: disagreements with exact
	fam, famNz, famCtl, famCtlZero [3]uint64
	c44, c44zero            uint64
	keyPairs, keyFail, keyCtlFail uint64
	sqTotal, sqNz           uint64
	bigFallback             uint64
}

func (t *tally) add(o *tally) {
	t.oddComp += o.oddComp
	t.nz += o.nz
	for i := 0; i < 12; i++ {
		t.comp12[i] += o.comp12[i]
		t.nz12[i] += o.nz12[i]
		t.prime12[i] += o.prime12[i]
	}
	t.parityCancel += o.parityCancel
	t.sqA += o.sqA
	t.critMismatch += o.critMismatch
	t.lemmaMismatch += o.lemmaMismatch
	t.negOrOdd += o.negOrOdd
	t.ctlNoB += o.ctlNoB
	t.ctlReport += o.ctlReport
	t.ctlNm1 += o.ctlNm1
	for k := 0; k < 3; k++ {
		t.fam[k] += o.fam[k]
		t.famNz[k] += o.famNz[k]
		t.famCtl[k] += o.famCtl[k]
		t.famCtlZero[k] += o.famCtlZero[k]
	}
	t.c44 += o.c44
	t.c44zero += o.c44zero
	t.keyPairs += o.keyPairs
	t.keyFail += o.keyFail
	t.keyCtlFail += o.keyCtlFail
	t.sqTotal += o.sqTotal
	t.sqNz += o.sqNz
	t.bigFallback += o.bigFallback
}

var Qk = [3][]uint64{{5}, {5, 7}, {5, 7, 11}}

func inPk(p uint64, k int) bool {
	if p == 61 {
		return false
	}
	if p%4 == 1 {
		return true
	}
	for _, l := range Qk[k] {
		if p%l == 1 || p%l == l-1 {
			return true
		}
	}
	return false
}

type smallRec struct {
	n          uint64
	lm, lp     string
}

func isqrt(x uint64) uint64 {
	r := uint64(math.Sqrt(float64(x)))
	for r > 0 && r*r > x {
		r--
	}
	for (r+1)*(r+1) <= x {
		r++
	}
	return r
}

func main() {
	X := flag.Uint64("X", 1000000, "upper limit")
	threads := flag.Int("t", 8, "threads")
	seg := flag.Uint64("seg", 1<<18, "odd numbers per segment")
	small := flag.Uint64("small", 3001, "write exact L-, L+ (FS Thm 16, 12) for odd n <= small")
	out := flag.String("o", "census", "output prefix")
	bigEvery := flag.Uint64("bigcheck", 100003, "cross-check the gcds against math/big at n = 1 mod this")
	flag.Parse()

	var cps []uint64
	for c := uint64(1000); c <= *X; c *= 10 {
		cps = append(cps, c)
	}
	for _, c := range []uint64{1201, 3001, 2000000000, 5000000000, 20000000000} {
		if c <= *X {
			cps = append(cps, c)
		}
	}
	cps = append(cps, *X)
	sort.Slice(cps, func(i, j int) bool { return cps[i] < cps[j] })
	var uniq []uint64
	for _, c := range cps {
		if len(uniq) == 0 || uniq[len(uniq)-1] != c {
			uniq = append(uniq, c)
		}
	}
	cps = uniq
	nb := len(cps)
	bucket := func(n uint64) int { return sort.Search(nb, func(i int) bool { return cps[i] >= n }) }

	// primes up to sqrt(X)
	sq := isqrt(*X) + 1
	sieve := make([]bool, sq+1)
	var primes []uint64
	for i := uint64(2); i <= sq; i++ {
		if !sieve[i] {
			if i > 2 {
				primes = append(primes, i)
			}
			for j := i * i; j <= sq; j += i {
				sieve[j] = true
			}
		}
	}

	total := make([]tally, nb)
	var tmu sync.Mutex
	var smallRecs []smallRec
	var bigChecks, bigBad uint64
	nSeg := ((*X-1)/2 + *seg - 1) / *seg // odd n = 2i+1, i in [1, (X-1)/2]
	segCh := make(chan uint64, 64)
	var wg sync.WaitGroup
	for w := 0; w < *threads; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			loc := make([]tally, nb)
			rem := make([]uint64, *seg)
			nf := make([]uint8, *seg)
			fp := make([]uint64, *seg*maxF)
			fe := make([]uint8, *seg*maxF)
			P1b, P2b, tb := new(big.Int), new(big.Int), new(big.Int)
			var mySmall []smallRec
			var myBC, myBB uint64
			for s := range segCh {
				i0 := s * *seg // index i: n = 2i+1
				if i0 == 0 {
					i0 = 1
				}
				i1 := (s + 1) * *seg
				if i1 > (*X-1)/2+1 {
					i1 = (*X-1)/2 + 1
				}
				lo := 2*i0 + 1
				hi := 2*(i1-1) + 1
				cnt := i1 - i0
				for j := uint64(0); j < cnt; j++ {
					rem[j] = lo + 2*j
					nf[j] = 0
				}
				for _, p := range primes {
					if p*p > hi {
						break
					}
					// first odd multiple of p >= lo
					m := (lo + p - 1) / p * p
					if m%2 == 0 {
						m += p
					}
					for ; m <= hi; m += 2 * p {
						j := (m - lo) / 2
						e := uint8(0)
						for rem[j]%p == 0 {
							rem[j] /= p
							e++
						}
						k := uint64(nf[j])
						fp[j*maxF+k] = p
						fe[j*maxF+k] = e
						nf[j]++
					}
				}
				for j := uint64(0); j < cnt; j++ {
					n := lo + 2*j
					if rem[j] > 1 {
						k := uint64(nf[j])
						fp[j*maxF+k] = rem[j]
						fe[j*maxF+k] = 1
						nf[j]++
					}
					b := bucket(n)
					t := &loc[b]
					if nf[j] == 1 && fe[j*maxF] == 1 { // prime
						t.prime12[n%12]++
						continue
					}
					t.oddComp++
					t.comp12[n%12]++
					s2 := v2(n - 1)
					// exact FS Theorem 16
					var P1, P2 uint64 = 1, 1
					neg := false
					ovf := false
					allA := true      // (a) via gcds
					var nO, nOv, nOfree int
					allA2 := true // (a) via Lemma 2 booleans
					var nOv2, nOfree2 int
					allV := true                  // report's reading control
					ctlA, ctlFree, ctlOv := true, 0, 0 // n-1 in place of n+1 control
					isSq := true
					fam61 := false
					famOK := [3]bool{true, true, true}
					keyN := n%12 == 1
					var uu, vv [maxF]uint64
					var odd [maxF]bool
					nfj := int(nf[j])
					for k := 0; k < nfj; k++ {
						p := fp[j*maxF+uint64(k)]
						r := fe[j*maxF+uint64(k)]
						a := gcd(n-1, p-1)
						A := gcd(p-1, sqm1(n%(p-1), p-1))
						g := gcd(n-p, sqm1(p%(n-p), n-p))
						G := gcd(g, sqm1(n%g, g))
						if (n-1)%*bigEvery == 0 {
							myBC++
							bn := new(big.Int).SetUint64(n)
							bp := new(big.Int).SetUint64(p)
							one := big.NewInt(1)
							n2m1 := new(big.Int).Sub(new(big.Int).Mul(bn, bn), one)
							p2m1 := new(big.Int).Sub(new(big.Int).Mul(bp, bp), one)
							pm1 := new(big.Int).Sub(bp, one)
							nmp := new(big.Int).Sub(bn, bp)
							bA := new(big.Int).GCD(nil, nil, n2m1, pm1)
							bG := new(big.Int).GCD(nil, nil, new(big.Int).GCD(nil, nil, n2m1, p2m1), nmp)
							if bA.Uint64() != A || bG.Uint64() != G || A%a != 0 || G%a != 0 {
								myBB++
							}
						}
						u := (A - a) / 2
						v := (G - a) / 2
						uu[k], vv[k] = u, v
						odd[k] = r%2 == 1
						if odd[k] {
							isSq = false
						}
						// Lemma 2 booleans
						e := v2(p - 1)
						uL := e > s2 || oddPart(gcd(n+1, p-1)) > 1
						vL := e == s2 || oddPart(gcd(n+1, p+1)) > 1
						if uL != (u > 0) {
							t.lemmaMismatch++
						}
						if vL != (v > 0) {
							t.lemmaMismatch++
						}
						if !(u > 0 || v > 0) {
							allA = false
						}
						if !(uL || vL) {
							allA2 = false
						}
						if !(v > 0) {
							allV = false
						}
						uC := e > s2 || oddPart(gcd(n-1, p-1)) > 1
						vC := e == s2 || oddPart(gcd(n-1, p+1)) > 1
						if !(uC || vC) {
							ctlA = false
						}
						if odd[k] {
							nO++
							if v > 0 {
								nOv++
							}
							if u > 0 && v > 0 {
								nOfree++
							}
							if vL {
								nOv2++
							}
							if uL && vL {
								nOfree2++
							}
							if vC {
								ctlOv++
							}
							if uC && vC {
								ctlFree++
							}
						}
						// products
						if !ovf {
							h, l := bits.Mul64(P1, u+v)
							if h != 0 {
								ovf = true
							}
							P1 = l
							var f uint64
							if odd[k] {
								if u >= v {
									f = u - v
								} else {
									f = v - u
									neg = !neg
								}
							} else {
								f = u + v
							}
							h, l = bits.Mul64(P2, f)
							if h != 0 {
								ovf = true
							}
							P2 = l
						}
						// families
						if p == 61 {
							if r == 1 {
								fam61 = true
							}
						} else {
							for kk := 0; kk < 3; kk++ {
								if !inPk(p, kk) {
									famOK[kk] = false
								}
							}
						}
						// key step of Theorem 6 (universal form) is evaluated after nonzero is known
						_ = keyN
					}
					var nonzero, nonneg, even bool
					if !ovf {
						if P2 == 0 {
							nonzero, nonneg, even = P1 != 0, true, P1%2 == 0
						} else if neg {
							nonzero, nonneg, even = true, true, (P1+P2)%2 == 0
						} else {
							nonzero, nonneg, even = P1 != P2, P1 >= P2, (P1-P2)%2 == 0
						}
					} else {
						t.bigFallback++
						P1b.SetInt64(1)
						P2b.SetInt64(1)
						for k := 0; k < nfj; k++ {
							P1b.Mul(P1b, tb.SetUint64(uu[k]+vv[k]))
							if odd[k] {
								tb.SetUint64(uu[k])
								tb.Sub(tb, new(big.Int).SetUint64(vv[k]))
								P2b.Mul(P2b, tb)
							} else {
								P2b.Mul(P2b, tb.SetUint64(uu[k]+vv[k]))
							}
						}
						d := new(big.Int).Sub(P1b, P2b)
						nonzero, nonneg, even = d.Sign() != 0, d.Sign() >= 0, d.Bit(0) == 0
					}
					if !nonneg || !even {
						t.negOrOdd++
					}
					if nonzero {
						t.nz++
						t.nz12[n%12]++
					}
					crit := allA2 && nO > 0 && (nOfree2 > 0 || nOv2%2 == 1)
					if crit != nonzero {
						t.critMismatch++
					}
					critG := allA && nO > 0 && (nOfree > 0 || nOv%2 == 1)
					if critG != nonzero {
						t.critMismatch++
					}
					if allA && !nonzero {
						if isSq {
							t.sqA++
						} else {
							t.parityCancel++
						}
					}
					if allA != nonzero {
						t.ctlNoB++
					}
					if allV != nonzero {
						t.ctlReport++
					}
					ctl := ctlA && nO > 0 && (ctlFree > 0 || ctlOv%2 == 1)
					if ctl != nonzero {
						t.ctlNm1++
					}
					if isSq {
						t.sqTotal++
						if nonzero {
							t.sqNz++
						}
					}
					// Theorem 7 families
					for kk := 0; kk < 3; kk++ {
						cong := n%24 == 13
						for _, l := range Qk[kk] {
							if n%l != l-1 {
								cong = false
							}
						}
						if !cong || !famOK[kk] {
							continue
						}
						if fam61 {
							t.fam[kk]++
							if nonzero {
								t.famNz[kk]++
							}
						} else if n%61 != 0 {
							t.famCtl[kk]++
							if !nonzero {
								t.famCtlZero[kk]++
							}
						}
					}
					// Corollary 4.4
					if n%12 == 1 && n%7 == 0 {
						t.c44++
						if !nonzero {
							t.c44zero++
						}
					}
					// key step of Theorem 6: n = 1 (12), L != 0, p | n, p = 3 (4) => a prime >= 5 divides gcd(n+1, p^2-1)
					if n%12 == 1 && nonzero {
						for k := 0; k < nfj; k++ {
							p := fp[j*maxF+uint64(k)]
							if p%4 != 3 {
								continue
							}
							t.keyPairs++
							g1 := gcd(n+1, p-1)
							g2 := gcd(n+1, p+1)
							strip := func(x uint64) uint64 {
								x = oddPart(x)
								for x%3 == 0 {
									x /= 3
								}
								return x
							}
							if strip(g1) == 1 && strip(g2) == 1 {
								t.keyFail++
							}
							h1 := gcd(n-1, p-1)
							h2 := gcd(n-1, p+1)
							if strip(h1) == 1 && strip(h2) == 1 {
								t.keyCtlFail++
							}
						}
					}
					if n <= *small {
						// exact values: L- from Thm 16 and L+ from Thm 12, with math/big
						b1, b2 := big.NewInt(1), big.NewInt(1)
						c1, c2 := big.NewInt(1), big.NewInt(1)
						for k := 0; k < nfj; k++ {
							p := fp[j*maxF+uint64(k)]
							a := gcd(n-1, p-1)
							pp := gcd(n-1, sqm1(p%(n-1), n-1)) // gcd(n-1, p^2-1)
							lpp := new(big.Int).SetUint64((a*a - a) / 2)
							lpm := new(big.Int).SetUint64((pp - a) / 2)
							u := new(big.Int).SetUint64(uu[k])
							v := new(big.Int).SetUint64(vv[k])
							b1.Mul(b1, new(big.Int).Add(u, v))
							c1.Mul(c1, new(big.Int).Add(lpp, lpm))
							if odd[k] {
								b2.Mul(b2, new(big.Int).Sub(u, v))
								c2.Mul(c2, new(big.Int).Sub(lpp, lpm))
							} else {
								b2.Mul(b2, new(big.Int).Add(u, v))
								c2.Mul(c2, new(big.Int).Add(lpp, lpm))
							}
						}
						lm := new(big.Int).Rsh(new(big.Int).Sub(b1, b2), 1)
						lp := new(big.Int).Rsh(new(big.Int).Add(c1, c2), 1)
						mySmall = append(mySmall, smallRec{n, lm.String(), lp.String()})
					}
				}
			}
			tmu.Lock()
			for b := 0; b < nb; b++ {
				total[b].add(&loc[b])
			}
			smallRecs = append(smallRecs, mySmall...)
			bigChecks += myBC
			bigBad += myBB
			tmu.Unlock()
		}()
	}
	for s := uint64(0); s < nSeg; s++ {
		segCh <- s
	}
	close(segCh)
	wg.Wait()

	// cumulative output
	f, err := os.Create(*out + "-summary.tsv")
	if err != nil {
		panic(err)
	}
	defer f.Close()
	fmt.Fprintln(f, "x\toddComp\tV_nz\tZ\tZ_over_x\tcomp1\tnz1\tfrac1\tparityCancel\tsqA\tcritMismatch\tlemmaMismatch\tnegOrOdd\tctlNoB\tctlReport\tctlNm1\tpi_12_1\tsqTotal\tsqNz\tc44\tc44zero\tkeyPairs\tkeyFail\tkeyCtlFail\tfam1\tfam1nz\tfam2\tfam2nz\tfam3\tfam3nz\tctl1\tctl1zero\tctl2\tctl2zero\tctl3\tctl3zero\tbigFallback\tcomp12\tnz12")
	var c tally
	for b := 0; b < nb; b++ {
		c.add(&total[b])
		x := cps[b]
		z := c.oddComp - c.nz
		fr := 0.0
		if c.comp12[1] > 0 {
			fr = float64(c.nz12[1]) / float64(c.comp12[1])
		}
		fmt.Fprintf(f, "%d\t%d\t%d\t%d\t%.4f\t%d\t%d\t%.4f\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%v\t%v\n",
			x, c.oddComp, c.nz, z, float64(z)/float64(x), c.comp12[1], c.nz12[1], fr, c.parityCancel, c.sqA,
			c.critMismatch, c.lemmaMismatch, c.negOrOdd, c.ctlNoB, c.ctlReport, c.ctlNm1, c.prime12[1], c.sqTotal, c.sqNz,
			c.c44, c.c44zero, c.keyPairs, c.keyFail, c.keyCtlFail,
			c.fam[0], c.famNz[0], c.fam[1], c.famNz[1], c.fam[2], c.famNz[2],
			c.famCtl[0], c.famCtlZero[0], c.famCtl[1], c.famCtlZero[1], c.famCtl[2], c.famCtlZero[2], c.bigFallback,
			c.comp12, c.nz12)
	}
	sort.Slice(smallRecs, func(i, j int) bool { return smallRecs[i].n < smallRecs[j].n })
	g, err := os.Create(*out + "-small.tsv")
	if err != nil {
		panic(err)
	}
	defer g.Close()
	fmt.Fprintln(g, "n\tLminus_FS16\tLplus_FS12")
	for _, r := range smallRecs {
		fmt.Fprintf(g, "%d\t%s\t%s\n", r.n, r.lm, r.lp)
	}
	fmt.Printf("X=%d bigChecks=%d bigBad=%d\n", *X, bigChecks, bigBad)
}
