// Independent census: written from the definitions in the paper
// (Theorem 2.1 = FS Thm 16, Lemma 2.3, Theorem 2.4) and an earlier working draft,
// without reading the program in ../tallies/.
//
// For every odd composite n <= N it computes L2-(n) exactly from FS Theorem 16
// (int64 with an overflow guard, and math/big on every n = 0 mod 97), the
// criterion of Theorem 2.4 via Lemma 2.3, and for composite n = 1 (mod 12):
//   - V1 and the Table-1 parity column,
//   - M1r: per-prime failure calibration (p >= 100, cofactor >= max(p,1000)),
//     model (1-2^{1-s}) prod_{l in Q(n), 5<=l<=(p+1)/2} (1-2/(l-1)), control with
//     the primes >= 5 of n-1 in place of Q(n),
//   - M2: share of (a)-numbers that need a rescuer l > y,
//   - M3p: s = 2 patterns Q(n) cap {5,7,11,13},
//   - the lower-bound family of the earlier working draft (its Lemma 2) in its general form, for w = 5,7,11,13.
// Controls that must fail: criterion without (b); criterion with n-1 for n+1;
// family without the free prime.
package main

import (
	"flag"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"os"
)

var spf []uint32

func sieve(m int) {
	spf = make([]uint32, m+1)
	for i := 2; i <= m; i++ {
		if spf[i] == 0 {
			for j := i; j <= m; j += i {
				if spf[j] == 0 {
					spf[j] = uint32(i)
				}
			}
		}
	}
}

type pe struct {
	p uint64
	e int
}

func factor(n uint64, buf []pe) []pe {
	buf = buf[:0]
	for n > 1 {
		p := uint64(spf[n])
		e := 0
		for n%p == 0 {
			n /= p
			e++
		}
		buf = append(buf, pe{p, e})
	}
	return buf
}

func gcd(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func v2(x uint64) int { return bits.TrailingZeros64(x) }

// mulChk multiplies int64s with an overflow guard (|product| must stay < 2^63).
func mulChk(a, b int64) int64 {
	neg := (a < 0) != (b < 0)
	ua, ub := uint64(a), uint64(b)
	if a < 0 {
		ua = uint64(-a)
	}
	if b < 0 {
		ub = uint64(-b)
	}
	hi, lo := bits.Mul64(ua, ub)
	if hi != 0 || lo >= 1<<63 {
		fmt.Fprintln(os.Stderr, "overflow", a, b)
		os.Exit(3)
	}
	if neg {
		return -int64(lo)
	}
	return int64(lo)
}

var ys = []uint64{5, 7, 13, 31, 101, 1009, 10007, 100003}

type tally struct {
	oddComp, mism, mismNoB, mismNm1, lemmaMism, zcount int64
	c1comp, c1a, c1nz                                    int64
	parNonSq, parSq                                      int64
	bigChecks, bigMism                                   int64
	// M1r calibration
	binN, binF   [10]int64
	binM         [10]float64
	cbinN, cbinF [10]int64
	cbinM        [10]float64
	// M2
	needGT [8]int64
	// M3p
	m3cnt, m3a, m3nz [16]int64
	// family
	famN, famZ, famCtlN, famCtlZ [4]int64
}

func main() {
	N := flag.Uint64("N", 10000000, "upper limit")
	flag.Parse()
	sieve(int(*N) + 2)
	var T tally
	fn := make([]pe, 0, 32)
	fp := make([]pe, 0, 32)
	fm := make([]pe, 0, 32)
	// family data: w = 5,7,11,13; Q = primes in [5,w]; q = 61 (least prime = 21 mod 40 above w)
	famQ := [][]uint64{{5}, {5, 7}, {5, 7, 11}, {5, 7, 11, 13}}
	const famq = 61
	next := uint64(1000000)
	for n := uint64(9); n <= *N; n += 2 {
		if spf[n] != uint32(n) {
			T.oddComp++
			fn = factor(n, fn)
			fp = factor(n+1, fp)
			fm = factor(n-1, fm)
			s := v2(n - 1)
			n2m1 := (n - 1) * (n + 1) // < 2^64 for n < 2^32
			prodAll, prodEO := int64(1), int64(1)
			allA, allAnm1 := true, true
			freeO, freeOnm1 := false, false
			cntVO, cntVOnm1 := 0, 0
			var bigAll, bigEO *big.Int
			doBig := n%97 == 0
			if doBig {
				bigAll, bigEO = big.NewInt(1), big.NewInt(1)
			}
			isSq := true
			isC1 := n%12 == 1
			var cutNeed uint64 // max over 2-adically failing p of least rescuer (M2)
			cutImpossible := false
			for _, f := range fn {
				p := f.p
				if f.e%2 == 1 {
					isSq = false
				}
				a := gcd(n-1, p-1)
				A := gcd(n2m1, p-1)
				G := gcd(gcd(n2m1, p*p-1), n-p)
				u := int64(A-a) / 2
				v := int64(G-a) / 2
				prodAll = mulChk(prodAll, u+v)
				if f.e%2 == 0 {
					prodEO = mulChk(prodEO, u+v)
				} else {
					prodEO = mulChk(prodEO, u-v)
				}
				if doBig {
					bigAll.Mul(bigAll, big.NewInt(u+v))
					if f.e%2 == 0 {
						bigEO.Mul(bigEO, big.NewInt(u+v))
					} else {
						bigEO.Mul(bigEO, big.NewInt(u-v))
					}
				}
				e2 := v2(p - 1)
				// Lemma 2.3 with Q = odd primes of n+1
				uPos, vPos := e2 > s, e2 == s
				for _, g := range fp {
					l := g.p
					if l == 2 {
						continue
					}
					if (p-1)%l == 0 {
						uPos = true
					}
					if (p+1)%l == 0 {
						vPos = true
					}
				}
				if uPos != (u > 0) || vPos != (v > 0) {
					T.lemmaMism++
				}
				if !(uPos || vPos) {
					allA = false
				}
				if f.e%2 == 1 {
					if uPos && vPos {
						freeO = true
					}
					if vPos {
						cntVO++
					}
				}
				// control: odd primes of n-1 in place of n+1
				uC, vC := e2 > s, e2 == s
				for _, g := range fm {
					l := g.p
					if l == 2 {
						continue
					}
					if (p-1)%l == 0 {
						uC = true
					}
					if (p+1)%l == 0 {
						vC = true
					}
				}
				if !(uC || vC) {
					allAnm1 = false
				}
				if f.e%2 == 1 {
					if uC && vC {
						freeOnm1 = true
					}
					if vC {
						cntVOnm1++
					}
				}
				if isC1 && e2 < s {
					// least rescuer l in Q(n) (odd primes of n+1, l >= 5) with l | p^2-1
					best := uint64(0)
					for _, g := range fp {
						l := g.p
						if l < 5 {
							continue
						}
						if (p-1)%l == 0 || (p+1)%l == 0 {
							if best == 0 || l < best {
								best = l
							}
						}
					}
					if best == 0 {
						cutImpossible = true
					} else if best > cutNeed {
						cutNeed = best
					}
				}
			}
			// FS Thm 16: L = (prodAll - prodEO)/2
			diff := prodAll - prodEO
			if diff%2 != 0 || diff < 0 {
				fmt.Fprintln(os.Stderr, "odd or negative difference at", n)
				os.Exit(4)
			}
			Lm := diff / 2
			if doBig {
				T.bigChecks++
				d := new(big.Int).Sub(bigAll, bigEO)
				d.Rsh(d, 1)
				if d.Cmp(big.NewInt(Lm)) != 0 {
					T.bigMism++
				}
			}
			nz := Lm != 0
			if !nz {
				T.zcount++
			}
			crit := allA && (freeO || cntVO%2 == 1)
			if crit != nz {
				T.mism++
			}
			if allA != nz {
				T.mismNoB++
			}
			critC := allAnm1 && (freeOnm1 || cntVOnm1%2 == 1)
			if critC != nz {
				T.mismNm1++
			}
			if allA && !nz {
				if isSq {
					T.parSq++
				} else {
					T.parNonSq++
				}
			}
			if isC1 {
				T.c1comp++
				if allA {
					T.c1a++
					if cutImpossible {
						fmt.Fprintln(os.Stderr, "inconsistent (a) at", n)
						os.Exit(5)
					}
					for i, y := range ys {
						if cutNeed > y {
							T.needGT[i]++
						}
					}
				}
				if nz {
					T.c1nz++
				}
				// M1r calibration
				for _, f := range fn {
					p := f.p
					if p < 100 {
						continue
					}
					pe := uint64(1)
					for i := 0; i < f.e; i++ {
						pe *= p
					}
					cof := n / pe
					lim := p
					if lim < 1000 {
						lim = 1000
					}
					if cof < lim {
						continue
					}
					a := gcd(n-1, p-1)
					A := gcd(n2m1, p-1)
					G := gcd(gcd(n2m1, p*p-1), n-p)
					fail := A == a && G == a
					model := 1 - math.Pow(2, float64(1-s))
					for _, g := range fp {
						l := g.p
						if l >= 5 && l <= (p+1)/2 {
							model *= 1 - 2/float64(l-1)
						}
					}
					ctl := 1 - math.Pow(2, float64(1-s))
					for _, g := range fm {
						l := g.p
						if l >= 5 && l <= (p+1)/2 {
							ctl *= 1 - 2/float64(l-1)
						}
					}
					b := int(model * 10)
					if b > 9 {
						b = 9
					}
					cb := int(ctl * 10)
					if cb > 9 {
						cb = 9
					}
					T.binN[b]++
					T.binM[b] += model
					T.cbinN[cb]++
					T.cbinM[cb] += ctl
					if fail {
						T.binF[b]++
						T.cbinF[cb]++
					}
				}
				// M3p
				if s == 2 {
					mask := 0
					for _, g := range fp {
						switch g.p {
						case 5:
							mask |= 1
						case 7:
							mask |= 2
						case 11:
							mask |= 4
						case 13:
							mask |= 8
						}
					}
					T.m3cnt[mask]++
					if allA {
						T.m3a[mask]++
					}
					if nz {
						T.m3nz[mask]++
					}
				}
				// family of the earlier working draft's Lemma 2, general form: n = 13 (24), n = -1 mod every l in Q,
				// 61 || n, every other prime factor p in P (p = 1 mod 4, or p = +-1 mod some l in Q)
				if n%24 == 13 {
					for k, Q := range famQ {
						ok := true
						for _, l := range Q {
							if (n+1)%l != 0 {
								ok = false
								break
							}
						}
						if !ok {
							continue
						}
						q61 := 0
						allP := true
						for _, f := range fn {
							p := f.p
							if p == famq {
								q61 = f.e
								continue
							}
							inP := p%4 == 1
							for _, l := range Q {
								if p%l == 1 || p%l == l-1 {
									inP = true
								}
								if p == l {
									inP = false // p | M is excluded (cannot occur here anyway)
								}
							}
							if p == 2 || p == 3 {
								inP = false
							}
							if !inP {
								allP = false
							}
						}
						if !allP {
							continue
						}
						if q61 == 1 {
							T.famN[k]++
							if !nz {
								T.famZ[k]++
							}
						} else if q61 == 0 {
							// control: same conditions, no free prime
							T.famCtlN[k]++
							if !nz {
								T.famCtlZ[k]++
							}
						}
					}
				}
			}
		}
		if n == next-1 {
			report(next, &T)
			next *= 10
		}
	}
}

func report(x uint64, T *tally) {
	L := math.Log(math.Log(float64(x)))
	fmt.Printf("== x = %d (L = %.4f)\n", x, L)
	fmt.Printf("E: odd composites %d, Z %d, criterion vs FS Thm 16 mismatches %d, Lemma 2.3 mismatches %d\n", T.oddComp, T.zcount, T.mism, T.lemmaMism)
	fmt.Printf("E: big checks %d, mismatches %d\n", T.bigChecks, T.bigMism)
	fmt.Printf("E-control (must be > 0): without (b) %d; n-1 for n+1 %d\n", T.mismNoB, T.mismNm1)
	fmt.Printf("T1: class-1 composites %d, (a) %d, V1 %d, parity nonsq %d (sq %d)\n", T.c1comp, T.c1a, T.c1nz, T.parNonSq, T.parSq)
	fmt.Println("M1r: bin  pairs  observed  mean-model  |  ctl pairs  observed  mean-ctl")
	for b := 0; b < 10; b++ {
		o, m, co, cm := 0.0, 0.0, 0.0, 0.0
		if T.binN[b] > 0 {
			o = float64(T.binF[b]) / float64(T.binN[b])
			m = T.binM[b] / float64(T.binN[b])
		}
		if T.cbinN[b] > 0 {
			co = float64(T.cbinF[b]) / float64(T.cbinN[b])
			cm = T.cbinM[b] / float64(T.cbinN[b])
		}
		fmt.Printf("M1r: [%.1f,%.1f)  %d  %.5f  %.5f  |  %d  %.5f  %.5f\n", float64(b)/10, float64(b+1)/10, T.binN[b], o, m, T.cbinN[b], co, cm)
	}
	fmt.Print("M2: share of (a) needing a rescuer > y:")
	for i, y := range ys {
		fmt.Printf("  y=%d: %.6f (%d)", y, float64(T.needGT[i])/float64(T.c1a), T.needGT[i])
	}
	fmt.Println()
	fmt.Println("M3p: mask count (a) nz nz-frac thetaR")
	sw, swx, swy, swxx, swxy := 0.0, 0.0, 0.0, 0.0, 0.0
	for m := 0; m < 16; m++ {
		th := 0.5
		for i, l := range []float64{5, 7, 11, 13} {
			if m&(1<<i) != 0 {
				th *= 1 - 2/(l-1)
			}
		}
		fr := 0.0
		if T.m3cnt[m] > 0 {
			fr = float64(T.m3nz[m]) / float64(T.m3cnt[m])
		}
		fmt.Printf("M3p: %2d %d %d %d %.5f %.5f\n", m, T.m3cnt[m], T.m3a[m], T.m3nz[m], fr, th)
		if T.m3cnt[m] >= 1000 && T.m3nz[m] > 0 {
			w := float64(T.m3cnt[m])
			y := math.Log(fr)
			sw += w
			swx += w * th
			swy += w * y
			swxx += w * th * th
			swxy += w * th * y
		}
	}
	slope := (sw*swxy - swx*swy) / (sw*swxx - swx*swx)
	fmt.Printf("M3p: weighted LS slope (count-weighted, patterns >= 1000): %.4f\n", slope)
	for k := 0; k < 4; k++ {
		fmt.Printf("FAM w-index %d: members %d zeros %d | control (61 not dividing n) members %d zeros %d\n", k, T.famN[k], T.famZ[k], T.famCtlN[k], T.famCtlZ[k])
	}
}
