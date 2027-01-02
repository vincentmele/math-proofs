// Checks of the theorem "(iii*) <=> PW's conditions hold for some lift modulo every multiple of m
// (<=> modulo M0)", and of its parts.  Residue conditions on classes only: no pseudoprime, Carmichael number or
// candidate n is searched for or tested (no a^n mod n is computed anywhere).
package main

import (
	"flag"
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"sort"
	"strings"
	"time"
)

var failures = 0

func check(ok bool, format string, args ...interface{}) {
	if !ok {
		failures++
		fmt.Printf("FAIL: "+format+"\n", args...)
	}
}

func selftest(bases []uint64) {
	rng := rand.New(rand.NewSource(270))
	// mulmod against math/big, with products far above 2^64
	nbig := 0
	for i := 0; i < 200000; i++ {
		m := rng.Uint64()>>uint(rng.Intn(63)) | 1
		if i%3 == 0 {
			m = rng.Uint64() | 1<<63
		}
		a, b := rng.Uint64(), rng.Uint64()
		want := new(big.Int).Mul(new(big.Int).SetUint64(a%m), new(big.Int).SetUint64(b%m))
		if want.BitLen() > 64 {
			nbig++
		}
		want.Mod(want, new(big.Int).SetUint64(m))
		check(mulmod(a, b, m) == want.Uint64(), "mulmod %d %d %d", a, b, m)
	}
	fmt.Printf("selftest mulmod: 200000 random triples (%d with product > 2^64) agree with math/big\n", nbig)
	// Jacobi against math/big
	for i := 0; i < 200000; i++ {
		n := (rng.Uint64() >> uint(rng.Intn(60))) | 1
		a := rng.Uint64() >> uint(rng.Intn(60))
		check(jacobi(a, n) == big.Jacobi(new(big.Int).SetUint64(a), new(big.Int).SetUint64(n)), "jacobi %d %d", a, n)
	}
	fmt.Println("selftest jacobi: 200000 random pairs agree with math/big")
	// orders against the naive loop
	cnt := 0
	for _, a := range bases {
		for n := uint64(1); n <= 3000; n++ {
			if gcd(a, n) != 1 {
				continue
			}
			check(ord(a, n) == ordNaive(a, n), "ord %d %d", a, n)
			cnt++
		}
	}
	fmt.Printf("selftest ord: %d pairs (a in the base list, n <= 3000) agree with the naive order\n", cnt)
	// CRT
	for i := 0; i < 100000; i++ {
		m1, m2 := uint64(rng.Intn(5000)+1), uint64(rng.Intn(5000)+1)
		x := uint64(rng.Intn(1 << 30))
		y, L, ok := crt(x%m1, m1, x%m2, m2)
		check(ok && L == lcm(m1, m2) && y == x%L, "crt %d %d %d", x, m1, m2)
	}
	fmt.Println("selftest crt: 100000 random compatible systems solved")
	// Lemma 2.2: (a/n) depends only on n mod 4a (n odd, positive, coprime to a); control: mod 2a it does not
	for _, a := range bases {
		bad2a := 0
		for n := uint64(1); n <= 40000; n += 2 {
			if gcd(n, a) != 1 {
				continue
			}
			n0 := n % (4 * a)
			check(jacobi(a, n) == jacobi(a, n0), "Lemma 2.2 a=%d n=%d", a, n)
			n1 := n % (2 * a)
			if n1%2 == 1 && jacobi(a, n) != jacobi(a, n1) {
				bad2a++
			}
		}
		fmt.Printf("selftest Lemma 2.2, a=%d: (a/n) = (a/(n mod 4a)) for all odd n <= 40000 prime to a; control mod 2a: %d mismatches\n", a, bad2a)
	}
	// Lemma 2.3(a): ell_a(p) odd => (a/p) = 1
	np := 0
	for _, a := range bases {
		for p := uint64(3); p < 20000; p += 2 {
			if len(factor(p)) != 1 || factor(p)[0].e != 1 || a%p == 0 {
				continue
			}
			if ord(a, p)%2 == 1 {
				check(jacobi(a, p) == 1, "Lemma 2.3a a=%d p=%d", a, p)
				np++
			}
		}
	}
	fmt.Printf("selftest Lemma 2.3(a): %d (a, p) with ell_a(p) odd, all with (a/p) = 1\n", np)
}

// (iii) exact against the bounded search, and every positive answer of the exact procedure certified by an explicit
// witness checked from the definition with big integers.
func iiiCross(B *base, Mmax uint64, J uint64) {
	tot, exT, brT, bad, wit := 0, 0, 0, 0, 0
	for M := uint64(2); M <= Mmax; M += 2 {
		C := newMod(M)
		for rp := uint64(0); rp < M; rp += 2 {
			g := gcd(rp, M)
			if g%2 == 1 {
				continue
			}
			tot++
			ex := B.iiiExact(rp, C, g)
			br, _ := B.iiiBrute(rp, M, J)
			if ex {
				exT++
				k := B.witness(rp, C, g)
				if k != nil && B.checkWitness(k, rp, M) {
					wit++
				} else {
					check(false, "a=%d witness for %d mod %d", B.a, rp, M)
				}
			}
			if br {
				brT++
				if !ex {
					bad++
					check(false, "a=%d %d mod %d: bounded search finds a witness, exact says no", B.a, rp, M)
				}
			}
		}
	}
	controlNoW = true
	cdis := 0
	for M := uint64(2); M <= Mmax; M += 2 {
		C := newMod(M)
		for rp := uint64(0); rp < M; rp += 2 {
			g := gcd(rp, M)
			if g%2 == 1 {
				continue
			}
			br, _ := B.iiiBrute(rp, M, J)
			if br != B.iiiExact(rp, C, g) {
				cdis++
			}
		}
	}
	controlNoW = false
	fmt.Printf("a=%d (iii) control: the procedure with w = 1 only disagrees with the bounded search on %d classes [must be > 0 where a free prime matters]\n", B.a, cdis)
	fmt.Printf("a=%d (iii) cross-check, classes r mod M with gcd even, M <= %d: %d classes; exact true %d (witness built and verified: %d); bounded search (j < %d) true %d; bounded true & exact false: %d; exact true & bounded false: %d\n",
		B.a, Mmax, tot, exT, wit, J, brT, bad, exT-brT)
}

// coarsening: (i), (ii), (iii) at r'' mod M2 imply the same at r'' mod M1 for M1 | M2
func coarsen(bases []uint64, trials int) {
	rng := rand.New(rand.NewSource(2700))
	n, pass := 0, 0
	for i := 0; i < trials; i++ {
		B := newBase(bases[rng.Intn(len(bases))])
		M1 := uint64(rng.Intn(120) + 1)
		M2 := M1 * uint64(rng.Intn(12)+1)
		C1, C2 := newMod(M1), newMod(M2)
		rp := uint64(rng.Int63n(int64(M2)))
		E2 := B.eval(rp, C2)
		E1 := B.eval(rp%M1, C1)
		n++
		ok := (!E2.i || E1.i) && (!E2.ii || E1.ii) && (!E2.iii || E1.iii)
		check(ok, "coarsening a=%d %d mod %d -> mod %d", B.a, rp, M2, M1)
		if E2.i && E2.ii && E2.iii {
			pass++
		}
	}
	fmt.Printf("coarsening: %d random (base, r'' mod M2, M1 | M2), %d of them with (i)-(iii) at M2; each of (i), (ii), (iii) passes from M2 to M1 in every case\n", n, pass)
}

type cls struct{ r, m uint64 }

func (c cls) String() string { return fmt.Sprintf("%d mod %d", c.r, c.m) }

// The main census for one base.
func census(a uint64, Bm, Bfull, Bsimple, Bdrop, Tcons uint64) {
	B := newBase(a)
	t0 := time.Now()
	var nEven, nOdd, nA, nP, nPnotA, disSharp, disFull, disSimple, nFull, nSimple int
	var disOdd, nOddA, disFlat, exN, exOK int
	var c1dis []cls
	var dropEllDis, dropEDis []cls
	type kill struct {
		c      cls
		t, t0s uint64
	}
	var kills []kill
	consOK, consN, consStarN, consStarRun := 0, 0, 0, 0
	oddConsOK, oddConsN := 0, 0
	dropMaskDis := map[int][]cls{}
	nDrop := 0
	for m := uint64(1); m <= Bm; m++ {
		for r := uint64(0); r < m; r++ {
			g := gcd(r, m)
			C := newMod(m)
			P := B.eval(r, C)
			Pall := P.i && P.ii && P.iii
			var A bool
			var u, beta uint64
			if g%2 == 0 {
				nEven++
				A, u, beta = B.iiiStar(r, m)
			} else {
				nOdd++
				A = P.i && P.ii
			}
			if A {
				nA++
			}
			if Pall {
				nP++
			}
			// main test, modulus M0#, shortcut when (i)-(iii) fail at r mod m (coarsening)
			M0s := B.M0sharp(r, m, false, false)
			Cs := false
			if Pall {
				Cs, _, _ = B.someLift(r, m, M0s, 7)
			}
			if Cs != A {
				disSharp++
				check(false, "a=%d %d mod %d: (iii*)/(i)(ii) = %v but lift mod M0# = %d: %v", a, r, m, A, M0s, Cs)
			}
			if g%2 == 1 && A != Cs {
				disOdd++
			}
			if g%2 == 1 && A {
				nOddA++
			}
			if m <= Bfull {
				nFull++
				Cf, _, _ := B.someLift(r, m, M0s, 7)
				if Cf != Cs {
					disFull++
					check(false, "a=%d %d mod %d: full enumeration %v, shortcut %v", a, r, m, Cf, Cs)
				}
			}
			if m <= Bsimple {
				nSimple++
				M0 := B.M0ar(m) // the theorem's M0 = lcm(m, 2a^2(a-1))
				Cm := false
				var rpm uint64
				if Pall {
					Cm, rpm, _ = B.someLift(r, m, M0, 7)
				}
				if Cm && g%2 == 0 {
					// the recipe of Proposition B on this lift
					Cx := newMod(M0)
					gp := B.eval(rpm, Cx).g
					k := B.witness(rpm, Cx, gp)
					exN++
					if k != nil && B.checkWitness(k, rpm, M0) && B.extract(r, m, rpm, M0, k) {
						exOK++
					} else {
						check(false, "a=%d extraction failed for %d mod %d, lift %d mod %d", a, r, m, rpm, M0)
					}
				}
				if Cm != A {
					disSimple++
					check(false, "a=%d %d mod %d: A=%v, lift mod M0=%d: %v", a, r, m, A, M0, Cm)
				}
			}
			{
				Mf := B.M0flat(r, m)
				Cfl := false
				if Pall {
					Cfl, _, _ = B.someLift(r, m, Mf, 7)
				}
				if Cfl != A {
					disFlat++
					check(false, "a=%d %d mod %d: A=%v, lift mod M0flat=%d: %v", a, r, m, A, Mf, Cfl)
				}
			}
			// control 1: M = m, i.e. PW's conditions at the class itself
			if Pall != A {
				c1dis = append(c1dis, cls{r, m})
			}
			if Pall && !A {
				nPnotA++
				// controls 2, 3: M0# without ell, without the prime powers of E
				if ok, _, _ := B.someLift(r, m, B.M0sharp(r, m, true, false), 7); ok {
					dropEllDis = append(dropEllDis, cls{r, m})
				}
				if ok, _, _ := B.someLift(r, m, B.M0sharp(r, m, false, true), 7); ok {
					dropEDis = append(dropEDis, cls{r, m})
				}
				// least killing modulus t m
				T := M0s / m
				var tk uint64
				for t := uint64(1); t <= T; t++ {
					if ok, _, _ := B.someLift(r, m, t*m, 7); !ok {
						tk = t
						break
					}
				}
				check(tk != 0, "a=%d %s not killed up to M0#", a, cls{r, m})
				kills = append(kills, kill{cls{r, m}, tk, T})
			}
			// controls 4-6: drop one of (i), (ii), (iii) from the lift test (classes without the condition, small m)
			if !A && m <= Bdrop {
				nDrop++
				for _, mask := range []int{6, 5, 3} {
					if ok, _, _ := B.someLift(r, m, M0s, mask); ok {
						dropMaskDis[mask] = append(dropMaskDis[mask], cls{r, m})
					}
				}
			}
			// the construction of the "only if" direction, at M0# and at t m for t <= Tcons
			if A {
				Ms := []uint64{M0s}
				for t := uint64(2); t <= Tcons; t++ {
					Ms = append(Ms, t*m)
				}
				for _, M := range Ms {
					if g%2 == 0 {
						consN++
						ok, starOK := constructEven(B, r, m, u, beta, M)
						if ok {
							consOK++
						}
						if M <= 20000 {
							consStarRun++
						}
						if starOK {
							consStarN++
						}
					} else {
						oddConsN++
						if constructOdd(B, r, m, M) {
							oddConsOK++
						}
					}
				}
			}
		}
	}
	fmt.Printf("\n== a=%d: all classes r mod m, 1 <= m <= %d (%.1fs) ==\n", a, Bm, time.Since(t0).Seconds())
	fmt.Printf("classes: %d with g even, %d with g odd; condition A ((iii*) for g even, (i)&(ii) for g odd) holds for %d; (i)-(iii) at r mod m for %d\n", nEven, nOdd, nA, nP)
	fmt.Printf("MAIN  A <=> some lift mod M0# satisfies (i)-(iii): %d classes, %d disagreements (g odd: %d classes with A, %d disagreements)\n", nEven+nOdd, disSharp, nOddA, disOdd)
	fmt.Printf("FULL  m <= %d, every lift enumerated without the coarsening shortcut: %d classes, %d disagreements with the shortcut\n", Bfull, nFull, disFull)
	fmt.Printf("FLAT  A <=> some lift mod M0flat satisfies (i)-(iii): %d classes, %d disagreements\n", nEven+nOdd, disFlat)
	fmt.Printf("SIMPLE m <= %d, M0 = lcm(m, 2a^2(a-1)): %d classes, %d disagreements\n", Bsimple, nSimple, disSimple)
	fmt.Printf("EXTRACT g even, m <= %d: recipe of Proposition B (u, beta0 = k/G, beta by CRT) applied to the first good lift mod M0 and a witness: %d lifts, Definition 4.1 verified for %d\n", Bsimple, exN, exOK)
	fmt.Printf("ONLY-IF construction (g even, n0 = G N): %d (class, M) pairs, (i)-(iii) at n0 mod M with witness n0 in %d; (iii*) at n0 mod M tested for the %d pairs with M <= 20000, true in %d\n", consN, consOK, consStarRun, consStarN)
	fmt.Printf("ONLY-IF construction (g odd, r' = g N): %d (class, M) pairs, (i)-(iii) in %d\n", oddConsN, oddConsOK)
	fmt.Printf("CONTROL M = m (PW's conditions on the class itself): %d disagreements with A [must be > 0 where PW fails]: %s\n", len(c1dis), first(c1dis, 8))
	fmt.Printf("CONTROL M0# without ell: %d of %d classes with (i)-(iii) and not A still have a good lift: %s\n", len(dropEllDis), nPnotA, first(dropEllDis, 8))
	fmt.Printf("CONTROL M0# without the powers of E: %d of %d: %s\n", len(dropEDis), nPnotA, first(dropEDis, 8))
	for _, mask := range []int{6, 5, 3} {
		name := map[int]string{6: "(i)", 5: "(ii)", 3: "(iii)"}[mask]
		fmt.Printf("CONTROL lift test without %s, classes without A, m <= %d: %d of %d have a lift mod M0# with the other two: %s\n", name, Bdrop, len(dropMaskDis[mask]), nDrop, first(dropMaskDis[mask], 6))
	}
	// least killing multiple
	eq, less, div := 0, 0, 0
	hist := map[string]int{}
	for _, k := range kills {
		if k.t == k.t0s {
			eq++
		} else {
			less++
		}
		if k.t != 0 && k.t0s%k.t == 0 {
			div++
		}
		hist[fmt.Sprintf("%d/%d", k.t, k.t0s)]++
	}
	fmt.Printf("KILL  classes with (i)-(iii) and not A: %d; least t with every lift mod t m failing: t = M0#/m for %d, t < M0#/m for %d; t | M0#/m for %d\n", len(kills), eq, less, div)
	var keys []string
	for k := range hist {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	var parts []string
	for _, k := range keys {
		parts = append(parts, fmt.Sprintf("%s:%d", k, hist[k]))
	}
	fmt.Printf("KILL  (least t)/(M0#/m) : count  %s\n", strings.Join(parts, "  "))
	for i, k := range kills {
		if i < 12 {
			fmt.Printf("      %s: least t = %d, M0#/m = %d, M0/m = %d\n", k.c, k.t, k.t0s, B.M0simple(k.c.r, k.c.m)/k.c.m)
		}
	}
}

func first(cs []cls, n int) string {
	var s []string
	for i, c := range cs {
		if i >= n {
			s = append(s, "...")
			break
		}
		s = append(s, c.String())
	}
	return strings.Join(s, ", ")
}

// "Only if", g even: N = beta (mod lcm(m/g, ell, 4a)) with gcd(N, M) = 1, n0 = G N; check (i)-(iii) at n0 mod M, the
// witness k = n0 itself from the definition, and (iii*) at n0 mod M (for M up to a bound).
func constructEven(B *base, r, m, u, beta, M uint64) (bool, bool) {
	a := B.a
	g := gcd(r, m)
	G := g * u
	ell := B.ellOf(cop(G, a))
	L := lcm(lcm(m/g, ell), 4*a)
	N := beta % L
	if N == 0 {
		N = L
	}
	for gcd(N, M) != 1 {
		N += L
	}
	n0 := new(big.Int).Mul(new(big.Int).SetUint64(G), new(big.Int).SetUint64(N))
	rp := new(big.Int).Mod(n0, new(big.Int).SetUint64(M)).Uint64()
	check(rp%m == r%m, "construct: lift not in the class")
	E := B.eval(rp, newMod(M))
	wOK := B.checkWitness(n0, rp, M)
	ok := E.i && E.ii && E.iii && wOK
	check(ok, "a=%d construct %d mod %d at M=%d: %v %v", a, r, m, M, E, wOK)
	star := false
	if M <= 20000 {
		star, _, _ = B.iiiStar(rp, M)
		check(star, "a=%d (iii*) does not persist: %d mod %d -> %d mod %d", a, r, m, rp, M)
	}
	return ok, star
}

// "Only if", g odd, (i) and (ii): N = r/g (mod m/g), N = g^{-1} (mod ell), gcd(N, M) = 1, r' = g N.
func constructOdd(B *base, r, m, M uint64) bool {
	a := B.a
	g := gcd(r, m)
	ell := B.ellOf(cop(g, a))
	x, q, ok := crt((r/g)%(m/g), m/g, invmod(g%ell, ell), ell)
	check(ok, "constructOdd: incompatible")
	N := x
	if N == 0 {
		N = q
	}
	for gcd(N, M) != 1 {
		N += q
	}
	rp := mulmod(g, N, M)
	E := B.eval(rp, newMod(M))
	res := E.i && E.ii && E.iii && E.g == g && rp%m == r%m
	check(res, "a=%d constructOdd %d mod %d at %d", a, r, m, M)
	return res
}

// The paper's Remark 4.5 table, recomputed with the exact (iii) and with the bounded search j < 4096.
func table45(a, Mmax uint64) {
	B := newBase(a)
	nEven, nP, nPb, nPnotA, nAnotP := 0, 0, 0, 0, 0
	var firsts []cls
	for m := uint64(2); m <= Mmax; m += 2 {
		C := newMod(m)
		for r := uint64(0); r < m; r++ {
			g := gcd(r, m)
			if g%2 == 1 {
				continue
			}
			nEven++
			E := B.eval(r, C)
			br, _ := B.iiiBrute(r, m, 4096)
			P := E.i && E.ii && E.iii
			Pb := E.i && E.ii && br
			A, _, _ := B.iiiStar(r, m)
			if P {
				nP++
			}
			if Pb {
				nPb++
			}
			if P && !A {
				nPnotA++
				firsts = append(firsts, cls{r, m})
			}
			if A && E.i && !P {
				nAnotP++
			}
		}
	}
	fmt.Printf("table 4.5  a=%d M=%d: even classes %d; (i)-(iii) exact %d, with the bounded search %d; (i)-(iii) and not (iii*) %d; (i),(iii*) and not (i)-(iii) %d; first: %s\n",
		a, Mmax, nEven, nP, nPb, nPnotA, nAnotP, first(firsts, 4))
}

// Survey of the least killing modulus, even m <= Bm: classes with (i)-(iii) at r mod m and not (iii*); also the main
// equivalence for every class with g even in the range (shortcut by coarsening for classes failing at r mod m).
func survey(a, Bm uint64) {
	B := newBase(a)
	t0 := time.Now()
	nEven, dis, nK, eq, dv := 0, 0, 0, 0, 0
	disF, disR, eqF, dvF, nR := 0, 0, 0, 0, 0
	nKT, badKT := 0, 0
	var notEq, notEqF []string
	for m := uint64(2); m <= Bm; m += 2 {
		C := newMod(m)
		for r := uint64(0); r < m; r++ {
			g := gcd(r, m)
			if g%2 == 1 {
				continue
			}
			nEven++
			E := B.eval(r, C)
			P := E.i && E.ii && E.iii
			A, _, _ := B.iiiStar(r, m)
			M0s := B.M0sharp(r, m, false, false)
			Cs := false
			if P {
				Cs, _, _ = B.someLift(r, m, M0s, 7)
			}
			if Cs != A {
				dis++
				check(false, "survey a=%d %d mod %d", a, r, m)
			}
			M0f := B.M0flat(r, m)
			Cf := false
			if P {
				Cf, _, _ = B.someLift(r, m, M0f, 7)
			}
			if Cf != A {
				disF++
				check(false, "survey M0flat a=%d %d mod %d", a, r, m)
			}
			if m <= Bm/2 {
				nR++
				Cr := false
				if P {
					Cr, _, _ = B.someLift(r, m, B.M0ar(m), 7)
				}
				if Cr != A {
					disR++
					check(false, "survey M0ar a=%d %d mod %d", a, r, m)
				}
			}
			if P && !A {
				nK++
				T := M0s / m
				var tk uint64
				for t := uint64(1); t <= T; t++ {
					if ok, _, _ := B.someLift(r, m, t*m, 7); !ok {
						tk = t
						break
					}
				}
				check(tk != 0, "survey: not killed")
				if tk == T {
					eq++
				} else {
					notEq = append(notEq, fmt.Sprintf("%d mod %d (t=%d, M0#/m=%d)", r, m, tk, T))
				}
				if T%tk == 0 {
					dv++
				}
				Tf := M0f / m
				if tk == Tf {
					eqF++
				} else {
					notEqF = append(notEqF, fmt.Sprintf("%d mod %d (t=%d, M0flat/m=%d)", r, m, tk, Tf))
				}
				if Tf%tk == 0 {
					dvF++
				}
				// do the killing multiples t m (t <= min(3 Tf, 300)) coincide with the multiples of M0flat?
				tmax := 3 * Tf
				if tmax > 300 {
					tmax = 300
				}
				for t := uint64(1); t <= tmax; t++ {
					ok, _, _ := B.someLift(r, m, t*m, 7)
					nKT++
					if !ok != ((t*m)%M0f == 0) {
						badKT++
						if badKT <= 5 {
							fmt.Printf("    killing set differs: a=%d %d mod %d, t=%d, killed=%v, M0flat=%d\n", a, r, m, t, !ok, M0f)
						}
					}
				}
			}
		}
	}
	fmt.Printf("survey a=%d, even m <= %d (%.1fs): %d classes with g even; disagreements of (iii*) with 'some lift mod M satisfies (i)-(iii)': M = M0#: %d, M = M0flat: %d, M = lcm(m, 2a^2(a-1)) (m <= %d, %d classes): %d\n",
		a, Bm, time.Since(t0).Seconds(), nEven, dis, disF, Bm/2, nR, disR)
	fmt.Printf("    %d classes with (i)-(iii) and not (iii*): least killing t = M0#/m for %d, t | M0#/m for %d; t < M0#/m: %s\n", nK, eq, dv, first2(notEq, 6))
	fmt.Printf("    least killing t = M0flat/m for %d of %d, t | M0flat/m for %d; t < M0flat/m: %s\n", eqF, nK, dvF, first2(notEqF, 10))
	fmt.Printf("    killing moduli t m (t <= min(3 M0flat/m, 300)) vs multiples of M0flat: %d (class, t) pairs, %d where they differ\n", nKT, badKT)
}

func first2(xs []string, n int) string {
	if len(xs) > n {
		return strings.Join(xs[:n], "; ") + fmt.Sprintf("; ... (%d in all)", len(xs))
	}
	return strings.Join(xs, "; ")
}

// Stress test of the recipe of Proposition B: every lift mod M0 = lcm(m, 2a^2(a-1)) that satisfies (i)-(iii), with
// several witnesses (the first ones of the bounded search and the constructed one), m <= Bm, g even.
func stress(a, Bm uint64) {
	B := newBase(a)
	t0 := time.Now()
	nCls, nLift, nWit, ok, ctl := 0, 0, 0, 0, 0
	for m := uint64(2); m <= Bm; m += 2 {
		for r := uint64(0); r < m; r += 2 {
			g := gcd(r, m)
			if g%2 == 1 {
				continue
			}
			nCls++
			M := B.M0ar(m)
			C := newMod(M)
			for j := uint64(0); j < M/m; j++ {
				rp := r + j*m
				E := B.eval(rp, C)
				if !(E.i && E.ii && E.iii) {
					continue
				}
				nLift++
				var ws []*big.Int
				if k := B.witness(rp, C, E.g); k != nil {
					ws = append(ws, k)
				}
				cnt := 0
				for jj := uint64(0); jj < 64 && cnt < 3; jj++ {
					k := rp + jj*M
					if k == 0 {
						continue
					}
					if jacobi(a, cop(k, 2*a)) == 1 {
						ws = append(ws, new(big.Int).SetUint64(k))
						cnt++
					}
				}
				for _, k := range ws {
					nWit++
					if B.checkWitness(k, rp, M) && B.extract(r, m, rp, M, k) {
						ok++
					} else {
						check(false, "stress a=%d %d mod %d lift %d mod %d witness %s", a, r, m, rp, M, k.String())
					}
					if !B.extractX(r, m, rp, M, k, true) {
						ctl++
					}
				}
			}
		}
	}
	fmt.Printf("stress a=%d, g even, m <= %d (%.1fs): %d classes, %d lifts mod lcm(m, 2a^2(a-1)) with (i)-(iii), %d (lift, witness) pairs, recipe of Prop. B gives (iii*) for %d; control (Step 5 skipped, beta = beta0) fails for %d\n",
		a, Bm, time.Since(t0).Seconds(), nCls, nLift, nWit, ok, ctl)
}

func main() {
	part := flag.String("part", "all", "selftest|cross|coarsen|census|table|examples|all|timing")
	flag.Parse()
	if *part == "timing" {
		census(5, 150, 60, 100, 60, 4)
		census(21, 150, 60, 100, 60, 4)
	}
	bases := []uint64{2, 3, 5, 6, 7, 10, 11, 13, 15, 18, 21, 29, 45}
	t0 := time.Now()
	if *part == "selftest" || *part == "all" {
		selftest(bases)
	}
	if *part == "examples" || *part == "all" {
		for _, c := range [][3]uint64{{3, 26, 104}, {5, 8, 20}, {5, 12, 20}, {13, 8, 52}, {7, 174, 232}, {18, 54, 144}, {18, 42, 112}, {21, 8, 84}, {5, 248, 620}, {117, 8, 52}, {33, 74, 814}} {
			B := newBase(c[0])
			r, m := c[1], c[2]
			A, _, _ := B.iiiStar(r, m)
			M0s := B.M0sharp(r, m, false, false)
			var tk uint64
			for t := uint64(1); t <= M0s/m; t++ {
				if ok, _, _ := B.someLift(r, m, t*m, 7); !ok {
					tk = t
					break
				}
			}
			fmt.Printf("example a=%d %d mod %d: (iii*) %v; M0# = %d = %d m; M0flat = %d m; lcm(m, 2a^2(a-1)) = %d m; least killing t = %d\n", c[0], r, m, A, M0s, M0s/m, B.M0flat(r, m)/m, B.M0ar(m)/m, tk)
			C := newMod(tk * m)
			for j := uint64(0); j < tk; j++ {
				E := B.eval(r+j*m, C)
				fmt.Printf("    %d mod %d: (i)=%v (ii)=%v (iii)=%v\n", r+j*m, tk*m, E.i, E.ii, E.iii)
			}
		}
		// positive controls: classes known (the paper) to contain a pseudoprime are never killed
		for _, c := range [][3]uint64{{3, 26, 52}, {5, 4, 20}, {13, 4, 52}, {2, 0, 2}} {
			B := newBase(c[0])
			A, _, _ := B.iiiStar(c[1], c[2])
			ok, rp, _ := B.someLift(c[1], c[2], B.M0sharp(c[1], c[2], false, false), 7)
			fmt.Printf("positive control a=%d %d mod %d: (iii*) %v; good lift mod M0# = %d: %v (%d)\n", c[0], c[1], c[2], A, B.M0sharp(c[1], c[2], false, false), ok, rp)
		}
	}
	if *part == "cross" || *part == "all" {
		for _, a := range []uint64{2, 3, 5, 7, 13, 18, 21} {
			iiiCross(newBase(a), 400, 256)
		}
	}
	if *part == "coarsen" || *part == "all" {
		coarsen(bases, 200000)
	}
	if *part == "table" || *part == "all" {
		for _, row := range [][2]uint64{{2, 300}, {3, 300}, {5, 200}, {6, 200}, {7, 300}, {10, 150}, {11, 150}, {13, 150}, {15, 150}, {18, 200}, {21, 200}, {29, 150}, {45, 150}} {
			table45(row[0], row[1])
		}
	}
	if *part == "stress" {
		for _, row := range [][2]uint64{{2, 60}, {3, 60}, {5, 40}, {7, 40}, {13, 30}, {18, 20}, {21, 20}} {
			stress(row[0], row[1])
		}
	}
	if *part == "survey2" {
		for _, row := range [][2]uint64{{17, 1500}, {63, 1500}, {33, 1000}, {41, 1000}, {117, 1000}, {175, 800}} {
			survey(row[0], row[1])
		}
	}
	if *part == "survey" {
		for _, row := range [][2]uint64{{3, 1000}, {5, 1000}, {7, 1000}, {13, 1000}, {18, 700}, {21, 700}, {29, 600}, {45, 600}} {
			survey(row[0], row[1])
		}
	}
	if *part == "census" || *part == "all" {
		// a, m <= Bm (main), Bfull (no shortcut), Bsimple (M0), Bdrop (controls 4-6), Tcons
		for _, row := range [][6]uint64{
			{2, 300, 120, 200, 120, 6}, {3, 300, 120, 200, 120, 6}, {5, 300, 120, 200, 120, 6}, {7, 300, 120, 200, 120, 6},
			{13, 300, 120, 200, 120, 6}, {18, 300, 120, 200, 120, 6}, {21, 300, 120, 200, 120, 6},
			{6, 200, 80, 120, 80, 4}, {10, 200, 80, 120, 80, 4}, {11, 200, 80, 120, 80, 4}, {15, 200, 80, 120, 80, 4},
			{29, 200, 80, 120, 80, 4}, {45, 200, 80, 120, 80, 4}} {
			census(row[0], row[1], row[2], row[3], row[4], row[5])
		}
	}
	fmt.Printf("\nfailures: %d (%.1fs)\n", failures, time.Since(t0).Seconds())
	if failures == 0 {
		fmt.Println("ALL CHECKS PASSED")
	} else {
		os.Exit(1)
	}
}
