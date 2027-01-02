// The conditions (i)-(iii) of Pomerance-Wagstaff as section 1.1 of the paper reads them, and
// condition (iii*) of 269 Definition 4.1. Written for this review.
package main

import (
	"fmt"
	"math/big"
)

type Base struct {
	a    int64
	P    []int64 // primes of 2a
	Pa   []int64 // primes of a
	t    int     // v2(a-1) if a odd, -1 if a even
	F    int64   // 4a
	s    int64   // sqf(a)
	twoA int64
}

func newBase(a int64) *Base {
	B := &Base{a: a, F: 4 * a, twoA: 2 * a, s: sqf(a)}
	B.P = primesOf(2 * a)
	B.Pa = primesOf(a)
	if a%2 == 1 {
		B.t = vp(a-1, 2)
	} else {
		B.t = -1
	}
	return B
}

type gInfo struct {
	h   int64
	ii  bool
	ell int64
}

type Level struct {
	M     int64
	cache map[int64]gInfo
}

func newLevel(M int64) *Level { return &Level{M: M, cache: map[int64]gInfo{}} }

func (B *Base) ginfo(L *Level, g int64) gInfo {
	if v, ok := L.cache[g]; ok {
		return v
	}
	ga := strip(g, B.Pa)
	ell := ord(B.a, ga)
	h := gcd(ell, L.M)
	ii := B.a%(g/ga) == 0
	v := gInfo{h, ii, ell}
	L.cache[g] = v
	return v
}

// pw returns (i), (ii), (iii) for the class rho mod M (rho in [0, M)). If all is false it stops at the first
// failing condition (the later ones are then reported false).
func (B *Base) pw(L *Level, rho int64, all bool) (bool, bool, bool, *big.Int) {
	M := L.M
	g := gcd(rho, M)
	gi := B.ginfo(L, g)
	c1 := modp(rho-1, gi.h) == 0
	if !c1 && !all {
		return false, false, false, nil
	}
	c2 := gi.ii
	if !c2 && !all {
		return c1, false, false, nil
	}
	if g%2 == 1 {
		return c1, c2, true, nil
	}
	c3, w := B.iiiExact(rho, M, g, false)
	return c1, c2, c3, w
}

func (B *Base) pwOK(L *Level, rho int64) bool {
	c1, c2, c3, _ := B.pw(L, rho, false)
	return c1 && c2 && c3
}

// iiiExact decides (iii) for rho mod M (g = gcd(rho, M) even): is there k >= 1, k = rho mod M, with
// (a / k_{2a}) = 1?  Every such k is w*K with w composed of the primes of 2a and K prime to 2a. For a prime
// p | 2a with v_p(g) < v_p(M) ("pinned"), v_p(w) = v_p(g) and K is fixed modulo p^{v_p(M)-v_p(g)}; for the other
// primes q | 2a ("free"), v_q(w) is any integer >= v_q(M). The symbol (a/K) depends on K mod 4a (269 Lemma 2.2),
// and the constraint modulo the prime-to-2a part of M is independent of K mod 4a. So the answer depends only on
// the residues of the free part of w modulo D = prod over pinned p of p^min(v_p(M)-v_p(g), v_p(4a)), which form
// a finite set (closed under multiplication by the free primes). noClosure: control, free exponents fixed at
// v_q(M). Every positive answer is certified by an explicit witness k built by CRT and checked from the
// definition with math/big.
func (B *Base) iiiExact(rho, M, g int64, noClosure bool) (bool, *big.Int) {
	type pin struct {
		p    int64
		v, e int
		dp   int64
	}
	var pins []pin
	type fr struct {
		q int64
		e int
	}
	var frees []fr
	D := int64(1)
	w0 := int64(1)
	for _, p := range B.P {
		e := vp(M, p)
		v := vp(g, p)
		if v > e {
			panic("v > e")
		}
		if v < e {
			ex := e - v
			if f := vp(B.F, p); f < ex {
				ex = f
			}
			dp := ipow(p, ex)
			pins = append(pins, pin{p, v, e, dp})
			D *= dp
			w0 *= ipow(p, v)
		} else {
			frees = append(frees, fr{p, e})
		}
	}
	// z0 = prod q^{e_q} mod D, closure under multiplication by the free primes
	z0 := int64(1 % D)
	for _, f := range frees {
		z0 = int64(mulmod(uint64(z0), powmod(uint64(f.q), uint64(f.e), uint64(D)), uint64(D)))
	}
	type node struct {
		z  int64
		ys []int
	}
	seen := map[int64]bool{z0: true}
	queue := []node{{z0, make([]int, len(frees))}}
	for i := 0; i < len(queue) && !noClosure; i++ {
		nd := queue[i]
		for j, f := range frees {
			z := int64(mulmod(uint64(nd.z), uint64(f.q), uint64(D)))
			if !seen[z] {
				seen[z] = true
				ys := append([]int(nil), nd.ys...)
				ys[j]++
				queue = append(queue, node{z, ys})
			}
		}
	}
	for _, nd := range queue {
		// c mod D
		c, mod := int64(0), int64(1)
		for _, pn := range pins {
			pv := ipow(pn.p, pn.v)
			rp := modp(rho/pv, pn.dp)
			wp := modp((w0/pv)%pn.dp*nd.z, pn.dp)
			inv, ok := modinv(wp, pn.dp)
			if !ok {
				panic("iiiExact: w not a unit")
			}
			cp := int64(mulmod(uint64(rp), uint64(inv), uint64(pn.dp)))
			var ok2 bool
			c, mod, ok2 = crt(c, mod, cp, pn.dp)
			if !ok2 {
				panic("iiiExact crt")
			}
		}
		if mod != D || B.F%D != 0 {
			panic("iiiExact: D")
		}
		for K := c; K < B.F; K += D {
			if K == 0 || gcd(K, B.twoA) != 1 {
				continue
			}
			if jacobi(B.a, K) == 1 {
				w := B.witness(rho, M, g, K, nd.ys)
				return true, w
			}
		}
	}
	return false, nil
}

// witness builds k = w*K' with k = rho mod M, from the chosen residue K mod 4a and the free exponents
// v_q(M) + ys[j]; it re-derives the pinned/free split itself and checks the result from the definition.
func (B *Base) witness(rho, M, g, K int64, ys []int) *big.Int {
	w := big.NewInt(1)
	Mprime := M
	j := 0
	type pc struct {
		p    int64
		v, e int
	}
	var pinned []pc
	for _, p := range B.P {
		e := vp(M, p)
		v := vp(g, p)
		Mprime /= ipow(p, e)
		if v < e {
			pinned = append(pinned, pc{p, v, e})
			w.Mul(w, big.NewInt(ipow(p, v)))
		} else {
			x := e + ys[j]
			j++
			w.Mul(w, new(big.Int).Exp(big.NewInt(p), big.NewInt(int64(x)), nil))
		}
	}
	// K' = K mod 4a; K' = (rho/p^v) * (w/p^v)^{-1} mod p^{e-v} (pinned); K' = rho * w^{-1} mod M'
	x, mod := K, B.F
	var ok bool
	for _, pn := range pinned {
		pv := ipow(pn.p, pn.v)
		pm := ipow(pn.p, pn.e-pn.v)
		wq := new(big.Int).Quo(w, big.NewInt(pv))
		wq.Mod(wq, big.NewInt(pm))
		inv, ok1 := modinv(wq.Int64(), pm)
		if !ok1 {
			panic("witness inverse")
		}
		cp := int64(mulmod(uint64(modp(rho/pv, pm)), uint64(inv), uint64(pm)))
		x, mod, ok = crt(x, mod, cp, pm)
		if !ok {
			panic(fmt.Sprintf("witness: incompatible pinned congruence a=%d rho=%d M=%d", B.a, rho, M))
		}
	}
	if Mprime > 1 {
		wm := new(big.Int).Mod(w, big.NewInt(Mprime)).Int64()
		inv, ok1 := modinv(wm, Mprime)
		if !ok1 {
			panic("witness inverse M'")
		}
		cp := int64(mulmod(uint64(modp(rho, Mprime)), uint64(inv), uint64(Mprime)))
		x, mod, ok = crt(x, mod, cp, Mprime)
		if !ok {
			panic("witness crt M'")
		}
	}
	if x == 0 {
		x = mod
	}
	k := new(big.Int).Mul(w, big.NewInt(x))
	if !B.checkWitness(rho, M, k) {
		panic(fmt.Sprintf("witness check failed a=%d rho=%d M=%d k=%s", B.a, rho, M, k))
	}
	return k
}

// checkWitness: k >= 1, k = rho mod M, (a / k_{2a}) = 1, from the definition.
func (B *Base) checkWitness(rho, M int64, k *big.Int) bool {
	if k.Sign() <= 0 {
		return false
	}
	r := new(big.Int).Mod(k, big.NewInt(M))
	if r.Int64() != modp(rho, M) {
		return false
	}
	kk := stripBig(k, B.P)
	return big.Jacobi(big.NewInt(B.a), kk) == 1
}

// iiiBounded: (iii) by bounded search k = rho + jM, 0 <= j < J (k >= 1).
func (B *Base) iiiBounded(rho, M int64, J int) bool {
	for j := 0; j < J; j++ {
		k := rho + int64(j)*M
		if k <= 0 {
			continue
		}
		kk := strip(k, B.P)
		if jacobi(B.a, kk) == 1 {
			return true
		}
	}
	return false
}

// ---- (iii*) of 269 Definition 4.1 ----

// isCofactor checks u literally: u >= 1, primes of u divide 2a, gcd(u, m/g) = 1, (G1), (G2), (G3).
// mode 0: Definition 4.1; mode 1: Remark G (no gcd(u, m/g) = 1, (G2), (G3)); mode 2: control, also no (G1).
func (B *Base) isCofactor(g, mg, u int64, mode int) (bool, int64) {
	skipG2G3coprime := mode >= 1
	if u < 1 || strip(u, B.P) != 1 {
		return false, 0
	}
	if !skipG2G3coprime && gcd(u, mg) != 1 {
		return false, 0
	}
	G := g * u
	for _, p := range B.Pa {
		if mode < 2 && vp(G, p) > vp(B.a, p) {
			return false, 0
		}
	}
	ell := ord(B.a, strip(G, B.Pa))
	if !skipG2G3coprime {
		if ell%2 == 0 {
			return false, 0
		}
		if gcd(G, ell) != 1 {
			return false, 0
		}
	}
	return true, ell
}

// cofactorCands lists u = prod p^{y_p} over p | 2a with y_p up to a bound deliberately above the one that
// (G1), (G2) imply (v_p(a)+2 for p | a; t+2 for p = 2, a odd).
func (B *Base) cofactorCands() []int64 {
	us := []int64{1}
	for _, p := range B.P {
		var ymax int
		if B.a%p == 0 {
			ymax = vp(B.a, p) + 2
		} else {
			ymax = B.t + 2
		}
		var nu []int64
		for _, u := range us {
			x := u
			for y := 0; y <= ymax; y++ {
				nu = append(nu, x)
				x *= p
			}
		}
		us = nu
	}
	return us
}

// iiistar decides (iii*) for r mod m (g even); mode as in isCofactor.
func (B *Base) iiistar(r, m int64, mode int) (bool, int64, int64) {
	g := gcd(r, m)
	if g%2 == 1 {
		panic("iiistar: g odd")
	}
	mg := m / g
	rg := (r / g) % mg
	if r == 0 {
		rg = 0
	}
	for _, u := range B.cofactorCands() {
		ok, ell := B.isCofactor(g, mg, u, mode)
		if !ok {
			continue
		}
		G := g * u
		// beta u = r/g mod m/g ; beta G = 1 mod ell
		var b1, q1 int64
		if mg == 1 {
			b1, q1 = 0, 1
		} else {
			// beta u = rg mod mg, solved in general (u need not be a unit in modes 1, 2)
			d := gcd(u, mg)
			if modp(rg, d) != 0 {
				continue
			}
			uinv, ok := modinv(u/d, mg/d)
			if !ok {
				panic("linear congruence")
			}
			q1 = mg / d
			b1 = int64(mulmod(uint64(modp(rg/d, q1)), uint64(uinv), uint64(q1)))
		}
		var b2 int64
		if ell == 1 {
			b2 = 0
		} else {
			Ginv, ok := modinv(G, ell)
			if !ok {
				continue
			}
			b2 = Ginv
		}
		b, q, ok := crt(b1, q1, b2, ell)
		if !ok {
			continue
		}
		Lq := lcm(q, B.F)
		for beta := b; beta < Lq; beta += q {
			if beta == 0 || gcd(beta, B.twoA) != 1 {
				continue
			}
			if jacobi(B.a, beta) == 1 {
				// mode 0, and Remark G (mode 1): the pair found must satisfy Definition 4.1 literally
				if mode <= 1 && !B.isStarPair(r, m, u, beta) {
					panic(fmt.Sprintf("iiistar pair check a=%d r=%d m=%d u=%d beta=%d", B.a, r, m, u, beta))
				}
				return true, u, beta
			}
		}
	}
	return false, 0, 0
}

// isStarPair checks Definition 4.1 literally for (u, beta).
func (B *Base) isStarPair(r, m, u, beta int64) bool {
	g := gcd(r, m)
	if g%2 == 1 {
		return false
	}
	mg := m / g
	ok, ell := B.isCofactor(g, mg, u, 0)
	if !ok {
		return false
	}
	if beta < 1 || gcd(beta, B.twoA) != 1 {
		return false
	}
	rg := r / g
	if mg > 1 && int64(mulmod(uint64(beta%mg), uint64(u%mg), uint64(mg))) != modp(rg, mg) {
		return false
	}
	G := g * u
	if ell != ord(B.a, strip(G, B.Pa)) {
		panic("ell")
	}
	if int64(mulmod(uint64(beta%ell), uint64(G%ell), uint64(ell))) != 1%ell {
		return false
	}
	return jacobi(B.a, beta) == 1
}

// iiistarBrute: (iii*) by brute force over beta in [1, lcm(m/g, ell, 4a)], no CRT.
func (B *Base) iiistarBrute(r, m int64) bool {
	g := gcd(r, m)
	mg := m / g
	for _, u := range B.cofactorCands() {
		ok, ell := B.isCofactor(g, mg, u, 0)
		if !ok {
			continue
		}
		P := lcm(lcm(mg, ell), B.F)
		for beta := int64(1); beta <= P; beta++ {
			if B.isStarPair(r, m, u, beta) {
				return true
			}
		}
	}
	return false
}

// cond3: Theorem A (3) for r mod m.
func (B *Base) cond3(r, m int64) bool {
	g := gcd(r, m)
	L := newLevel(m)
	if g%2 == 1 {
		c1, c2, _, _ := B.pw(L, r, true)
		return c1 && c2
	}
	ok, _, _ := B.iiistar(r, m, 0)
	return ok
}

func (B *Base) M0(m int64) int64 { return lcm(m, 2*B.a*B.a*(B.a-1)) }

// M0flat: lcm(m, rad(gcd(a, l)), prod_{p in E} p^{e_p}), E = {p | 2a : p does not divide (m/g) l},
// e_p = v_p(a)+1 for p | a, e_2 = t+1 for p = 2 not dividing a.
func (B *Base) M0flat(r, m int64) int64 {
	g := gcd(r, m)
	mg := m / g
	ell := ord(B.a, strip(g, B.Pa))
	X := lcm(m, rad(gcd(B.a, ell)))
	for _, p := range B.P {
		if mg%p == 0 || ell%p == 0 {
			continue
		}
		if B.a%p == 0 {
			X = lcm(X, ipow(p, vp(B.a, p)+1))
		} else {
			X = lcm(X, ipow(2, B.t+1))
		}
	}
	return X
}

// M0flatVariant: control moduli. drop = "B3": without rad(gcd(a, l)); drop = "E": without the prime powers of E.
func (B *Base) M0flatVariant(r, m int64, drop string) int64 {
	g := gcd(r, m)
	mg := m / g
	ell := ord(B.a, strip(g, B.Pa))
	X := m
	if drop != "B3" {
		X = lcm(X, rad(gcd(B.a, ell)))
	}
	if drop != "E" {
		for _, p := range B.P {
			if mg%p == 0 || ell%p == 0 {
				continue
			}
			if B.a%p == 0 {
				X = lcm(X, ipow(p, vp(B.a, p)+1))
			} else {
				X = lcm(X, ipow(2, B.t+1))
			}
		}
	}
	return X
}

// goodLift: is there r' = r mod m with r' mod M satisfying (i)-(iii)?  shortcut: skip the scan when r mod m
// itself fails (Lemma 1).
func (B *Base) goodLift(r, m, M int64, shortcut bool) (bool, int64) {
	if M%m != 0 {
		panic("M not a multiple of m")
	}
	if shortcut && !B.pwOK(B.levelFor(m), r) {
		return false, -1
	}
	L := B.levelFor(M)
	for rho := r; rho < M; rho += m {
		if B.pwOK(L, rho) {
			return true, rho
		}
	}
	return false, -1
}

var levelCache = map[[2]int64]*Level{}

// levelFor: the cache of g-data for modulus M and this base.
func (B *Base) levelFor(M int64) *Level {
	key := [2]int64{B.a, M}
	if L, ok := levelCache[key]; ok {
		return L
	}
	if len(levelCache) > 100000 {
		levelCache = map[[2]int64]*Level{}
	}
	L := newLevel(M)
	levelCache[key] = L
	return L
}
