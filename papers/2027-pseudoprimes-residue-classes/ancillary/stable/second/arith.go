// Independent checks of Theorem 1.5 of the paper. Arithmetic helpers.
// Written from the paper (section 1.1, Lemma 2.2, Definition 4.1) and
// Pomerance-Wagstaff (1.1) and Lemma 4.1; no code of the other programs was read before it ran.
package main

import (
	"math/big"
	"math/bits"
)

func gcd(a, b int64) int64 {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a // gcd(0, M) = M
}

func lcm(a, b int64) int64 {
	if a == 0 || b == 0 {
		panic("lcm of 0")
	}
	g := gcd(a, b)
	hi, lo := bits.Mul64(uint64(a/g), uint64(b))
	if hi != 0 || lo > 1<<62 {
		panic("lcm overflow")
	}
	return int64(lo)
}

func modp(x, m int64) int64 {
	r := x % m
	if r < 0 {
		r += m
	}
	return r
}

func mulmod(a, b, m uint64) uint64 {
	hi, lo := bits.Mul64(a%m, b%m)
	return bits.Rem64(hi, lo, m)
}

func powmod(b, e, m uint64) uint64 {
	if m == 1 {
		return 0
	}
	r := uint64(1)
	b %= m
	for e > 0 {
		if e&1 == 1 {
			r = mulmod(r, b, m)
		}
		b = mulmod(b, b, m)
		e >>= 1
	}
	return r
}

func vp(n, p int64) int {
	if n == 0 {
		return 1 << 30
	}
	if n < 0 {
		n = -n
	}
	e := 0
	for n%p == 0 {
		n /= p
		e++
	}
	return e
}

func ipow(p int64, e int) int64 {
	r := int64(1)
	for i := 0; i < e; i++ {
		hi, lo := bits.Mul64(uint64(r), uint64(p))
		if hi != 0 || lo > 1<<62 {
			panic("ipow overflow")
		}
		r = int64(lo)
	}
	return r
}

// modinv returns x with a*x = 1 mod m, m >= 1.
func modinv(a, m int64) (int64, bool) {
	if m == 1 {
		return 0, true
	}
	A := big.NewInt(modp(a, m))
	M := big.NewInt(m)
	z := new(big.Int).ModInverse(A, M)
	if z == nil {
		return 0, false
	}
	return z.Int64(), true
}

// crt solves x = a1 mod m1, x = a2 mod m2 (moduli not necessarily coprime).
func crt(a1, m1, a2, m2 int64) (int64, int64, bool) {
	g := gcd(m1, m2)
	if modp(a2-a1, g) != 0 {
		return 0, 0, false
	}
	L := lcm(m1, m2)
	// x = a1 + m1 * s, s = ((a2-a1)/g) * inv(m1/g, m2/g) mod m2/g
	m2g := m2 / g
	inv, ok := modinv(m1/g, m2g)
	if !ok {
		panic("crt inverse")
	}
	d := new(big.Int).SetInt64((a2 - a1) / g)
	d.Mul(d, big.NewInt(inv))
	d.Mod(d, big.NewInt(m2g))
	x := new(big.Int).Mul(d, big.NewInt(m1))
	x.Add(x, big.NewInt(a1))
	x.Mod(x, big.NewInt(L))
	return x.Int64(), L, true
}

type pf struct {
	p int64
	e int
}

var facCache = map[int64][]pf{}

func factor(n int64) []pf {
	if n < 1 {
		panic("factor")
	}
	if f, ok := facCache[n]; ok {
		return f
	}
	orig := n
	var f []pf
	for _, p := range []int64{2, 3} {
		if n%p == 0 {
			e := 0
			for n%p == 0 {
				n /= p
				e++
			}
			f = append(f, pf{p, e})
		}
	}
	for d := int64(5); d*d <= n; d += 6 {
		for _, p := range []int64{d, d + 2} {
			if n%p == 0 {
				e := 0
				for n%p == 0 {
					n /= p
					e++
				}
				f = append(f, pf{p, e})
			}
		}
	}
	if n > 1 {
		f = append(f, pf{n, 1})
	}
	facCache[orig] = f
	return f
}

// ordPP: order of a modulo p^e, gcd(a, p) = 1.
func ordPP(a, p int64, e int) int64 {
	pe := ipow(p, e)
	var lam int64
	if p == 2 {
		switch {
		case e == 1:
			lam = 1
		case e == 2:
			lam = 2
		default:
			lam = ipow(2, e-2)
		}
	} else {
		lam = (p - 1) * ipow(p, e-1)
	}
	x := lam
	for _, q := range factor(lam) {
		for x%q.p == 0 && powmod(uint64(modp(a, pe)), uint64(x/q.p), uint64(pe)) == 1%uint64(pe) {
			x /= q.p
		}
	}
	return x
}

var ordCache = map[[2]int64]int64{}

// ord: l_a(n), the order of a in (Z/nZ)^*, n >= 1, gcd(a, n) = 1. l_a(1) = 1.
func ord(a, n int64) int64 {
	if n == 1 {
		return 1
	}
	key := [2]int64{a, n}
	if v, ok := ordCache[key]; ok {
		return v
	}
	if gcd(a, n) != 1 {
		panic("ord: not coprime")
	}
	L := int64(1)
	for _, f := range factor(n) {
		L = lcm(L, ordPP(a, f.p, f.e))
	}
	ordCache[key] = L
	return L
}

// jacobi: Jacobi symbol (a/n), n odd positive.
func jacobi(a, n int64) int {
	if n <= 0 || n%2 == 0 {
		panic("jacobi: n must be odd positive")
	}
	a = modp(a, n)
	res := 1
	for a != 0 {
		for a%2 == 0 {
			a /= 2
			r := n % 8
			if r == 3 || r == 5 {
				res = -res
			}
		}
		a, n = n, a
		if a%4 == 3 && n%4 == 3 {
			res = -res
		}
		a %= n
	}
	if n == 1 {
		return res
	}
	return 0
}

func primesOf(n int64) []int64 {
	var ps []int64
	for _, f := range factor(n) {
		ps = append(ps, f.p)
	}
	return ps
}

// strip removes from n every factor of the given primes.
func strip(n int64, ps []int64) int64 {
	for _, p := range ps {
		for n%p == 0 {
			n /= p
		}
	}
	return n
}

func stripBig(n *big.Int, ps []int64) *big.Int {
	x := new(big.Int).Set(n)
	q, r := new(big.Int), new(big.Int)
	for _, p := range ps {
		P := big.NewInt(p)
		for {
			q.QuoRem(x, P, r)
			if r.Sign() != 0 {
				break
			}
			x.Set(q)
		}
	}
	return x
}

func sqf(a int64) int64 {
	s := int64(1)
	for _, f := range factor(a) {
		if f.e%2 == 1 {
			s *= f.p
		}
	}
	return s
}

func rad(n int64) int64 {
	r := int64(1)
	for _, f := range factor(n) {
		r *= f.p
	}
	return r
}
