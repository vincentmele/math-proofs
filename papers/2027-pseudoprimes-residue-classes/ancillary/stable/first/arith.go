// Elementary arithmetic, written for this program (not copied from the other programs).
// Residues, gcds, orders and Jacobi symbols only; no pseudoprime is tested or enumerated.
package main

import (
	"fmt"
	"math/bits"
)

func gcd(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// lcm with an overflow check (panics rather than wrap).
func lcm(a, b uint64) uint64 {
	if a == 0 || b == 0 {
		panic("lcm of 0")
	}
	q := a / gcd(a, b)
	hi, lo := bits.Mul64(q, b)
	if hi != 0 {
		panic(fmt.Sprintf("lcm overflow %d %d", a, b))
	}
	return lo
}

// mulmod by a 128-bit product; checked against math/big in selftest().
func mulmod(a, b, m uint64) uint64 {
	if m == 1 {
		return 0
	}
	hi, lo := bits.Mul64(a%m, b%m)
	_, rem := bits.Div64(hi, lo, m)
	return rem
}

func powmod(a, e, m uint64) uint64 {
	if m == 1 {
		return 0
	}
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

type pe struct {
	p uint64
	e int
}

// factor by trial division (all inputs here are < 2^40).
func factor(n uint64) []pe {
	var f []pe
	for p := uint64(2); p*p <= n; p++ {
		if n%p == 0 {
			e := 0
			for n%p == 0 {
				n /= p
				e++
			}
			f = append(f, pe{p, e})
		}
	}
	if n > 1 {
		f = append(f, pe{n, 1})
	}
	return f
}

func primesOf(n uint64) []uint64 {
	var ps []uint64
	for _, x := range factor(n) {
		ps = append(ps, x.p)
	}
	return ps
}

func vp(n, p uint64) int {
	if n == 0 {
		return 1 << 30
	}
	c := 0
	for n%p == 0 {
		n /= p
		c++
	}
	return c
}

func ipow(p uint64, e int) uint64 {
	r := uint64(1)
	for i := 0; i < e; i++ {
		hi, lo := bits.Mul64(r, p)
		if hi != 0 {
			panic("ipow overflow")
		}
		r = lo
	}
	return r
}

// largest divisor of n coprime to a (n >= 1)
func cop(n, a uint64) uint64 {
	if n == 0 {
		panic("cop(0)")
	}
	for {
		d := gcd(n, a)
		if d == 1 {
			return n
		}
		n /= d
	}
}

// Jacobi symbol (a/n) for odd n >= 1.
func jacobi(a, n uint64) int {
	if n == 0 || n%2 == 0 {
		panic("jacobi: n must be odd positive")
	}
	a %= n
	t := 1
	for a != 0 {
		for a%2 == 0 {
			a /= 2
			if r := n % 8; r == 3 || r == 5 {
				t = -t
			}
		}
		a, n = n, a
		if a%4 == 3 && n%4 == 3 {
			t = -t
		}
		a %= n
	}
	if n == 1 {
		return t
	}
	return 0
}

// multiplicative order of a modulo p^e (gcd(a,p)=1), by reducing phi(p^e) prime by prime.
func ordPP(a, p uint64, e int) uint64 {
	n := ipow(p, e)
	if n == 1 {
		return 1
	}
	if a%p == 0 {
		panic("ordPP: not coprime")
	}
	o := ipow(p, e-1) * (p - 1)
	var qs []uint64
	qs = append(qs, primesOf(p-1)...)
	if e > 1 {
		qs = append(qs, p)
	}
	for _, q := range qs {
		for o%q == 0 && powmod(a, o/q, n) == 1 {
			o /= q
		}
	}
	if powmod(a, o, n) != 1 {
		panic("ordPP")
	}
	return o
}

// order of a modulo n (gcd(a,n)=1), as the lcm of the orders modulo the prime powers of n.
func ord(a, n uint64) uint64 {
	o := uint64(1)
	for _, x := range factor(n) {
		o = lcm(o, ordPP(a, x.p, x.e))
	}
	return o
}

// naive order, for the self-test only
func ordNaive(a, n uint64) uint64 {
	if n == 1 {
		return 1
	}
	x := a % n
	k := uint64(1)
	for x != 1 {
		x = mulmod(x, a, n)
		k++
	}
	return k
}

// inverse of x modulo m (gcd(x,m)=1); m=1 gives 0.
func invmod(x, m uint64) uint64 {
	if m == 1 {
		return 0
	}
	// extended Euclid on signed values (m < 2^62 here)
	a, b := int64(x%m), int64(m)
	x0, x1 := int64(1), int64(0)
	for b != 0 {
		q := a / b
		a, b = b, a-q*b
		x0, x1 = x1, x0-q*x1
	}
	if a != 1 {
		panic(fmt.Sprintf("invmod: %d not a unit mod %d", x, m))
	}
	r := x0 % int64(m)
	if r < 0 {
		r += int64(m)
	}
	return uint64(r)
}

// CRT: x = a1 mod m1, x = a2 mod m2 (moduli not necessarily coprime). Returns (x, lcm, ok).
func crt(a1, m1, a2, m2 uint64) (uint64, uint64, bool) {
	a1 %= m1
	a2 %= m2
	d := gcd(m1, m2)
	if a1%d != a2%d {
		return 0, 0, false
	}
	L := lcm(m1, m2)
	// x = a1 + m1 * t, with m1 t = a2 - a1 (mod m2)  ->  (m1/d) t = (a2-a1)/d (mod m2/d)
	m2d := m2 / d
	diff := (a2 + m2 - a1%m2) % m2 // (a2 - a1) mod m2, divisible by d
	t := mulmod(diff/d, invmod((m1/d)%m2d, m2d), m2d)
	x := (a1 + mulmod(m1, t, L)) % L
	if x%m1 != a1 || x%m2 != a2 {
		panic("crt")
	}
	return x, L, true
}
