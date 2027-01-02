// Which bases a make Pomerance-Wagstaff's conditions (i)-(iii) imply (iii*).
// Arithmetic helpers, written for this program (no code of the other programs reused).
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
	if a <= 0 || b <= 0 {
		panic("lcm of non-positive")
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

// modinv returns x with a*x = 1 mod m, for gcd(a, m) = 1 (m >= 1; for m = 1 it returns 0).
func modinv(a, m int64) (int64, bool) {
	if m == 1 {
		return 0, true
	}
	a = modp(a, m)
	old_r, r := a, m
	old_s, s := int64(1), int64(0)
	for r != 0 {
		q := old_r / r
		old_r, r = r, old_r-q*r
		old_s, s = s, old_s-q*s
	}
	if old_r != 1 {
		return 0, false
	}
	return modp(old_s, m), true
}

// crt solves x = r1 mod m1, x = r2 mod m2 (general moduli); returns x mod lcm and lcm.
func crt(r1, m1, r2, m2 int64) (int64, int64, bool) {
	r1, r2 = modp(r1, m1), modp(r2, m2)
	g := gcd(m1, m2)
	if (r2-r1)%g != 0 {
		return 0, 0, false
	}
	l := lcm(m1, m2)
	// x = r1 + m1 * t, m1 t = r2 - r1 mod m2  ->  (m1/g) t = (r2-r1)/g mod (m2/g)
	m2g := m2 / g
	inv, ok := modinv((m1/g)%m2g, m2g)
	if !ok {
		panic("crt inverse")
	}
	t := mulmod(uint64(modp((r2-r1)/g, m2g)), uint64(inv), uint64(m2g))
	x := new(big.Int).Mul(big.NewInt(m1), new(big.Int).SetUint64(t))
	x.Add(x, big.NewInt(r1))
	x.Mod(x, big.NewInt(l))
	return x.Int64(), l, true
}

type pf struct {
	p int64
	e int
}

func factor(n int64) []pf {
	var out []pf
	if n < 1 {
		panic("factor of non-positive")
	}
	for p := int64(2); p*p <= n; p++ {
		if n%p == 0 {
			e := 0
			for n%p == 0 {
				n /= p
				e++
			}
			out = append(out, pf{p, e})
		}
	}
	if n > 1 {
		out = append(out, pf{n, 1})
	}
	return out
}

func vp(n, p int64) int {
	if n == 0 {
		return 1 << 30
	}
	e := 0
	for n%p == 0 {
		n /= p
		e++
	}
	return e
}

func ipow(b int64, e int) int64 {
	r := int64(1)
	for i := 0; i < e; i++ {
		r *= b
	}
	return r
}

func isPrime(n int64) bool {
	if n < 2 {
		return false
	}
	for p := int64(2); p*p <= n; p++ {
		if n%p == 0 {
			return false
		}
	}
	return true
}

func rad(n int64) int64 {
	r := int64(1)
	for _, f := range factor(n) {
		r *= f.p
	}
	return r
}

// sqfPart: the squarefree s with n = c^2 s.
func sqfPart(n int64) int64 {
	s := int64(1)
	for _, f := range factor(n) {
		if f.e%2 == 1 {
			s *= f.p
		}
	}
	return s
}

// coprimePart: the largest divisor of n coprime to a (n_a in PW's notation), n >= 1.
func coprimePart(n, a int64) int64 {
	for {
		d := gcd(n, a)
		if d == 1 {
			return n
		}
		for n%d == 0 {
			n /= d
		}
	}
}

// carmichaelLambda of n >= 1.
func carmichaelLambda(n int64) int64 {
	l := int64(1)
	for _, f := range factor(n) {
		var x int64
		if f.p == 2 {
			switch {
			case f.e == 1:
				x = 1
			case f.e == 2:
				x = 2
			default:
				x = ipow(2, f.e-2)
			}
		} else {
			x = ipow(f.p, f.e-1) * (f.p - 1)
		}
		l = lcm(l, x)
	}
	return l
}

// orderMod: multiplicative order of a modulo n (gcd(a, n) = 1); orderMod(a, 1) = 1.
func orderMod(a, n int64) int64 {
	if n == 1 {
		return 1
	}
	if gcd(a, n) != 1 {
		panic("orderMod: not coprime")
	}
	l := carmichaelLambda(n)
	am := uint64(modp(a, n))
	for _, f := range factor(l) {
		for i := 0; i < f.e; i++ {
			if l%f.p == 0 && powmod(am, uint64(l/f.p), uint64(n)) == 1 {
				l /= f.p
			} else {
				break
			}
		}
	}
	return l
}

// jacobiInt: own Jacobi symbol (a/n), n odd positive.
func jacobiInt(a, n int64) int {
	if n <= 0 || n%2 == 0 {
		panic("jacobi: n must be odd positive")
	}
	a = modp(a, n)
	t := 1
	for a != 0 {
		for a%2 == 0 {
			a /= 2
			r := n % 8
			if r == 3 || r == 5 {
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

// kronecker: Kronecker symbol (D/n) for n >= 1.
func kronecker(D, n int64) int {
	if n <= 0 {
		panic("kronecker: n >= 1")
	}
	t := 1
	for n%2 == 0 {
		n /= 2
		if D%2 == 0 {
			return 0
		}
		r := modp(D, 8)
		if r == 3 || r == 5 {
			t = -t
		}
	}
	if n == 1 {
		return t
	}
	return t * jacobiInt(D, n)
}

// bigJacobi: Jacobi symbol via math/big (the "direct" code uses this one).
func bigJacobi(a int64, n *big.Int) int {
	return big.Jacobi(big.NewInt(a), n)
}

func primesOf(n int64) []int64 {
	var ps []int64
	for _, f := range factor(n) {
		ps = append(ps, f.p)
	}
	return ps
}
