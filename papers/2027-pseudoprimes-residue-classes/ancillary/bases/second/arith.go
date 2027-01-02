// Independent checker, written from the paper's definitions only.
// No code of the other programs was read or reused.
//
// arith.go: elementary arithmetic (gcd, 128-bit mulmod, powmod, trial factorisation, multiplicative order,
// CRT, valuations). Tested in selftest against math/big and naive loops.
package main

import (
	"math/big"
	"math/bits"
)

func gcd(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func lcm(a, b uint64) uint64 {
	if a == 0 || b == 0 {
		return 0
	}
	g := gcd(a, b)
	hi, lo := bits.Mul64(a/g, b)
	if hi != 0 {
		panic("lcm overflow")
	}
	return lo
}

// mulmod: exact (a*b) mod m via a 128-bit product.
func mulmod(a, b, m uint64) uint64 {
	if m == 1 {
		return 0
	}
	hi, lo := bits.Mul64(a%m, b%m)
	_, rem := bits.Div64(hi%m, lo, m)
	return rem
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

type pf struct {
	p uint64
	e int
}

var smallPrimes []uint64

func initPrimes(lim int) {
	sieve := make([]bool, lim+1)
	for i := 2; i <= lim; i++ {
		if !sieve[i] {
			smallPrimes = append(smallPrimes, uint64(i))
			for j := i * i; j <= lim; j += i {
				sieve[j] = true
			}
		}
	}
}

// factor by trial division over smallPrimes (complete for n <= maxprime^2).
func factor(n uint64) []pf {
	var out []pf
	for _, p := range smallPrimes {
		if p*p > n {
			break
		}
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
		last := smallPrimes[len(smallPrimes)-1]
		if n > last*last {
			panic("factor: n too large for trial division table")
		}
		out = append(out, pf{n, 1})
	}
	return out
}

func isPrime(n uint64) bool {
	if n < 2 {
		return false
	}
	f := factor(n)
	return len(f) == 1 && f[0].e == 1
}

func vp(n, p uint64) int {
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

func ipow(p uint64, e int) uint64 {
	r := uint64(1)
	for i := 0; i < e; i++ {
		r *= p
	}
	return r
}

// carmichael lambda from factorisation
func carmLambda(fs []pf) uint64 {
	l := uint64(1)
	for _, x := range fs {
		var lp uint64
		if x.p == 2 {
			switch {
			case x.e == 1:
				lp = 1
			case x.e == 2:
				lp = 2
			default:
				lp = ipow(2, x.e-2)
			}
		} else {
			lp = (x.p - 1) * ipow(x.p, x.e-1)
		}
		l = lcm(l, lp)
	}
	return l
}

// order of a modulo n (gcd(a, n) = 1 required); order mod 1 is 1.
func order(a, n uint64) uint64 {
	if n == 1 {
		return 1
	}
	if gcd(a%n, n) != 1 {
		panic("order: not a unit")
	}
	l := carmLambda(factor(n))
	for _, x := range factor(l) {
		for l%x.p == 0 && powmod(a, l/x.p, n) == 1 {
			l /= x.p
		}
	}
	return l
}

func orderNaive(a, n uint64) uint64 {
	if n == 1 {
		return 1
	}
	x := a % n
	k := uint64(1)
	for x != 1 {
		x = mulmod(x, a, n)
		k++
		if k > n {
			panic("orderNaive: no order")
		}
	}
	return k
}

// inverse of x mod m (gcd = 1 required); inverse mod 1 is 0.
func invmod(x, m uint64) uint64 {
	if m == 1 {
		return 0
	}
	a := new(big.Int).SetUint64(x % m)
	mm := new(big.Int).SetUint64(m)
	r := new(big.Int).ModInverse(a, mm)
	if r == nil {
		panic("invmod: not invertible")
	}
	return r.Uint64()
}

// crt: x = r1 mod m1, x = r2 mod m2; returns (x, lcm, ok).
func crt(r1, m1, r2, m2 uint64) (uint64, uint64, bool) {
	R1 := new(big.Int).SetUint64(r1 % m1)
	R2 := new(big.Int).SetUint64(r2 % m2)
	M1 := new(big.Int).SetUint64(m1)
	M2 := new(big.Int).SetUint64(m2)
	g := new(big.Int)
	x := new(big.Int)
	g.GCD(x, nil, M1, M2) // x*M1 = g mod M2
	diff := new(big.Int).Sub(R2, R1)
	q, rem := new(big.Int).QuoRem(diff, g, new(big.Int))
	if rem.Sign() != 0 {
		return 0, 0, false
	}
	l := new(big.Int).Mul(M1, new(big.Int).Quo(M2, g))
	t := new(big.Int).Mul(q, x)
	t.Mod(t, new(big.Int).Quo(M2, g))
	res := new(big.Int).Mul(t, M1)
	res.Add(res, R1)
	res.Mod(res, l)
	if !l.IsUint64() {
		panic("crt overflow")
	}
	return res.Uint64(), l.Uint64(), true
}

// jacobiBig: Jacobi symbol (a/n) via math/big, n odd positive.
func jacobiBig(a, n uint64) int {
	if n%2 == 0 {
		panic("jacobiBig: even n")
	}
	return big.Jacobi(new(big.Int).SetUint64(a), new(big.Int).SetUint64(n))
}

// largest divisor of n coprime to c
func coprimePart(n, c uint64) uint64 {
	for {
		g := gcd(n, c)
		if g == 1 {
			return n
		}
		for n%g == 0 {
			n /= g
		}
	}
}

func primesOf(n uint64) []uint64 {
	var out []uint64
	for _, x := range factor(n) {
		out = append(out, x.p)
	}
	return out
}

func sqfPart(n uint64) uint64 {
	s := uint64(1)
	for _, x := range factor(n) {
		if x.e%2 == 1 {
			s *= x.p
		}
	}
	return s
}
