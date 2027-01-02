// The criterion of the working note (section 2, Theorem 1), the prediction of Theorem 2, and the formula of
// Theorem 3 for the least killing multiple. Uses its own Kronecker symbol (arith.go), not math/big's Jacobi.
package main

type baseData struct {
	a, s, D, f int64
	sminus     []int64 // primes p | 2a, p does not divide f, chi(p) = -1
}

func newBase(a int64) baseData {
	s := sqfPart(a)
	var D int64
	switch {
	case s == 1:
		D = 1
	case s%4 == 1:
		D = s
	default:
		D = 4 * s
	}
	b := baseData{a: a, s: s, D: D, f: D}
	for _, p := range primesOf(2 * a) {
		if b.f%p != 0 && kronecker(D, p) == -1 {
			b.sminus = append(b.sminus, p)
		}
	}
	return b
}

// chi: the primitive real character mod f, at n coprime to f (n reduced to a positive representative).
func (b baseData) chi(n int64) int {
	n = modp(n, b.f)
	if n == 0 {
		n = b.f
	}
	return kronecker(b.D, n)
}

// room rho_p for p | 2a.
func (b baseData) room(p, g int64) int {
	if b.a%p == 0 {
		return vp(b.a, p) - vp(g, p)
	}
	return vp(b.a-1, 2) - vp(g, 2) // p = 2, a odd
}

type critOut struct {
	iii, star bool
	typ       byte  // 'A' (f does not divide Q) or 'B' (f | Q), for failing classes
	tmin      int64 // Theorem 3 formula
}

// criterion: assumes g even and (i), (ii).
func (b baseData) criterion(r, m int64) critOut {
	a := b.a
	g := gcd(r, m)
	Q := m / g
	R := modp(r/g, Q)
	ga := coprimePart(g, a)
	l := orderMod(a, ga)
	L := lcm(Q, l)
	var out critOut
	// (iii)
	escapeQ := false
	for _, p := range b.sminus {
		if Q%p != 0 {
			escapeQ = true
		}
	}
	out.iii = Q%b.f != 0 || b.chi(R) == 1 || escapeQ
	// (iii*)
	ginv, ok := modinv(g, l)
	if !ok {
		panic("g not a unit mod l (needs (i))")
	}
	alpha, _, ok := crt(R, Q, ginv, l)
	if !ok {
		panic("alpha_1 undefined (needs (i))")
	}
	escapeL := false
	for _, p := range b.sminus {
		if L%p != 0 && b.room(p, g) >= 1 {
			escapeL = true
		}
	}
	out.star = L%b.f != 0 || b.chi(alpha) == 1 || escapeL
	if Q%b.f == 0 {
		out.typ = 'B'
	} else {
		out.typ = 'A'
	}
	// Theorem 3: t_min = rad(f / gcd(f, Q)) * prod_{p in S_-, p not dividing Q} p
	t := rad(b.f / gcd(b.f, Q))
	for _, p := range b.sminus {
		if Q%p != 0 {
			t *= p
		}
	}
	out.tmin = t
	return out
}

// pwTruePredicted: Theorem 2. s in {1, 2} or s a prime = 1 mod 8; and (s/q) = 1 for each odd prime q | a, q not
// dividing s.
func pwTruePredicted(a int64) bool {
	s := sqfPart(a)
	if !(s == 1 || s == 2 || (isPrime(s) && s%8 == 1)) {
		return false
	}
	for _, q := range primesOf(a) {
		if q == 2 || s%q == 0 {
			continue
		}
		if jacobiInt(s, q) != 1 {
			return false
		}
	}
	return true
}

// T1 and T2 of the proof, separately.
func t1Holds(a int64) bool { return len(newBase(a).sminus) == 0 }
func t2Holds(a int64) bool {
	s := sqfPart(a)
	odd := s
	for odd%2 == 0 {
		odd /= 2
	}
	return odd == 1 || (isPrime(s) && s%4 == 1)
}
