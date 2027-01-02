// crit.go: the statements of the working note under test (Theorem 1 criterion, Theorem 2 predicate, Theorem 3 t0),
// implemented from the note's text with an own character chi mod f built from prime discriminants
// (Legendre symbols by Euler's criterion; chi_{-4}, chi_8, chi_{-8} by table). Not shared with direct.go except
// the arithmetic of arith.go.
package main

type critInfo struct {
	a, s, f uint64
	oddS    []uint64 // odd primes of s
	two     int      // 0: no 2-component; 1: chi_{-4}; 2: chi_8; 3: chi_{-8}
	Sminus  []uint64
	t       int // v2(a-1) for a odd
}

func legendre(x, p uint64) int {
	x %= p
	if x == 0 {
		return 0
	}
	v := powmod(x, (p-1)/2, p)
	if v == 1 {
		return 1
	}
	if v == p-1 {
		return -1
	}
	panic("legendre: p not prime")
}

func newCrit(a uint64) *critInfo {
	c := &critInfo{a: a}
	c.s = sqfPart(a)
	s := c.s
	for _, p := range primesOf(s) {
		if p != 2 {
			c.oddS = append(c.oddS, p)
		}
	}
	switch {
	case s == 1:
		c.f = 1
	case s%4 == 1:
		c.f = s
	case s%4 == 3:
		c.f = 4 * s
		c.two = 1
	default: // s even
		c.f = 4 * s
		sp := s / 2
		if sp%4 == 1 {
			c.two = 2
		} else {
			c.two = 3
		}
	}
	for _, p := range primesOf(2 * a) {
		if c.f%p != 0 && c.chi(p) == -1 {
			c.Sminus = append(c.Sminus, p)
		}
	}
	if a%2 == 1 {
		c.t = vp(a-1, 2)
	}
	return c
}

// chi(x) for x prime to f (the primitive character mod f).
func (c *critInfo) chi(x uint64) int {
	if c.f == 1 {
		return 1
	}
	if gcd(x, c.f) != 1 {
		panic("chi: not a unit mod f")
	}
	v := 1
	for _, p := range c.oddS {
		v *= legendre(x, p)
	}
	switch c.two {
	case 1:
		if x%4 == 3 {
			v = -v
		}
	case 2:
		if r := x % 8; r == 3 || r == 5 {
			v = -v
		}
	case 3:
		if r := x % 8; r == 5 || r == 7 {
			v = -v
		}
	}
	return v
}

func (c *critInfo) room(p, g uint64) int {
	if c.a%p == 0 {
		return vp(c.a, p) - vp(g, p)
	}
	return c.t - vp(g, 2) // p = 2, a odd
}

// thm1: the criterion for (iii) and (iii*), for g even under (i), (ii). noRoom: control without the room condition.
func (c *critInfo) thm1(r, m uint64, noRoom bool) (iii, iiis bool) {
	g := gcd(r, m)
	Q := m / g
	R := (r / g) % Q
	ga := coprimePart(g, c.a)
	l := order(c.a, ga)
	// (a)
	if Q%c.f != 0 || c.chi(R%c.f) == 1 {
		iii = true
	}
	for _, p := range c.Sminus {
		if Q%p != 0 {
			iii = true
		}
	}
	// (b)
	L := lcm(Q, l)
	alpha, _, ok := crt(R, Q, invmod(g%l, l), l)
	if !ok {
		panic("alpha1: (i) fails?")
	}
	if L%c.f != 0 || c.chi(alpha%c.f) == 1 {
		iiis = true
	}
	for _, p := range c.Sminus {
		if L%p != 0 && (noRoom || c.room(p, g) >= 1) {
			iiis = true
		}
	}
	return
}

// thm2: a is PW-true iff [s in {1,2} or s prime = 1 mod 8] and (s/q) = 1 for every odd prime q | a, q not dividing s.
func thm2(a uint64) bool {
	s := sqfPart(a)
	if !(s == 1 || s == 2 || (isPrime(s) && s%8 == 1)) {
		return false
	}
	for _, q := range primesOf(a) {
		if q != 2 && s%q != 0 && legendre(s, q) != 1 {
			return false
		}
	}
	return true
}

// control: the same with "= 1 mod 4" in place of "= 1 mod 8" (must be refuted by the census).
func thm2Wrong(a uint64) bool {
	s := sqfPart(a)
	if !(s == 1 || s == 2 || (isPrime(s) && s%4 == 1)) {
		return false
	}
	for _, q := range primesOf(a) {
		if q != 2 && s%q != 0 && legendre(s, q) != 1 {
			return false
		}
	}
	return true
}

// T1 and T2 separately (note's form)
func (c *critInfo) T1() bool { return len(c.Sminus) == 0 }
func (c *critInfo) T2() bool {
	f := c.f
	if f == 1 {
		return true
	}
	return len(factor(f)) == 1
}

// t0 of Theorem 3 for a failing class.
func (c *critInfo) t0(r, m uint64) uint64 {
	g := gcd(r, m)
	Q := m / g
	t := uint64(1)
	for _, x := range factor(c.f) {
		if Q%x.p != 0 {
			t *= x.p
		}
	}
	for _, p := range c.Sminus {
		if Q%p != 0 {
			t *= p
		}
	}
	return t
}

// the two factors of t0: product over P_miss, product over S- primes not dividing Q (controls)
func (c *critInfo) t0parts(r, m uint64) (uint64, uint64) {
	g := gcd(r, m)
	Q := m / g
	t1, t2 := uint64(1), uint64(1)
	for _, x := range factor(c.f) {
		if Q%x.p != 0 {
			t1 *= x.p
		}
	}
	for _, p := range c.Sminus {
		if Q%p != 0 {
			t2 *= p
		}
	}
	return t1, t2
}
