// The explicit failing classes of Theorem 2 (type B from a prime of S_-, type A from an auxiliary
// prime q with l_a(q) odd, gcd(l_a(q), s) > 1 and f not dividing l_a(q)).
package main

type famClass struct {
	r, m    int64
	typ     byte
	q, l, p int64 // type A: auxiliary prime, its order, the prime of s used; type B: p in S_-
}

// typeB: p in S_-; g = 2 p^{v_p(a)} (p odd), 2^{v_2(a)} (p = 2, a even), 4 (p = 2, a odd);
// Q = lcm(f, rad(2a)/p); R the least unit mod Q with chi(R) = -1. Returns ok = false if S_- is empty.
func typeB(a int64, wantChi int) (famClass, bool) {
	b := newBase(a)
	if len(b.sminus) == 0 {
		return famClass{}, false
	}
	p := b.sminus[0]
	var g int64
	switch {
	case p != 2:
		g = 2 * ipow(p, vp(a, p))
	case a%2 == 0:
		g = ipow(2, vp(a, 2))
	default:
		g = 4
	}
	Q := lcm(b.f, rad(2*a)/p)
	for R := int64(1); R <= Q; R++ {
		if gcd(R, Q) != 1 {
			continue
		}
		if b.chi(R) == wantChi {
			return famClass{r: modp(g*R, g*Q), m: g * Q, typ: 'B', p: p}, true
		}
	}
	return famClass{}, false
}

// typeA: search odd primes q <= qmax, q not dividing a, with l = l_a(q) odd, an odd prime p | gcd(l, s), f not
// dividing l. g = 2q, Q = f/p if general == false (valid when S_- is empty), else lcm(f, rad(2a))/p.
// R: unit mod Q with R = g^{-1} mod gcd(l, Q) (condition (i)) and chi(alpha_1) = wantChi.
// Returns the class of least modulus among the first `tries` admissible q.
func typeA(a, qmax int64, general bool, wantChi int, tries int) (famClass, bool) {
	b := newBase(a)
	best := famClass{}
	found := 0
	for q := int64(3); q <= qmax && found < tries; q += 2 {
		if a%q == 0 || !isPrime(q) {
			continue
		}
		l := orderMod(a, q)
		if l%2 == 0 || l%b.f == 0 {
			continue
		}
		cands := []int64{}
		for _, p := range primesOf(gcd(l, b.s)) {
			if p != 2 {
				cands = append(cands, p)
			}
		}
		if len(cands) == 0 {
			continue
		}
		found++
		g := 2 * q
		for _, p := range cands {
			var Q int64
			if general {
				Q = lcm(b.f, rad(2*a)) / p
			} else {
				Q = b.f / p
			}
			h := gcd(l, Q)
			ginvh, _ := modinv(g, h)
			ginvl, _ := modinv(g, l)
			for R := int64(1); R <= Q; R++ {
				if gcd(R, Q) != 1 || modp(R, h) != ginvh {
					continue
				}
				alpha, _, ok := crt(R, Q, ginvl, l)
				if !ok {
					continue
				}
				if b.chi(alpha) == wantChi {
					c := famClass{r: modp(g*R, g*Q), m: g * Q, typ: 'A', q: q, l: l, p: p}
					if best.m == 0 || c.m < best.m {
						best = c
					}
					break
				}
			}
		}
	}
	return best, best.m != 0
}
