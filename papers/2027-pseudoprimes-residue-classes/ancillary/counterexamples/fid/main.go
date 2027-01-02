// Independent check of PW's conditions (published version, (1.1) p. 54, Jacobi
// condition p. 55) and of condition (iii*) at the instances the Lean file uses.
// Written without reading the Lean proofs' arithmetic or the other check programs.
package main

import (
	"fmt"
	"math/big"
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
	return a
}

// coprime part: strip from n every prime that divides a (independent of "largest divisor").
func cp(a, n int64) int64 {
	for {
		d := gcd(n, a)
		if d == 1 {
			return n
		}
		n /= d
	}
}

func ord(a, n int64) int64 {
	if n == 1 {
		return 1
	}
	if gcd(a, n) != 1 {
		panic("ord: not coprime")
	}
	x := a % n
	k := int64(1)
	for x != 1 {
		x = x * (a % n) % n
		k++
	}
	return k
}

func jacobi(a, n int64) int {
	if n <= 0 || n%2 == 0 {
		panic("jacobi: n")
	}
	a %= n
	if a < 0 {
		a += n
	}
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

func vp(p, n int64) int {
	if n == 0 {
		return 1 << 30
	}
	v := 0
	for n%p == 0 {
		n /= p
		v++
	}
	return v
}

func primesOf(n int64) []int64 {
	var ps []int64
	for p := int64(2); p*p <= n; p++ {
		if n%p == 0 {
			ps = append(ps, p)
			for n%p == 0 {
				n /= p
			}
		}
	}
	if n > 1 {
		ps = append(ps, n)
	}
	return ps
}

type conds struct {
	g, ga, ell, h int64
	H, G, J       bool
	witness       int64
}

func pw(a, r, m int64) conds {
	var c conds
	c.g = gcd(r, m)
	c.ga = cp(a, c.g)
	c.ell = ord(a, c.ga)
	c.h = gcd(c.ell, m)
	c.H = (r-1)%c.h == 0 // r-1 in Z (Go % keeps sign; zero test is exact)
	c.G = a%(c.g/c.ga) == 0
	c.J = true
	if c.g%2 == 0 {
		c.J = false
		for j := int64(0); j < 4096; j++ {
			k := r + j*m
			if k <= 0 {
				continue
			}
			if jacobi(a, cp(2*a, k)) == 1 {
				c.J = true
				c.witness = k
				break
			}
		}
	}
	return c
}

func lcm(a, b int64) int64 { return a / gcd(a, b) * b }

// (iii*) (the paper's Definition 4.1), as a finite search.
func iiiStar(a, r, m int64) (bool, string) {
	g := gcd(r, m)
	if g%2 != 0 {
		return true, "g odd"
	}
	q := m / g
	rg := r / g
	ps := primesOf(2 * a)
	// exponent caps: p | a -> v_p(g u) <= v_p(a); p = 2 not dividing a -> 2^{v2(gu)} | a-1 (G2)
	caps := make([]int, len(ps))
	for i, p := range ps {
		if a%p == 0 {
			caps[i] = vp(p, a) - vp(p, g)
		} else {
			caps[i] = vp(2, a-1) - vp(2, g)
		}
	}
	var tried []string
	var rec func(i int, u int64) (bool, string)
	rec = func(i int, u int64) (bool, string) {
		if i == len(ps) {
			if gcd(u, q) != 1 {
				return false, ""
			}
			G := g * u
			for _, p := range ps {
				if a%p == 0 && vp(p, G) > vp(p, a) {
					return false, ""
				}
			}
			ell := ord(a, cp(a, G))
			if ell%2 == 0 {
				tried = append(tried, fmt.Sprintf("u=%d:G2", u))
				return false, ""
			}
			if gcd(G, ell) != 1 {
				tried = append(tried, fmt.Sprintf("u=%d:G3", u))
				return false, ""
			}
			L := lcm(lcm(q, ell), 4*a)
			for b := int64(1); b <= L; b++ {
				if gcd(b, 2*a) != 1 || (b*u-rg)%q != 0 || (b*G-1)%ell != 0 {
					continue
				}
				if jacobi(a, b) == 1 {
					return true, fmt.Sprintf("u=%d beta=%d", u, b)
				}
			}
			tried = append(tried, fmt.Sprintf("u=%d:no-beta", u))
			return false, ""
		}
		pe := int64(1)
		for e := 0; e <= caps[i]; e++ {
			if ok, s := rec(i+1, u*pe); ok {
				return true, s
			}
			pe *= ps[i]
		}
		return false, ""
	}
	ok, s := rec(0, 1)
	if !ok {
		s = fmt.Sprint(tried)
	}
	return ok, s
}

func isPsp(a, n int64) bool {
	if n < 4 || big.NewInt(n).ProbablyPrime(30) {
		return false
	}
	A, N := big.NewInt(a), big.NewInt(n)
	return new(big.Int).Exp(A, N, N).Cmp(new(big.Int).Mod(A, N)) == 0
}

func fermat(a, n int64) bool { // a^{n-1} = 1 mod n
	N := big.NewInt(n)
	return new(big.Int).Exp(big.NewInt(a), big.NewInt(n-1), N).Cmp(big.NewInt(1%n)) == 0
}

func main() {
	fmt.Println("== PW conditions at the Lean instances (published (1.1) p.54, Jacobi p.55) ==")
	cases := [][3]int64{{3, 26, 104}, {5, 8, 20}, {5, 12, 20}, {13, 8, 52}, {3, 26, 52},
		{2, 15, 20}, {2, 0, 4}, {2, 6, 16}, {2, 0, 10}, {2, 0, 6}, {2, 6, 12}, {2, 0, 2}, {7, 3, 10}}
	for _, c := range cases {
		x := pw(c[0], c[1], c[2])
		s, _ := iiiStar(c[0], c[1], c[2])
		fmt.Printf("a=%d r=%d m=%d: g=%d g_a=%d ell=%d h=%d  H=%v G=%v J=%v (k=%d)  iii*=%v\n",
			c[0], c[1], c[2], x.g, x.ga, x.ell, x.h, x.H, x.G, x.J, x.witness, s)
	}
	fmt.Println("== (iii*) detail for the four classes and two census classes (must be false) ==")
	for _, c := range [][3]int64{{3, 26, 104}, {5, 8, 20}, {5, 12, 20}, {13, 8, 52}, {3, 26, 208}, {3, 130, 208}} {
		ok, s := iiiStar(c[0], c[1], c[2])
		fmt.Printf("a=%d %d mod %d: iii*=%v %s\n", c[0], c[1], c[2], ok, s)
	}
	fmt.Println("== named integers ==")
	for _, an := range [][2]int64{{3, 286}, {2, 161038}, {2, 341}, {5, 4}, {3, 6}, {5, 124}, {5, 5662}, {13, 4}, {3, 130}, {2, 161039}} {
		fmt.Printf("a=%d n=%d: a^n=a (PW def): %v   a^(n-1)=1: %v   gcd=%d\n", an[0], an[1], isPsp(an[0], an[1]), fermat(an[0], an[1]), gcd(an[0], an[1]))
	}
	fmt.Printf("286 mod 52 = %d, 286 mod 104 = %d, 286 mod 4 = %d; 10 mod 4 = %d, (3/5) = %d\n", 286%52, 286%104, 286%4, 10%4, jacobi(3, 5))
	fmt.Println("== Lemma N consistency on named pseudoprimes: every even m <= 400 with gcd(n mod m, m) even ==")
	for _, an := range [][2]int64{{3, 286}, {3, 6}, {5, 4}, {5, 124}, {5, 5662}, {13, 4}, {2, 161038}} {
		a, n := an[0], an[1]
		if !isPsp(a, n) {
			fmt.Println("not a psp", a, n)
			continue
		}
		tot, bad := 0, 0
		for m := int64(2); m <= 400; m += 2 {
			r := n % m
			if gcd(r, m)%2 != 0 {
				continue
			}
			tot++
			x := pw(a, r, m)
			s, _ := iiiStar(a, r, m)
			if !(x.H && x.G && x.J && s) {
				bad++
				fmt.Println("  VIOLATION", a, n, r, m, x.H, x.G, x.J, s)
			}
		}
		fmt.Printf("a=%d n=%d: %d classes, %d violations (must be 0)\n", a, n, tot, bad)
	}
}
