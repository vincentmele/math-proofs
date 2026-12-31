// Multipliers for Larsen's Lemma 18 (Theorem 1, reduced classes) and
// single-prime multipliers for (a,b) = (-1, -s^2).  Counts only.
//
// Subcommands:
//   thm1 -M 100 -pmax 100000 -small 400 -kmax 3
//        For every m in [2,M] and every reduced class r mod m (g = 1, so Larsen's a = r,
//        q = m): classify r as S0 (r has odd order mod m: P = 1), S1 (predicted to have a
//        single-prime multiplier: 4 does not divide m or r = 3 mod 4, and r != 1 mod l for
//        every Fermat prime l | m), or neither.  Then search for the least single prime
//        p <= pmax meeting Lemma 18's conclusion, and, if none, for a product of at most kmax
//        primes below `small`.  Lemma 18's conclusion for g = 1 is checked from the
//        definition by two independent order tests.
//   ab -X 10000000 -s 3,5,7,9,81,6561
//        For a = -1, b = -s^2: count primes r <= X, r = 1 mod 4, for which P = r is an
//        admissible multiplier (Definition 1.2 of the manuscript), and the same count with
//        the congruence sieve condition "(r+1)/2 has no prime factor = 1 mod 2^(k+1)".
package main

import (
	"flag"
	"fmt"
	"math/big"
	"os"
	"sort"
	"strconv"
	"strings"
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

func lcm(a, b int64) int64 { return a / gcd(a, b) * b }

// mulmod: operands < 2^31 in every use here (moduli <= 1e7), so the product is < 2^62.
func mulmod(a, b, m int64) int64 { return (a % m) * (b % m) % m }

func powmod(b, e, m int64) int64 {
	if m == 1 {
		return 0
	}
	b %= m
	if b < 0 {
		b += m
	}
	r := int64(1)
	for e > 0 {
		if e&1 == 1 {
			r = mulmod(r, b, m)
		}
		b = mulmod(b, b, m)
		e >>= 1
	}
	return r
}

func factor(n int64) map[int64]int {
	f := map[int64]int{}
	for p := int64(2); p*p <= n; p++ {
		for n%p == 0 {
			f[p]++
			n /= p
		}
	}
	if n > 1 {
		f[n]++
	}
	return f
}

// carmichael lambda
func lambda(n int64) int64 {
	l := int64(1)
	for p, e := range factor(n) {
		var t int64
		if p == 2 {
			switch {
			case e == 1:
				t = 1
			case e == 2:
				t = 2
			default:
				t = int64(1) << uint(e-2)
			}
		} else {
			t = p - 1
			for i := 1; i < e; i++ {
				t *= p
			}
		}
		l = lcm(l, t)
	}
	return l
}

func oddPart(n int64) int64 {
	for n%2 == 0 {
		n /= 2
	}
	return n
}

// test A: u has odd order mod n  <=>  u^(odd part of lambda(n)) = 1 (n >= 1, gcd(u,n)=1)
func oddOrderA(u, n int64) bool {
	if n == 1 {
		return true
	}
	return powmod(u, oddPart(lambda(n)), n) == 1
}

// test B (independent): brute-force multiplicative order, parity
func oddOrderB(u, n int64) bool {
	if n == 1 {
		return true
	}
	u %= n
	if u < 0 {
		u += n
	}
	x := u
	k := int64(1)
	for x != 1 {
		x = x * u % n
		k++
		if k > n {
			panic("not a unit")
		}
	}
	return k%2 == 1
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

func inv(a, m int64) int64 {
	// extended Euclid
	g, x, _ := egcd(((a%m)+m)%m, m)
	if g != 1 {
		panic("no inverse")
	}
	return ((x % m) + m) % m
}

func egcd(a, b int64) (int64, int64, int64) {
	if b == 0 {
		return a, 1, 0
	}
	g, x, y := egcd(b, a%b)
	return g, y, x - (a/b)*y
}

var fermat = []int64{3, 5, 17, 257, 65537}

// Lemma 18's conclusion for g = 1, class r mod m, multiplier P (list of distinct primes).
// Returns (ok by test A, ok by test B).
func lemma18(r, m int64, ps []int64) (bool, bool) {
	P := int64(1)
	L := int64(1)
	for _, p := range ps {
		if p%4 != 3 { // lambda(P)/2 odd requires every p = 3 mod 4
			return false, false
		}
		P *= p
		L = lcm(L, (p-1)/2)
	}
	if gcd(P, m) != 1 || gcd(L, 2*m) != 1 || gcd(P, L) != 1 {
		return false, false
	}
	u := mulmod(inv(r, m), P, m) // r^{-1} P mod m
	v := P % L                    // gP with g = 1, mod L
	if L == 1 {
		v = 0
	}
	a := oddOrderA(u, m) && (L == 1 || oddOrderA(v, L))
	// test B (brute-force orders) is slow for large L: run it on every hit and on a
	// sample of 1 in 37 misses; otherwise report it equal to A.
	sampleCtr++
	if !a && sampleCtr%37 != 0 {
		return a, a
	}
	nB++
	b := oddOrderB(u, m) && (L == 1 || oddOrderB(v, L))
	return a, b
}

var sampleCtr, nB int

func predS1(r, m int64, dropFermat bool) bool {
	if m%4 == 0 && r%4 != 3 {
		return false
	}
	if !dropFermat {
		for _, l := range fermat {
			if m%l == 0 && r%l == 1 {
				return false
			}
		}
	}
	return true
}

func thm1(args []string) {
	fs := flag.NewFlagSet("thm1", flag.ExitOnError)
	M := fs.Int64("M", 100, "max modulus")
	pmax := fs.Int64("pmax", 100000, "single-prime search bound")
	small := fs.Int64("small", 400, "prime bound for multi-prime search")
	kmax := fs.Int("kmax", 3, "max primes in multi-prime search")
	drop := fs.Bool("dropFermat", false, "control: drop the Fermat condition from the prediction")
	fs.Parse(args)

	var smallP []int64
	for p := int64(3); p < *small; p++ {
		if p%4 == 3 && isPrime(p) {
			smallP = append(smallP, p)
		}
	}
	var singleP []int64
	for p := int64(3); p <= *pmax; p += 4 {
		if isPrime(p) {
			singleP = append(singleP, p)
		}
	}
	var tot, nS0, nS1, nSingle, badA, badB, disagreeAB, nMultiNeed, nMulti, nNone int
	var unresolved []string
	for m := int64(2); m <= *M; m++ {
		for r := int64(1); r < m; r++ {
			if gcd(r, m) != 1 {
				continue
			}
			tot++
			s0a := oddOrderA(r, m)
			if s0a != oddOrderB(r, m) {
				disagreeAB++
			}
			if s0a {
				nS0++
				continue
			}
			pred := predS1(r, m, *drop)
			if pred {
				nS1++
			}
			found := false
			for _, p := range singleP {
				a, b := lemma18(r, m, []int64{p})
				if a != b {
					disagreeAB++
				}
				if a {
					found = true
					break
				}
			}
			if found {
				nSingle++
			}
			if pred && !found {
				badA++ // predicted single prime, none found below pmax
			}
			if !pred && found {
				badB++ // found single prime where prediction says impossible
			}
			if found {
				continue
			}
			nMultiNeed++
			// multi-prime search: k = 2..kmax primes from smallP, least product first
			var best []int64
			bestP := int64(-1)
			var rec func(start int, cur []int64, prod int64)
			rec = func(start int, cur []int64, prod int64) {
				if len(cur) >= 2 {
					a, b := lemma18(r, m, cur)
					if a != b {
						disagreeAB++
					}
					if a && (bestP < 0 || prod < bestP) {
						bestP = prod
						best = append([]int64(nil), cur...)
					}
				}
				if len(cur) == *kmax {
					return
				}
				for i := start; i < len(smallP); i++ {
					rec(i+1, append(cur, smallP[i]), prod*smallP[i])
				}
			}
			rec(0, nil, 1)
			if bestP > 0 {
				nMulti++
				if m <= 24 {
					unresolved = append(unresolved, fmt.Sprintf("%d mod %d: P=%v", r, m, best))
				}
			} else {
				nNone++
				unresolved = append(unresolved, fmt.Sprintf("%d mod %d: none", r, m))
			}
		}
	}
	fmt.Printf("thm1 M=%d pmax=%d small=%d kmax=%d dropFermat=%v\n", *M, *pmax, *small, *kmax, *drop)
	fmt.Printf("reduced classes (g=1): %d\n", tot)
	fmt.Printf("  S0 (r odd order mod m, P=1): %d\n", nS0)
	fmt.Printf("  not S0, predicted S1: %d\n", nS1)
	fmt.Printf("  not S0, single prime found (p<=pmax): %d\n", nSingle)
	fmt.Printf("  predicted S1 but no single prime found: %d\n", badA)
	fmt.Printf("  single prime found but not predicted S1: %d\n", badB)
	fmt.Printf("  test A / test B disagreements: %d (test B run %d times)\n", disagreeAB, nB)
	fmt.Printf("  needing >=2 primes: %d; explicit P found (<=%d primes < %d): %d; none found: %d\n",
		nMultiNeed, *kmax, *small, nMulti, nNone)
	sort.Strings(unresolved)
	for _, s := range unresolved {
		fmt.Println("   ", s)
	}
}

// ---------- (a,b) = (-1,-s^2) single-prime census ----------

func ab(args []string) {
	fs := flag.NewFlagSet("ab", flag.ExitOnError)
	X := fs.Int64("X", 10000000, "bound for r")
	slist := fs.String("s", "3,5,7,9,81,6561", "values of s")
	fs.Parse(args)
	N := *X/2 + 2
	spf := make([]int32, N+1)
	for i := int64(2); i <= N; i++ {
		if spf[i] == 0 {
			for j := i; j <= N; j += i {
				if spf[j] == 0 {
					spf[j] = int32(i)
				}
			}
		}
	}
	// prime sieve up to X
	comp := make([]bool, *X+1)
	for i := int64(2); i*i <= *X; i++ {
		if !comp[i] {
			for j := i * i; j <= *X; j += i {
				comp[j] = true
			}
		}
	}
	lam := func(n int64) int64 { // lambda via spf
		l := int64(1)
		for n > 1 {
			p := int64(spf[n])
			e := 0
			pe := int64(1)
			for n%p == 0 {
				n /= p
				e++
				pe *= p
			}
			var t int64
			if p == 2 {
				switch {
				case e == 1:
					t = 1
				case e == 2:
					t = 2
				default:
					t = pe / 4
				}
			} else {
				t = pe / p * (p - 1)
			}
			l = lcm(l, t)
		}
		return l
	}
	fmt.Printf("ab census X=%d, a=-1, b=-s^2, P=r single prime, r = 1 mod 4\n", *X)
	// math/big cross-check of powmod on a sample
	bad := 0
	for i := int64(1); i < 2000; i++ {
		b0, e0, m0 := 3*i+7, 1000003*i+11, *X-i
		want := new(big.Int).Exp(big.NewInt(b0), big.NewInt(e0), big.NewInt(m0)).Int64()
		if powmod(b0, e0, m0) != want {
			bad++
		}
	}
	fmt.Printf("powmod vs math/big mismatches on 1999 samples: %d\n", bad)
	for _, ss := range strings.Split(*slist, ",") {
		s, _ := strconv.ParseInt(ss, 10, 64)
		b := -s * s
		v := s * s // ab = s^2
		// k = largest with s^2 a 2^k-th power of an integer
		k := 0
		t := v
		for {
			r := isqrt(t)
			if r*r == t && r > 1 {
				k++
				t = r
			} else {
				break
			}
		}
		var nr, nadm, nsieve, nsieveAdm, nsieveNotAdm int64
		for r := int64(5); r <= *X; r += 4 {
			if comp[r] || s%r == 0 {
				continue
			}
			nr++
			M := (r + 1) / 2
			if gcd(M, s) != 1 { // condition (ii): M prime to bP
				// also (r,M)=1 automatically
				goto sieveonly
			}
			if powmod(v, oddPart(lam(M)), M) == 1 || M == 1 {
				nadm++
			}
		sieveonly:
			// congruence sieve: no prime factor = 1 mod 2^(k+1), and gcd(M, s) = 1
			if gcd(M, s) == 1 {
				ok := true
				n := M
				mod := int64(1) << uint(k+1)
				for n > 1 {
					p := int64(spf[n])
					if p%mod == 1 {
						ok = false
					}
					for n%p == 0 {
						n /= p
					}
				}
				if ok {
					nsieve++
					if powmod(v, oddPart(lam(M)), M) == 1 {
						nsieveAdm++
					} else {
						nsieveNotAdm++
					}
				}
			}
		}
		_ = b
		fmt.Printf("s=%d (s^2 = t^(2^%d)): primes r: %d; admissible P=r: %d (%.4f); "+
			"(r+1)/2 free of primes = 1 mod 2^%d: %d (%.4f), of which admissible %d, not admissible %d\n",
			s, k, nr, nadm, float64(nadm)/float64(nr), k+1, nsieve, float64(nsieve)/float64(nr), nsieveAdm, nsieveNotAdm)
	}
}

func isqrt(n int64) int64 {
	if n < 0 {
		return -1
	}
	r := int64(0)
	for (r+1)*(r+1) <= n {
		r++
		if r > 1<<20 {
			// fall back
			x := new(big.Int).Sqrt(big.NewInt(n))
			return x.Int64()
		}
	}
	return r
}

// device: the reduced-class device n = p*Pi, p = r mod m prime, a0 = -1 mod q0 = lcm(4,m,p-1),
// l0 = 2.  Checks the algebra for every reduced r mod m, m <= M: (a0-1,q0) = 2, ord(a0) = 2,
// and for test values Pi = 1 + q0*t (any Pi with an even number of primes = a0 mod q0 is
// = 1 mod q0) that n = p*Pi = r mod m and p-1 | n-1.  Control: Pi = a0 (odd number of primes)
// must fail p-1 | n-1 or n = r mod m for some class.
func device(args []string) {
	fs := flag.NewFlagSet("device", flag.ExitOnError)
	M := fs.Int64("M", 100, "max modulus")
	fs.Parse(args)
	var classes, ok, ctrlFail int
	for m := int64(2); m <= *M; m++ {
		for r := int64(1); r < m; r++ {
			if gcd(r, m) != 1 {
				continue
			}
			classes++
			p := r
			for p <= m || !isPrime(p) {
				p += m
			}
			q0 := lcm(lcm(4, m), p-1)
			a0 := q0 - 1
			good := gcd(a0-1, q0) == 2 && mulmod(a0, a0, q0) == 1
			for t := int64(0); t < 5 && good; t++ {
				Pi := 1 + q0*t
				n := new(big.Int).Mul(big.NewInt(p), big.NewInt(Pi))
				nm := new(big.Int).Mod(n, big.NewInt(m)).Int64()
				nm1 := new(big.Int).Mod(new(big.Int).Sub(n, big.NewInt(1)), big.NewInt(p-1)).Int64()
				if nm != r || nm1 != 0 {
					good = false
				}
			}
			if good {
				ok++
			}
			// control: Pi = a0 (odd omega)
			n := new(big.Int).Mul(big.NewInt(p), big.NewInt(a0))
			nm := new(big.Int).Mod(n, big.NewInt(m)).Int64()
			nm1 := new(big.Int).Mod(new(big.Int).Sub(n, big.NewInt(1)), big.NewInt(p-1)).Int64()
			if nm != r || nm1 != 0 {
				ctrlFail++
			}
		}
	}
	fmt.Printf("device M=%d: reduced classes %d, algebra checks passed %d; control (odd omega) fails in %d classes\n",
		*M, classes, ok, ctrlFail)
}

func main() {
	if len(os.Args) < 2 {
		fmt.Println("usage: lemma18 thm1|ab|device [flags]")
		os.Exit(2)
	}
	switch os.Args[1] {
	case "thm1":
		thm1(os.Args[2:])
	case "ab":
		ab(os.Args[2:])
	case "device":
		device(os.Args[2:])
	default:
		fmt.Println("unknown subcommand")
		os.Exit(2)
	}
}
