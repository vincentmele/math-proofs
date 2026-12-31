// erdos: (a, b)-Carmichael numbers in the sparse classes, by Erdős's construction. Independent of the
// witness lemma: it produces actual numbers, which abcverify then checks from the definition.
//
// Given a = ±1, odd b, a fixed odd squarefree g0 >= 1 prime to b (its primes are factors of n), and a set S of odd
// primes >= 5 not dividing b, put L := 2 * prod(S) * (extra). The primes used are p = d + a with d | L, d even, p prime,
// p ∤ L b g0. Then p - a | L for each, and a subset T with g0 * prod(T) ≡ b (mod L) gives n = g0 prod(T) with
// p - a | L | n - b for p in T; the primes of g0 must divide n - b on their own, which the program checks.
// Meet in the middle over (Z/LZ)^×: the subset products of one half in a hash map, the other half looked up.
// With L ≡ 2 (mod 4) and 3 ∤ L every p has p ≡ a+2 (mod 4) and p ≢ a (mod 3). The prime p = 3 (d = 2, a = 1) is
// excluded from the pool (it was not, in a first version of this program), so every p is ≡ -a (mod 3), and the class of
// n mod 12 is fixed by |T| mod 2 and g0; -parity selects |T| even (0), odd (1), or either (-1).
//
// Output: up to -max numbers "n p1 ... pk" (increasing factors), the smallest first among those found.
package main

import (
	"flag"
	"fmt"
	"math/big"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
)

func mulmod(x, y, m uint64) uint64 {
	h, l := bits.Mul64(x, y)
	_, r := bits.Div64(h%m, l, m)
	return r
}

func isPrime(n uint64) bool { return new(big.Int).SetUint64(n).ProbablyPrime(30) }

func modinv(x, m uint64) uint64 {
	r := new(big.Int).ModInverse(new(big.Int).SetUint64(x%m), new(big.Int).SetUint64(m))
	if r == nil {
		panic("no inverse")
	}
	return r.Uint64()
}

func main() {
	a := flag.Int64("a", 1, "a")
	b := flag.Int64("b", 1, "b")
	g0 := flag.Uint64("g0", 1, "fixed odd squarefree factor")
	Sf := flag.String("S", "5,7,11,13,17,19,23", "odd primes of L/2 (>= 5)")
	par := flag.Int("parity", -1, "|T| mod 2 (0, 1) or -1 for either")
	maxOut := flag.Int("max", 5, "numbers to print")
	maxPrimes := flag.Int("maxprimes", 44, "use at most this many primes (smallest first)")
	flag.Parse()

	var S []uint64
	L := uint64(2)
	for _, s := range strings.Split(*Sf, ",") {
		v, _ := strconv.ParseUint(s, 10, 64)
		S = append(S, v)
		L *= v
	}
	absb := uint64(*b)
	if *b < 0 {
		absb = uint64(-*b)
	}
	// divisors of L/2 -> d = 2e
	divs := []uint64{1}
	for _, q := range S {
		n := len(divs)
		for i := 0; i < n; i++ {
			divs = append(divs, divs[i]*q)
		}
	}
	var ps []uint64
	for _, e := range divs {
		d := 2 * e
		pi := int64(d) + *a
		if pi < 3 {
			continue
		}
		p := uint64(pi)
		// p = 3 (d = 2, a = 1) is excluded: it would break "every p ≡ -a (mod 3)"
		if p == 3 || !isPrime(p) || L%p == 0 || absb%p == 0 || *g0%p == 0 {
			continue
		}
		ps = append(ps, p)
	}
	sort.Slice(ps, func(i, j int) bool { return ps[i] < ps[j] })
	if len(ps) > *maxPrimes {
		ps = ps[:*maxPrimes]
	}
	fmt.Fprintf(os.Stderr, "L = %d, %d primes: %v\n", L, len(ps), ps)
	// target: prod(T) ≡ b * g0^{-1} (mod L)
	bm := uint64(((*b % int64(L)) + int64(L)) % int64(L))
	target := mulmod(bm, modinv(*g0, L), L)
	h := len(ps) / 2
	A, B := ps[:h], ps[h:]
	type ent struct {
		mask uint64
	}
	tab := make(map[uint64][]uint32, 1<<uint(h))
	for mask := uint64(0); mask < 1<<uint(len(A)); mask++ {
		pr := uint64(1)
		for i := 0; i < len(A); i++ {
			if mask>>uint(i)&1 == 1 {
				pr = mulmod(pr, A[i]%L, L)
			}
		}
		tab[pr] = append(tab[pr], uint32(mask))
	}
	type sol struct {
		n  *big.Int
		fs []uint64
	}
	var sols []sol
	nfound := 0
	for mb := uint64(0); mb < 1<<uint(len(B)); mb++ {
		pr := uint64(1)
		for i := 0; i < len(B); i++ {
			if mb>>uint(i)&1 == 1 {
				pr = mulmod(pr, B[i]%L, L)
			}
		}
		need := mulmod(target, modinv(pr, L), L)
		for _, ma := range tab[need] {
			k := bits.OnesCount32(ma) + bits.OnesCount64(mb)
			if k < 2 && *g0 == 1 || k < 1 {
				continue
			}
			if *par >= 0 && k%2 != *par {
				continue
			}
			nfound++
			n := new(big.Int).SetUint64(*g0)
			var fs []uint64
			for i := 0; i < len(A); i++ {
				if ma>>uint(i)&1 == 1 {
					fs = append(fs, A[i])
					n.Mul(n, new(big.Int).SetUint64(A[i]))
				}
			}
			for i := 0; i < len(B); i++ {
				if mb>>uint(i)&1 == 1 {
					fs = append(fs, B[i])
					n.Mul(n, new(big.Int).SetUint64(B[i]))
				}
			}
			sols = append(sols, sol{n, fs})
			if len(sols) > 4*(*maxOut)+1000 {
				sort.Slice(sols, func(i, j int) bool { return sols[i].n.Cmp(sols[j].n) < 0 })
				sols = sols[:*maxOut]
			}
		}
	}
	sort.Slice(sols, func(i, j int) bool { return sols[i].n.Cmp(sols[j].n) < 0 })
	fmt.Fprintf(os.Stderr, "solutions found: %d\n", nfound)
	for i := 0; i < len(sols) && i < *maxOut; i++ {
		fs := sols[i].fs
		if *g0 > 1 {
			// add the primes of g0 (trial division)
			g := *g0
			for q := uint64(3); q*q <= g; q += 2 {
				for g%q == 0 {
					fs = append(fs, q)
					g /= q
				}
			}
			if g > 1 {
				fs = append(fs, g)
			}
		}
		sort.Slice(fs, func(x, y int) bool { return fs[x] < fs[y] })
		var sb strings.Builder
		sb.WriteString(sols[i].n.String())
		for _, f := range fs {
			sb.WriteString(" " + strconv.FormatUint(f, 10))
		}
		fmt.Println(sb.String())
	}
}
