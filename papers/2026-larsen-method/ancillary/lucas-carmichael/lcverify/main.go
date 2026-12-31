// lcverify: independent check of a list of Lucas–Carmichael numbers. Shares no code with lcsieve.
//
// Mode "list": reads lines "n p1 ... pk" from stdin. For each line it re-factors n by trial division up to its
// cube root plus a Miller–Rabin test (deterministic for 64-bit, bases 2,3,5,7,11,13,17,19,23,29,31,37) on the
// cofactor, checks that the factors agree with the line, that n is squarefree with >= 2 prime factors, and that
// p+1 | n+1 for each p, using math/big for n+1 and p+1. It also checks the list is strictly increasing.
//
// Mode "brute": lists every Lucas–Carmichael number <= B by a smallest-prime-factor sieve (a different
// enumeration), one per line, for comparison with the head of the list.
//
// Usage: lcverify -mode list < lc.txt ; lcverify -mode brute -B 10000000 > brute.txt
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math/big"
	"math/bits"
	"os"
	"strconv"
	"strings"
)

func mulmod(a, b, m uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	_, r := bits.Div64(hi%m, lo, m)
	return r
}

func powmod(a, e, m uint64) uint64 {
	r := uint64(1) % m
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

func isPrime(n uint64) bool {
	if n < 2 {
		return false
	}
	for _, p := range []uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} {
		if n%p == 0 {
			return n == p
		}
	}
	d, s := n-1, 0
	for d%2 == 0 {
		d /= 2
		s++
	}
	for _, a := range []uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} {
		x := powmod(a, d, n)
		if x == 1 || x == n-1 {
			continue
		}
		ok := false
		for i := 1; i < s; i++ {
			x = mulmod(x, x, n)
			if x == n-1 {
				ok = true
				break
			}
		}
		if !ok {
			return false
		}
	}
	return true
}

// factor by trial division to the cube root, then the cofactor is 1, a prime, or a product of two primes > cube
// root; in the last case it is split by trial division up to its square root (slow but only for rare cases).
func factor(n uint64) []uint64 {
	var fs []uint64
	x := n
	for p := uint64(2); p*p*p <= n && p*p <= x; p++ {
		for x%p == 0 {
			fs = append(fs, p)
			x /= p
		}
	}
	if x == 1 {
		return fs
	}
	if isPrime(x) {
		return append(fs, x)
	}
	// x = a*b with a,b > cuberoot(n): trial divide
	for p := uint64(2); p*p <= x; p++ {
		if x%p == 0 {
			return append(fs, p, x/p)
		}
	}
	return append(fs, x)
}

func checkLC(n uint64, fs []uint64) error {
	if len(fs) < 2 {
		return fmt.Errorf("%d: fewer than 2 prime factors", n)
	}
	prod := uint64(1)
	for i, p := range fs {
		if i > 0 && fs[i-1] >= p {
			return fmt.Errorf("%d: not squarefree or unsorted", n)
		}
		prod *= p
	}
	if prod != n {
		return fmt.Errorf("%d: factors do not multiply to n", n)
	}
	N1 := new(big.Int).SetUint64(n)
	N1.Add(N1, big.NewInt(1))
	for _, p := range fs {
		P1 := new(big.Int).SetUint64(p)
		P1.Add(P1, big.NewInt(1))
		if new(big.Int).Mod(N1, P1).Sign() != 0 {
			return fmt.Errorf("%d: %d+1 does not divide n+1", n, p)
		}
	}
	return nil
}

func main() {
	mode := flag.String("mode", "list", "list or brute")
	B := flag.Uint64("B", 10000000, "bound for brute")
	flag.Parse()
	if *mode == "brute" {
		spf := make([]uint32, *B+1)
		for i := uint64(2); i <= *B; i++ {
			if spf[i] == 0 {
				for j := i; j <= *B; j += i {
					if spf[j] == 0 {
						spf[j] = uint32(i)
					}
				}
			}
		}
		w := bufio.NewWriter(os.Stdout)
		cnt := 0
		for n := uint64(2); n <= *B; n++ {
			x := n
			var fs []uint64
			ok := true
			for x > 1 {
				p := uint64(spf[x])
				x /= p
				if x%p == 0 {
					ok = false
					break
				}
				fs = append(fs, p)
			}
			if !ok || len(fs) < 2 {
				continue
			}
			good := true
			for _, p := range fs {
				if (n+1)%(p+1) != 0 {
					good = false
					break
				}
			}
			if good {
				fmt.Fprintln(w, n)
				cnt++
			}
		}
		w.Flush()
		fmt.Fprintf(os.Stderr, "brute B=%d: %d\n", *B, cnt)
		return
	}
	sc := bufio.NewScanner(os.Stdin)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	var prev uint64
	cnt, bad := 0, 0
	for sc.Scan() {
		f := strings.Fields(sc.Text())
		if len(f) == 0 {
			continue
		}
		n, _ := strconv.ParseUint(f[0], 10, 64)
		var listed []uint64
		for _, s := range f[1:] {
			v, _ := strconv.ParseUint(s, 10, 64)
			listed = append(listed, v)
		}
		if n <= prev {
			fmt.Fprintf(os.Stderr, "not increasing at %d\n", n)
			bad++
		}
		prev = n
		fs := factor(n)
		if len(fs) != len(listed) {
			fmt.Fprintf(os.Stderr, "%d: factorisation differs %v vs %v\n", n, fs, listed)
			bad++
			continue
		}
		for i := range fs {
			if fs[i] != listed[i] {
				fmt.Fprintf(os.Stderr, "%d: factorisation differs %v vs %v\n", n, fs, listed)
				bad++
				break
			}
		}
		if err := checkLC(n, fs); err != nil {
			fmt.Fprintln(os.Stderr, err)
			bad++
		}
		cnt++
	}
	fmt.Printf("checked %d lines, %d failures\n", cnt, bad)
}
