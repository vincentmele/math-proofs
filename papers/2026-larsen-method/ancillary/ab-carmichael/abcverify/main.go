// abcverify: independent checks of the lists written by abcsieve. Shares no code with abcsieve.
//
//   -mode list -a A -b B < file : for each line "n p1 ... pk", re-factor n by trial division (6k±1 wheel), check
//                                 that the listed factors are exactly its prime factors, and check the definition
//                                 from scratch with math/big: n > 1, not prime, squarefree, n != b, gcd(n, b) = 1,
//                                 and p - a | n - b for every prime p | n. Prints the number of failures.
//   -mode brute -a A -b B -M X  : brute force: a smallest-prime-factor sieve to X, every n <= X tested from the
//                                 definition (all n, even ones included); prints the (a,b)-Carmichael numbers
//                                 prime to b, one per line (n only).
package main

import (
	"bufio"
	"flag"
	"fmt"
	"math/big"
	"os"
	"strconv"
	"strings"
)

func factorTD(n uint64) []uint64 {
	var fs []uint64
	for _, d := range []uint64{2, 3} {
		for n%d == 0 {
			fs = append(fs, d)
			n /= d
		}
	}
	for d := uint64(5); d*d <= n; d += 6 {
		for _, e := range []uint64{d, d + 2} {
			for n%e == 0 {
				fs = append(fs, e)
				n /= e
			}
		}
	}
	if n > 1 {
		fs = append(fs, n)
	}
	return fs
}

func gcd(x, y int64) int64 {
	if x < 0 {
		x = -x
	}
	if y < 0 {
		y = -y
	}
	for y != 0 {
		x, y = y, x%y
	}
	return x
}

// check the definition; fs = prime factors with multiplicity (increasing)
func isAB(a, b int64, n uint64, fs []uint64) bool {
	if n <= 1 || len(fs) < 2 {
		return false
	}
	for i := 1; i < len(fs); i++ {
		if fs[i] == fs[i-1] {
			return false
		}
	}
	if int64(n) == b {
		return false
	}
	if gcd(int64(n), b) != 1 {
		return false
	}
	nb := new(big.Int).Sub(new(big.Int).SetUint64(n), big.NewInt(b))
	for _, p := range fs {
		d := new(big.Int).Sub(new(big.Int).SetUint64(p), big.NewInt(a))
		if d.Sign() == 0 {
			if nb.Sign() != 0 {
				return false
			}
			continue
		}
		if new(big.Int).Rem(nb, d).Sign() != 0 {
			return false
		}
	}
	return true
}

func main() {
	mode := flag.String("mode", "list", "list|brute")
	a := flag.Int64("a", 1, "a")
	b := flag.Int64("b", 1, "b")
	M := flag.Uint64("M", 10000000, "brute bound")
	flag.Parse()
	switch *mode {
	case "list":
		sc := bufio.NewScanner(os.Stdin)
		sc.Buffer(make([]byte, 1<<20), 1<<20)
		lines, fails := 0, 0
		var prev uint64
		for sc.Scan() {
			f := strings.Fields(sc.Text())
			if len(f) == 0 {
				continue
			}
			lines++
			n, _ := strconv.ParseUint(f[0], 10, 64)
			fs := factorTD(n)
			ok := len(fs) == len(f)-1
			if ok {
				for i, s := range f[1:] {
					v, _ := strconv.ParseUint(s, 10, 64)
					if v != fs[i] {
						ok = false
					}
				}
			}
			if !ok || !isAB(*a, *b, n, fs) || n <= prev {
				fails++
				fmt.Fprintf(os.Stderr, "FAIL %s\n", sc.Text())
			}
			prev = n
		}
		fmt.Printf("a=%d b=%d: checked %d lines, %d failures\n", *a, *b, lines, fails)
	case "brute":
		X := *M
		spf := make([]uint32, X+1)
		for i := uint64(2); i <= X; i++ {
			if spf[i] == 0 {
				for j := i; j <= X; j += i {
					if spf[j] == 0 {
						spf[j] = uint32(i)
					}
				}
			}
		}
		w := bufio.NewWriter(os.Stdout)
		for n := uint64(2); n <= X; n++ {
			var fs []uint64
			r := n
			for r > 1 {
				p := uint64(spf[r])
				fs = append(fs, p)
				r /= p
			}
			if isAB(*a, *b, n, fs) {
				fmt.Fprintln(w, n)
			}
		}
		w.Flush()
	}
}
