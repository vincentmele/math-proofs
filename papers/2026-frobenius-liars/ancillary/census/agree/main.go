// Check the denominators of the program-agreement counts quoted in Section 8.1 of
// the paper (4,776,170 and 6,620,927). The text says the first program evaluated
// Theorem 2.1 exactly at every n <= 10^7 and at every n == 1 mod 1009 (run to 10^9) or
// mod 10007 (run to 5*10^10) above 10^7. This program counts the odd composites in those
// sets (and, for comparison, all odd n). Primality: math/big ProbablyPrime(0), which the Go
// documentation states is exact below 2^64; a sieve control below 10^7 cross-checks it.
// Counts only.
package main

import (
	"fmt"
	"math/big"
)

func isPrime(n uint64) bool { return new(big.Int).SetUint64(n).ProbablyPrime(0) }

func main() {
	const base = 10000000
	// control: primes up to 10^7 by sieve vs ProbablyPrime at every n == 1 mod 1009
	comp := make([]bool, base+1)
	for i := 2; i*i <= base; i++ {
		if !comp[i] {
			for j := i * i; j <= base; j += i {
				comp[j] = true
			}
		}
	}
	mism := 0
	oddCompBase := 0
	for n := 3; n <= base; n += 2 {
		if comp[n] {
			oddCompBase++
		}
		if n%1009 == 1 && isPrime(uint64(n)) == comp[n] {
			mism++
		}
	}
	fmt.Printf("control: sieve vs ProbablyPrime at n == 1 mod 1009, n <= 10^7: %d mismatches\n", mism)
	fmt.Printf("odd composites <= 10^7: %d\n", oddCompBase)
	for _, c := range []struct{ q, X uint64 }{{1009, 1000000000}, {10007, 50000000000}} {
		var oddComp, oddAll uint64
		// n == 1 mod q and odd  <=>  n == 1 mod 2q (q odd)
		start := uint64(base) + 1
		r := (start - 1) % (2 * c.q)
		n := start
		if r != 0 {
			n = start + (2*c.q - r)
		}
		for ; n <= c.X; n += 2 * c.q {
			oddAll++
			if !isPrime(n) {
				oddComp++
			}
		}
		fmt.Printf("q=%d, 10^7 < n <= %d, n == 1 mod q, n odd: %d numbers, %d composite; 10^7-base + composites = %d; + all odd = %d\n",
			c.q, c.X, oddAll, oddComp, uint64(oddCompBase)+oddComp, uint64(oddCompBase)+oddAll)
	}
}
