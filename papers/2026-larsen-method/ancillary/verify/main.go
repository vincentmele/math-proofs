// Independent verifier of the multiplier table (Definition 1.2 of the manuscript).
// Reads lines "a b P" and re-checks every condition from the definition, with math/big throughout:
//   P squarefree and odd; every prime r | P has r ∤ b and r ≡ a+2 (mod 4);
//   M = lcm((r-a)/2 : r | P) is coprime to bP; bP is not of the form -s^2 or -3s^2;
//   u = b·P^{-1} mod M has odd multiplicative order (u^(odd part of the group exponent) = 1, the exponent
//   computed here as lcm over prime powers l^e || M of l^(e-1)(l-1), by trial division).
// Must-fail control: the same table with b replaced by b-2 (or P by 1 or 3) must be rejected somewhere.
// usage: verify multipliers.txt
package main

import (
	"bufio"
	"fmt"
	"math/big"
	"os"
	"strings"
)

func factorize(n int64) map[int64]int {
	f := map[int64]int{}
	if n < 0 {
		n = -n
	}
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

func sqfreePart(n int64) int64 {
	if n < 0 {
		n = -n
	}
	s := int64(1)
	for p, e := range factorize(n) {
		if e%2 == 1 {
			s *= p
		}
	}
	return s
}

func inE(t int64) bool { s := sqfreePart(t); return t < 0 && (s == 1 || s == 3) }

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

func mod(a, m int64) int64 { r := a % m; if r < 0 { r += m }; return r }

// admissible re-checks Definition 1.2; returns "" if admissible, else the reason.
func admissible(a, b, P int64) string {
	if P <= 0 || P%2 == 0 {
		return "P not positive odd"
	}
	fp := factorize(P)
	M := int64(1)
	for r, e := range fp {
		if e > 1 {
			return "P not squarefree"
		}
		if b%r == 0 {
			return "r | b"
		}
		if mod(r-a, 4) != 2 {
			return "r != a+2 mod 4"
		}
		M = lcm(M, (r-a)/2)
	}
	if gcd(M, b*P) != 1 {
		return "gcd(M, bP) > 1"
	}
	if inE(b * P) {
		return "bP in E"
	}
	if M == 1 {
		return ""
	}
	// group exponent of (Z/M)^*: lcm of l^(e-1)(l-1); M is odd here
	ex := int64(1)
	for l, e := range factorize(M) {
		pe := int64(1)
		for i := 1; i < e; i++ {
			pe *= l
		}
		ex = lcm(ex, pe*(l-1))
	}
	for ex%2 == 0 {
		ex /= 2
	}
	bM, PM := big.NewInt(mod(b, M)), big.NewInt(mod(P, M))
	mm := big.NewInt(M)
	inv := new(big.Int).ModInverse(PM, mm)
	if inv == nil {
		return "P not invertible mod M"
	}
	u := new(big.Int).Mul(bM, inv)
	u.Mod(u, mm)
	if new(big.Int).Exp(u, big.NewInt(ex), mm).Cmp(big.NewInt(1)) != 0 {
		return "b/P has even order mod M"
	}
	return ""
}

func main() {
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	var rows [][3]int64
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var a, b, P int64
		if _, err := fmt.Sscan(line, &a, &b, &P); err != nil {
			panic(err)
		}
		rows = append(rows, [3]int64{a, b, P})
	}
	bad, inEcount := 0, 0
	for _, r := range rows {
		if !inE(r[1]) {
			fmt.Println("row with b not in E:", r)
		} else {
			inEcount++
		}
		if why := admissible(r[0], r[1], r[2]); why != "" {
			bad++
			fmt.Println("REJECTED", r, why)
		}
	}
	fmt.Printf("rows: %d (b in E: %d); rejected: %d\n", len(rows), inEcount, bad)
	// controls that must fail: P = 3 and P = 1 for every row; b -> b - 2 with the same P
	c3, c1, cshift := 0, 0, 0
	for _, r := range rows {
		if admissible(r[0], r[1], 3) == "" {
			c3++
		}
		if admissible(r[0], r[1], 1) == "" {
			c1++
		}
		if admissible(r[0], r[1]-2, r[2]) == "" {
			cshift++
		}
	}
	fmt.Printf("control P=3 accepted for %d rows (must be 0); P=1 accepted for %d rows (must be 0); b-2 with same P accepted for %d of %d rows (must be < %d)\n", c3, c1, cshift, len(rows), len(rows))
	if bad == 0 && inEcount == len(rows) && c3 == 0 && c1 == 0 && cshift < len(rows) {
		fmt.Println("VERIFIED: every multiplier admissible; controls fail as required")
	} else {
		fmt.Println("DEFECT")
		os.Exit(1)
	}
}
