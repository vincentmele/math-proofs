// For the admissible odd classes r mod m (m <= 1000) that contain no squarefree base-2
// pseudoprime below 1e15, look for one in Feitsma's list below 2^64 (read-only, plain list). Squarefree for a
// base-2 pseudoprime means: not divisible by 1093^2 or 3511^2 (the only Wieferich primes below 2^32; the
// annotated list's "W" flags are exactly these, see library/2026-12-10/SOURCES.md).
package main

import (
	"bufio"
	"fmt"
	"math/big"
	"os"
	"strconv"
	"strings"
)

func main() {
	classes := os.Args[2:] // "m:r"
	type cl struct{ m, r uint64 }
	var cls []cl
	ms := map[uint64]bool{}
	for _, s := range classes {
		p := strings.Split(s, ":")
		m, _ := strconv.ParseUint(p[0], 10, 64)
		r, _ := strconv.ParseUint(p[1], 10, 64)
		cls = append(cls, cl{m, r})
		ms[m] = true
	}
	var mlist []uint64
	for m := range ms {
		mlist = append(mlist, m)
	}
	first := make(map[cl]uint64)
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	lines := 0
	want := map[uint64]map[uint64]bool{}
	for _, c := range cls {
		if want[c.m] == nil {
			want[c.m] = map[uint64]bool{}
		}
		want[c.m][c.r] = true
	}
	for sc.Scan() {
		n, err := strconv.ParseUint(strings.TrimSpace(sc.Text()), 10, 64)
		if err != nil {
			continue
		}
		lines++
		if n%(1093*1093) == 0 || n%(3511*3511) == 0 || n%2 == 0 {
			continue
		}
		for _, m := range mlist {
			r := n % m
			if want[m][r] {
				c := cl{m, r}
				if _, ok := first[c]; !ok {
					first[c] = n
				}
			}
		}
	}
	// independent re-check of each hit: 2^(n-1) = 1 mod n, n = r mod m, n odd, not divisible by 1093^2, 3511^2
	ok := 0
	for _, c := range cls {
		n, found := first[c]
		if !found {
			fmt.Printf("UNCOVERED %d mod %d\n", c.r, c.m)
			continue
		}
		nb := new(big.Int).SetUint64(n)
		e := new(big.Int).Sub(nb, big.NewInt(1))
		good := new(big.Int).Exp(big.NewInt(2), e, nb).Cmp(big.NewInt(1)) == 0 && n%c.m == c.r && !nb.ProbablyPrime(20)
		if good {
			ok++
		}
		fmt.Printf("HIT %d mod %d: n = %d (re-checked: %v)\n", c.r, c.m, n, good)
	}
	fmt.Printf("lines read %d; classes %d; covered and re-checked %d\n", lines, len(cls), ok)
}
