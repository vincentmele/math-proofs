package main

import (
	"math/big"
	"math/rand"
	"testing"
)

// TestSqm1 cross-checks the 128-bit reduction (x^2 - 1) mod m against math/big, with most
// cases in the region where x^2 exceeds 2^64.
func TestSqm1(t *testing.T) {
	r := rand.New(rand.NewSource(236))
	over := 0
	for i := 0; i < 2000000; i++ {
		var m uint64
		switch i % 3 {
		case 0:
			m = r.Uint64() | 1<<63
		case 1:
			m = r.Uint64()>>uint(r.Intn(40)) + 1
		default:
			m = uint64(r.Intn(1<<20)) + 1
		}
		x := r.Uint64() % m
		hi, _ := mul64(x, x)
		if hi != 0 {
			over++
		}
		bx := new(big.Int).SetUint64(x)
		want := new(big.Int).Mul(bx, bx)
		want.Sub(want, big.NewInt(1))
		want.Mod(want, new(big.Int).SetUint64(m))
		if got := sqm1(x, m); got != want.Uint64() {
			t.Fatalf("x=%d m=%d got %d want %s", x, m, got, want)
		}
	}
	t.Logf("2000000 cases, %d with x^2 >= 2^64", over)
}

func mul64(a, b uint64) (uint64, uint64) {
	ba := new(big.Int).SetUint64(a)
	p := ba.Mul(ba, new(big.Int).SetUint64(b))
	lo := new(big.Int).And(p, new(big.Int).SetUint64(^uint64(0))).Uint64()
	return new(big.Int).Rsh(p, 64).Uint64(), lo
}
