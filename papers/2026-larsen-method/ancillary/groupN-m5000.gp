default(realprecision, 50);
npass = 0; nfail = 0; ncontrol = 0; ncontrolbad = 0;
ok(name, cond) = if(cond, npass++; print("PASS    ", name), nfail++; print("FAIL    ", name));
ctl(name, cond) = ncontrol++; if(cond, ncontrolbad++; print("CONTROL HELD (defect) ", name), print("control fails as required: ", name));
oddpart(n) = n >> valuation(n, 2);
oddord(u, M) = if (M <= 2, 1, my(e = oddpart(znstar(M).cyc[1])); Mod(u, M)^e == Mod(1, M));
primesin(c, q, k) = my(v = List(), p = c); while (#v < k, if (p > 2 && isprime(p), listput(v, p)); p += q); Vec(v);
lamsf(n) = if (n == 1, 1, lcm(apply(t -> t - 1, factor(n)[,1]~)));
compatible(r, m) = { my(g = gcd(r, m), h = gcd(lamsf(g), m));
  if (gcd(g, 2 * eulerphi(g)) > 1 || (r - 1) % h != 0, return(0));
  if (m % 36 == 0 && r % 12 == 3 && ((r/g) % 12 == 5 || (r/g) % 12 == 7), return(0)); 1; }
larsenclass(r, m) = { my(g = gcd(r, m), mt = if (g % 3 == 0 && m % 9 != 0, m/3, m), lg = lamsf(g), q = lcm(mt, lg), x);
  x = iferr(chinese(Mod(r/g, mt), Mod(1, lg)/Mod(g, lg)), E, 0); if (x == 0, return(0));
  if (gcd(lift(x), q) != 1, return(0)); [lift(x), q]; }
goodrep(r, m) = { my(g = gcd(r, m), j = 0); while (gcd((r + j*m)/g, m) != 1, j++); r + j*m; }
has1or11(a, q) = #select(j -> (a + j*q) % 12 == 1 || (a + j*q) % 12 == 11, [0..11]) > 0;
\\ ---------------------------------------------------------------------------------------------
print("== N. Section 9.3: the residues mod 12 of Larsen's class (the gap at [L, p. 50]) and Lemma 9.7 ==");
\\ For a compatible r mod m (g = (r,m)): d1 = (m/g, 12), d2 = (lambda(g), 12). H16: some t in {1,11} has t = r/g (mod d1)
\\ (conclusion of Larsen's Lemma 16); H17: some t in {1,11} has t = 1/g (mod d2) (Lemma 17); joint: one t meets both,
\\ equivalently Larsen's class a mod q contains integers = 1 or 11 (mod 12). Units mod 12 are involutions, so 1/g = g mod d2.
m12st(r, m) = { my(g = gcd(r, m), d1, d2, u, v, h16, h17, jt);
  d1 = gcd(m/g, 12); d2 = gcd(lamsf(g), 12); u = (r/g) % d1; v = g % d2;
  h16 = #select(t -> (t - u) % d1 == 0, [1, 11]) > 0; h17 = #select(t -> (t - v) % d2 == 0, [1, 11]) > 0;
  jt = #select(t -> (t - u) % d1 == 0 && (t - v) % d2 == 0, [1, 11]) > 0;
  [h16, h17, jt, d1, d2]; }
\\ the reduction of Lemma 9.7 with the prime p = res (mod 12): least prime p > m with p != 1 mod every prime >= 5 of m
redprime(m, res) = { my(p = nextprime(m + 1), f = factor(m)[,1]~);
  while (p % 12 != res || #select(l -> l >= 5 && p % l == 1, f) > 0, p = nextprime(p + 1)); p; }
{
  MN = 5000; ncomp = 0; n12fail = 0; nA = 0; nB = 0; nother = 0; fixok = 0; fixbad = 0; ctlfix = 0; ex = [];
  for (m = 2, MN, for (r = 0, m - 1, if (!compatible(r, m), next); ncomp++;
    my(st = m12st(r, m), d1, d2, res, p, rp, mp, st2, rr, LC);
    if (!st[1] || !st[2] || st[3], next); n12fail++;
    if ([r, m] == [10, 15] || [r, m] == [21, 28] || [r, m] == [77, 308], ex = concat(ex, [[r, m]]));
    d1 = st[4]; d2 = st[5];
    if (d1 % 4 == 0 && d1 % 3 && d2 % 3 == 0 && d2 % 4, nA++; res = 7,
      if (d1 % 3 == 0 && d1 % 4 && d2 % 4 == 0 && d2 % 3, nB++; res = 5, nother++; next));
    p = redprime(m, res); mp = p * m; rp = lift(chinese(Mod(r, m), Mod(0, p)));
    st2 = m12st(rp, mp); rr = goodrep(rp, mp); LC = larsenclass(rr, mp);
    if (compatible(rp, mp) && gcd(rp, mp) == p * gcd(r, m) && st2[3] && LC != 0 && has1or11(LC[1], LC[2]), fixok++, fixbad++);
    \\ must-fail control: p = 11 (mod 12) flips both residues and repairs nothing
    p = redprime(m, 11); mp = p * m; rp = lift(chinese(Mod(r, m), Mod(0, p)));
    if (compatible(rp, mp) && m12st(rp, mp)[3], ctlfix++)));
  print("   compatible progressions, 2 <= m <= ", MN, ": ", ncomp, "; failing the step of [L, p. 50] after Lemmas 16-17: ", n12fail,
        " (case A: ", nA, ", case B: ", nB, ", other: ", nother, "); repaired by Lemma 9.7: ", fixok, ", not repaired: ", fixbad);
  ok("N1 10 mod 15, 21 mod 28 and 77 mod 308 are compatible, meet the conclusions of Lemmas 16 and 17, and fail the step of [L, p. 50]", #ex == 3);
  ok("N2 every failing progression is in case (A) or (B) of Lemma 9.7, and the prime of Lemma 9.7 gives a compatible progression whose Larsen class (after the choice of representative) is reduced and contains 1 or 11 mod 12",
     n12fail > 0 && nother == 0 && fixok == n12fail && fixbad == 0);
  ctl("N-c1 a prime p = 11 (mod 12) in place of 7 or 5 repairs some failing progression", ctlfix > 0);
}
print("passes: ", npass, "   failures: ", nfail, "   controls: ", ncontrol, "   controls that held (defects): ", ncontrolbad);
quit;
