\\ hand-facts.gp: independent checks of the hand facts and of Lemma 9.23 as written in the paper.
\\ Run: gp -q hand-facts.gp < /dev/null      (PARI/GP 2.19.1)
\\ Written for an independent review; shares no code with the programs of every-odd-b/, lucas-carmichael/, sec95.gp, sec96.gp, sec96/.

nfail = 0; npass = 0;
ok(name, c) = if(c, npass++; print("PASS ", name), nfail++; print("FAIL ", name));

\\ ---------- E1. the hand facts of Sections 1.3, 9.5, 9.6 ----------
lam(a, P) = if(P == 1, 2, my(f = factor(P)[,1], L = 1); for(i = 1, #f, L = lcm(L, abs(f[i] - a))); L);
M(a, P) = lam(a, P) / 2;
isLC(n) = if(n < 2 || isprime(n) || !issquarefree(n), 0, my(f = factor(n)[,1]); for(i = 1, #f, if((n + 1) % (f[i] + 1), return(0))); 1);
isCarm(n) = if(n < 2 || isprime(n) || !issquarefree(n), 0, my(f = factor(n)[,1]); for(i = 1, #f, if((n - 1) % (f[i] - 1), return(0))); 1);
\\ square multiplier, from Definition 9.12 / Definition 1.2 (i), (ii), (iv), (iii')
inE(t) = { my(u = -t); if(u <= 0, return(0)); if(issquare(u) && u % 2 == 1, return(1));
  if(u % 3 == 0 && issquare(u / 3) && (u / 3) % 2 == 1, return(1)); 0 };
sqmult(a, b, P) = { my(f, Mp, u);
  if(P <= 0 || P % 2 == 0 || !issquarefree(P), return(0));
  f = factor(P)[,1];
  for(i = 1, #f, if(b % f[i] == 0 || (f[i] - a - 2) % 4, return(0)));
  Mp = M(a, P); if(gcd(Mp, b * P) != 1, return(0));
  if(inE(b * P), return(0));
  if(Mp == 1, return(1));
  u = Mod(b, Mp) / Mod(P, Mp); issquare(u) };
admiss(a, b, P) = sqmult(a, b, P) && (M(a, P) == 1 || znorder(Mod(b, M(a, P)) / Mod(P, M(a, P))) % 2 == 1);

ok("(1,-1,11): M=5, bP^-1=4 mod 5", M(1, 11) == 5 && Mod(-1, 5) / Mod(11, 5) == Mod(4, 5));
ok("(1,-1,11): square multiplier", sqmult(1, -1, 11));
ok("(1,-1,11): order 2, not admissible", znorder(Mod(4, 5)) == 2 && !admiss(1, -1, 11));
{ ok("a0=7: 7^2=4 mod 5, 7=3 mod 4, (6,20)=2, ord_20 7=4, 7^2=9 mod 20",
   Mod(7, 5)^2 == Mod(4, 5) && 7 % 4 == 3 && gcd(6, 20) == 2 && znorder(Mod(7, 20)) == 4 && Mod(7, 20)^2 == Mod(9, 20)); }
\\ least prime square multiplier for (1,-1) is 11; and 11 is the least prime p > 8, p = 3 mod 8, with every prime of (p-1)/2 = 1 mod 4
{ my(best = 0); forprime(p = 3, 10^4, if(sqmult(1, -1, p), best = p; break)); ok("least prime square multiplier for (1,-1) is 11", best == 11); }
splitcond(p, s, v) = { my(n = (p - s) / 2, f); if(n == 1, return(1)); f = factor(n)[,1];
  for(i = 1, #f, if(kronecker(v, f[i]) != 1, return(0))); 1 };
{ my(best = 0); forprime(p = 9, 10^4, if(p % 8 == 3 && splitcond(p, 1, -1), best = p; break)); ok("least p>8, p=3 mod 8, (p-1)/2 split in Q(i): 11", best == 11); }
ok("(-1,-1,5): square multiplier, M=3", sqmult(-1, -1, 5) && M(-1, 5) == 3);
{ ok("(-1,-3,73): 73=1 mod 24, M=37, bP^-1=3, square, even order, (3/37)=1",
   73 % 24 == 1 && M(-1, 73) == 37 && Mod(-3, 37) / Mod(73, 37) == Mod(3, 37) && sqmult(-1, -3, 73)
   && znorder(Mod(3, 37)) % 2 == 0 && kronecker(3, 37) == 1 && !admiss(-1, -3, 73)); }
ok("Table 1 entries 7*23 for (1,-1), 241 for (-1,-3) admissible", admiss(1, -1, 161) && admiss(-1, -3, 241));
\\ no prime is a square multiplier for (1,-3s^2): s = 1, 3, 5, 7, 9, 15, primes up to 10^4 (control for the search: case B finds 11)
{ my(cnt = 0); foreach([1, 3, 5, 7, 9, 15], s, forprime(r = 2, 10^4, if(sqmult(1, -3 * s^2, r), cnt++)));
  ok("no prime square multiplier for (1,-3s^2), s<=15, r<=10^4", cnt == 0); }
\\ the parity identity for case D at small p1: chi_F(n) = -(n/p1) for v = -3p1, n = 1 mod 4, n = 2 mod 3
{ my(bad = 0, tot = 0); forprime(p1 = 11, 400, if(p1 % 12 != 11, next);
    for(n = 1, 12 * p1, if(n % 4 == 1 && n % 3 == 2 && n % p1, tot++; if(kronecker(-3 * p1, n) != -kronecker(n, p1), bad++))));
  ok(Str("case D parity identity on ", tot, " (p1, n)"), bad == 0 && tot > 0);
  \\ must-fail: the reversed sign
  bad = 0; forprime(p1 = 11, 100, if(p1 % 12 != 11, next); for(n = 1, 12 * p1, if(n % 4 == 1 && n % 3 == 2 && n % p1,
    if(kronecker(-3 * p1, n) != kronecker(n, p1), bad++)))); ok("control: reversed sign fails", bad > 0); }
\\ the sums in the survivors step of Lemma 9.5
{ my(s1 = 0., s2 = 0., ok3 = 1); forprime(l = 3, 10^6, s1 += 2. / (l * (l - 2)); s2 += 1. / ((l - 1) * (l - 2));
    if(l / ((l - 1) * (l - 2)) != 1 / l + 2 / (l * (l - 2)) + 1 / ((l - 1) * (l - 2)), ok3 = 0));
  ok(Str("sum 2/(l(l-2)) = ", s1, " < 1 and sum 1/((l-1)(l-2)) = ", s2, " < 1 (l <= 10^6)"), s1 < 1 && s2 < 1);
  ok("identity l/((l-1)(l-2)) = 1/l + 2/(l(l-2)) + 1/((l-1)(l-2))", ok3); }
\\ the LC examples after Theorem 1.14
lamm(g) = lam(-1, g);
isLCcompat(r, m) = { my(g = gcd(r, m));
  if(g % 2 == 0 || !issquarefree(g) || gcd(g, lamm(g)) != 1, return(0));
  if((r + 1) % gcd(lamm(g), m), return(0));
  if(g % 3 == 0 && m % 9 == 0 && (r % 9 + 9) % 9 != 3, return(0)); 1 };
isCcompat(r, m) = { my(g = gcd(r, m), h); \\ Larsen p. 5: incompatible iff (g,2phi(g))>1, or h does not divide r-1, or (36|m, r=3 mod 12, r/g = 5,7 mod 12)
  if(gcd(g, 2 * eulerphi(g)) > 1, return(0)); h = gcd(lam(1, g), m); if((r - 1) % h, return(0));
  if(m % 36 == 0 && r % 12 == 3 && ((r / g) % 12 == 5 || (r / g) % 12 == 7), return(0)); 1 };
{ ok("399 = 3*7*19 is LC, = 0 mod 21; 0 mod 21 LC-compatible; (21,2phi(21))=3",
   isLC(399) && 399 == 3 * 7 * 19 && 399 % 21 == 0 && isLCcompat(0, 21) && gcd(21, 2 * eulerphi(21)) == 3 && lamm(21) == 8); }
{ ok("1105 Carmichael, = 10 mod 15; 10 mod 15 fails C2 ((6,15)=3 does not divide 11)",
   isCarm(1105) && 1105 % 15 == 10 && !isLCcompat(10, 15) && gcd(lamm(5), 15) == 3 && 11 % 3 != 0); }
ok("6 mod 9 satisfies C1, C2 and fails C3", gcd(6, 9) == 3 && gcd(3, lamm(3)) == 1 && (6 + 1) % gcd(lamm(3), 9) == 0 && !isLCcompat(6, 9));
{ ok("d=35: lambda=24, (35,24)=1, t = -35^-1 = 13 mod 24, not a square mod 8, even order",
   lamm(35) == 24 && gcd(35, 24) == 1 && -1 / Mod(35, 24) == Mod(13, 24) && !issquare(Mod(13, 8)) && znorder(Mod(13, 24)) % 2 == 0); }
\\ necessity (Prop. 9.17) on the LC numbers up to 10^6, m <= 200
{ my(L = List(), bad = 0, tot = 0); forstep(n = 3, 10^6, 2, if(isLC(n), listput(L, n)));
  for(i = 1, #L, for(m = 2, 200, tot++; if(!isLCcompat(L[i] % m, m), bad++)));
  ok(Str("Prop 9.17: ", #L, " LC numbers <= 10^6 x m <= 200 (", tot, " pairs) all LC-compatible"), bad == 0);
  \\ must-fail: Carmichael compatibility is violated by some of them
  bad = 0; for(i = 1, #L, for(m = 2, 200, if(!isCcompat(L[i] % m, m), bad++))); ok(Str("control: ", bad, " pairs Carmichael-incompatible"), bad > 0); }

\\ ---------- E2. Lemma 9.23 as written, for every LC-compatible r mod m, m <= MM ----------
\\ The LC class (9.10): a mod q, q = lcm(m/g, lambda(g)), a = r/g mod m/g, a g = -1 mod lambda(g). Returns [a, q] or 0.
lcclass(r, m) = { my(g = gcd(r, m), q, a); iferr(a = chinese(Mod(r / g, m / g), Mod(-1, lamm(g)) / Mod(g, lamm(g))), E, return(0)); [lift(a), a.mod] };
has112(c) = { my(a = c[1], q = c[2]); (q % 3 || a % 3 == 1) && (q % 4 || a % 4 == 1) };
\\ direct test: does the class contain an integer = 1 mod 12 (by search over the representatives)
has112direct(c) = { my(a = c[1], q = c[2]); for(k = 0, 11, if((a + k * q) % 12 == 1, return(1))); 0 };
primesof(m) = factor(m)[,1];
pickp3(m, bad9) = { my(fl = primesof(m)); forprime(p = m + 2, 10^9, if(p % 12 != 5, next);
    if(bad9, if(p % 9 != 8, next), if(p % 9 == 8, next)); my(okk = 1);
    for(i = 1, #fl, if(fl[i] >= 5 && p % fl[i] != 1, okk = 0; break)); if(okk, return(p))) };
pickp4(m, p3) = { my(fl = primesof(m)); forprime(p = m + 2, 10^9, if(p % 8 != 3 || p % 3 != 1, next);
    if(p3 && p % p3 != 1, next); my(okk = 1);
    for(i = 1, #fl, if(fl[i] >= 5 && p % fl[i] != 1, okk = 0; break)); if(okk, return(p))) };
sub(r, m, P0) = lift(chinese(Mod(r, m), Mod(0, P0)));
runlemma(MM, bad9) = { my(ncl = 0, nF3 = 0, nF4 = 0, nfailc = 0, nfails = 0, c, g, p3, p4, P1, r1, c1, rr, cc, cnt = 0);
  for(m = 1, MM, for(r = 0, m - 1, if(!isLCcompat(r, m), next); ncl++; g = gcd(r, m); c = lcclass(r, m);
    if(c == 0, nfails++; next);
    if(has112(c) != has112direct(c), nfails++);
    if(has112(c), next);
    p3 = 0; P1 = 1; r1 = r; c1 = c;
    if(c[2] % 3 == 0 && c[1] % 3 == 2,
      nF3++;
      \\ sub-claims of "The prime 3"
      if(g % 3 == 0 || g % 3 != 1, nfails++);
      if((r + 1) % gcd(m, 3), nfails++);
      p3 = pickp3(m, bad9);
      if(6 % gcd(m, p3 + 1), nfails++);
      if(gcd(g * p3, lamm(g * p3)) != 1, nfails++);
      if((r + 1) % gcd(m, lamm(g * p3)), nfails++);
      r1 = sub(r, m, p3);
      if(gcd(r1, p3 * m) != p3 * g, nfails++);
      if(!isLCcompat(r1, p3 * m), nfailc++; next);
      c1 = lcclass(r1, p3 * m); if(c1 == 0, nfailc++; next);
      if(c1[1] % 3 != 1, nfails++);
      if((c1[2] % 4 == 0) != (c[2] % 4 == 0) || (c[2] % 4 == 0 && (c1[1] - c[1]) % 4), nfails++);
      P1 = p3);
    if(has112(c1), cnt++; next);
    \\ "The prime 4"
    if(!(c1[2] % 4 == 0 && c1[1] % 4 == 3), nfails++; next);
    nF4++;
    if((g * P1) % 4 != 1 || g % 4 != 1, nfails++);
    if((r + 1) % gcd(m, 4), nfails++);
    p4 = pickp4(m, p3);
    if(4 % gcd(m, p4 + 1), nfails++);
    if(gcd(g * P1 * p4, lamm(g * P1 * p4)) != 1, nfails++);
    rr = sub(r, m, P1 * p4);
    if(gcd(rr, P1 * p4 * m) != P1 * p4 * g, nfails++);
    if(!isLCcompat(rr, P1 * p4 * m), nfailc++; next);
    cc = lcclass(rr, P1 * p4 * m); if(cc == 0, nfailc++; next);
    if(cc[1] % 4 != 1, nfails++);
    if((cc[2] % 3 == 0) != (c1[2] % 3 == 0) || (c1[2] % 3 == 0 && (cc[1] - c1[1]) % 3), nfails++);
    if(!has112direct(cc), nfailc++);
    \\ the final progression's LC numbers lie in r mod m
    if((rr - r) % m, nfails++);
    cnt++));
  [ncl, nF3, nF4, nfailc, nfails, cnt] };
{ my(v = runlemma(150, 0));
  print("Lemma 9.23, m <= 150: classes ", v[1], ", F3 ", v[2], ", F4 steps ", v[3], ", conclusion failures ", v[4],
        ", sub-claim failures ", v[5], ", obstructed classes repaired ", v[6]);
  ok("Lemma 9.23 conclusion and sub-claims, m <= 150", v[4] == 0 && v[5] == 0 && v[2] > 0 && v[3] > 0); }
\\ must-fail control: p3 taken = -1 mod 9 (the text excludes it); some class must break
{ my(v = runlemma(150, 1)); print("control (p3 = -1 mod 9): conclusion failures ", v[4], ", sub-claim failures ", v[5]);
  ok("control: p3 = -1 mod 9 breaks Lemma 9.23 somewhere", v[4] + v[5] > 0); }

print("TOTAL: ", npass, " passed, ", nfail, " failed");
