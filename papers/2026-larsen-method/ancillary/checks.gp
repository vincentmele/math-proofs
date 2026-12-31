\\ Numerical checks of the manuscript "Larsen's method for (+-1,b)-Carmichael numbers ...".
\\ Run: gp -q checks.gp < /dev/null > checks.log      (PARI/GP 2.19.1)
\\ Every group has at least one control that must FAIL (a false variant of a true statement).
\\ Version 3 (28-29 Dec 2026) adds groups M and N (Section 9) and O (Section 4.6); with MN = 5000 in group N the same code gives v3/groupN-m5000.log. What this does not check: any analytic step of Larsen's argument or of ours, any "for large y",
\\ the large sieve, the probabilistic construction of Q. Only the finite and elementary facts.

default(realprecision, 50);
npass = 0; nfail = 0; ncontrol = 0; ncontrolbad = 0;
ok(name, cond) = if(cond, npass++; print("PASS    ", name), nfail++; print("FAIL    ", name));
ctl(name, cond) = ncontrol++; if(cond, ncontrolbad++; print("CONTROL HELD (defect) ", name), print("control fails as required: ", name));

\\ ---------------------------------------------------------------------------------------------
print("== A. The exponent chain (Section 8; Remark 10.1 for 1/96, 1/90) ==");
\\ Larsen's exponent is rho*lambda with lambda = delta/(1+delta); constraints on rho (limit iota -> 0):
\\ (L10) theta > c*rho, c = 4 (sup form) or 2 (variance form); (U) theta > 2 rho; (iii) 3 rho < (l-1) theta.
\\ delta: 1/6 (Lemma 4 at scale x) or 1/5 (Lemma 4 at scale dx: delta <= (1+delta)/6).
rhomax(theta, c, l) = vecmin([theta/c, theta/2, (l-1)*theta/3]);
expo(theta, c, l, delta) = rhomax(theta, c, l) * delta/(1+delta);
e168 = expo(1/6, 4, 2, 1/6); e144 = expo(1/6, 4, 2, 1/5); e108 = expo(1/6, 2, 2, 1/5);
print("   Larsen: ", e168, "   route (1): ", e144, "   routes (1)+(2): ", e108);
ok("A1 Larsen's constraints give 1/168", e168 == 1/168);
ok("A2 route (1) gives 1/144", e144 == 1/144);
ok("A3 routes (1)+(2) give 1/108", e108 == 1/108);
\\ delta = 1/5 is the largest delta with delta <= (1+delta)/6
ok("A4 delta=1/5 is the fixed point of delta=(1+delta)/6", 1/5 == (1+1/5)/6);
\\ routes (2') and (3), stated in Remark 10.1 only (not proved in the paper): theta = 1/8, l >= 3, lambda = 1/(6-6rho)
r2p = rhomax(1/8, 2, 3); lam3 = 1/(6 - 6*r2p);
print("   remark routes: (1)+(2)+(2'): ", r2p*(1/5)/(6/5), "   (1)+(2)+(2')+(3): ", r2p*lam3);
ok("A5 (2') gives rho = 1/16 and exponent 1/96", r2p == 1/16 && r2p/6 == 1/96);
ok("A6 (3) gives lambda = 8/45 and exponent 1/90", lam3 == 8/45 && r2p*lam3 == 1/90);
\\ positive control on the form of lambda: rho*delta (without 1+delta) would give 1/144 for Larsen
ctl("A-c1 exponent rho*delta reproduces Larsen's 1/168", rhomax(1/6,4,2)*(1/6) == 1/168);
\\ the tempting overclaim: variance form alone with rho = theta/2 at l = 2 (violates (iii))
ctl("A-c2 rho = theta/2 = 1/12 is admissible at l = 2", 3*(1/12) < (2-1)*(1/6));
\\ the count of Section 8: log N / log z -> (1+1/delta)^(-1) rho; check (1+1/delta)^(-1) = delta/(1+delta)
ok("A7 (1+1/delta)^(-1) = delta/(1+delta) at delta = 1/6, 1/5", (1+6)^(-1) == (1/6)/(7/6) && (1+5)^(-1) == (1/5)/(6/5));

\\ ---------------------------------------------------------------------------------------------
print("== B. Lemma 3.1 (targets carried by Larsen's moduli): the zero set E and the proportions ==");
\\ The family: primes q <= QMAX, q = 3 (mod 4), (q-1)/2 squarefree with no prime factor < 50.
QMAX = 10^6; BMAX = 1001;
fam = List();
forprime(q = 5, QMAX, if (q % 4 == 3, h = (q-1)/2; if (issquarefree(h), f = factor(h)[,1]; if (vecmin(f) >= 50, listput(fam, q)))));
fam = Vec(fam);
print("   family size (q <= 10^6): ", #fam);
\\ squarefree part of |t|
sqf(t) = core(abs(t));
inE(t) = (t < 0) && (sqf(t) == 1 || sqf(t) == 3);
{
  zeroset = List(); minprop = 2; minb = 0; maxdis = 0; cnt = 0;
  forstep (b = -BMAX, BMAX, 2,
    good = 0;
    for (i = 1, #fam, q = fam[i]; if (b % q == 0, next);
      \\ odd order mod q, from the definition: t^((q-1)/2) = 1 mod q (2-part of (Z/q)^* is Z/2)
      od = (Mod(b, q)^((q-1)/2) == 1);
      if (od != (kronecker(b, q) == 1), maxdis++);
      good += od);
    cnt++;
    if (good == 0, listput(zeroset, b), pr = good/#fam; if (pr < minprop, minprop = pr; minb = b)));
  zeroset = Vec(zeroset);
  print("   odd b tested: ", cnt, "; zero set size: ", #zeroset, "; least proportion ", precision(1.0*minprop, 6), " at b = ", minb);
  Epred = select(b -> inE(b), vector(BMAX+1, j, 2*j - BMAX - 2));
  ok("B1 odd order agrees with the Legendre symbol (0 disagreements)", maxdis == 0);
  ok("B2 zero set = E = {-s^2, -3s^2} on [-1001,1001]", zeroset == Epred);
  ok("B3 E on [-1001,1001] has 16 values -s^2 and 9 values -3s^2", #select(b -> sqf(b)==1, Epred) == 16 && #select(b -> sqf(b)==3, Epred) == 9);
  ok("B4 least proportion is at b = 5 and lies in (0.32, 0.35)", minb == 5 && minprop > 0.32 && minprop < 0.35);
  \\ control: the wrong prediction "zero set = {-s^2}" (forgets -3s^2)
  ctl("B-c1 zero set = {-s^2} only", zeroset == select(b -> b < 0 && issquare(-b), Epred));
}
\\ The formula of the proof (case 4), with the squarefree part t':
\\ for odd t, q = 3 mod 4, q not dividing t: (t/q) = sgn(t) * prod_{l | t'} (-1)^((l-1)/2) (q/l).
formula(t, q, useRad) = {
  my(tp = if (useRad, factorback(factor(abs(t))[,1]), core(abs(t))), s = sign(t), f = factor(tp)[,1]);
  s * prod(i = 1, #f, (-1)^((f[i]-1)/2) * kronecker(q, f[i]));
}
{
  bad = 0; badrad = 0; tested = 0;
  forstep (t = -1001, 1001, 2, for (i = 1, 400, q = fam[i]; if (t % q == 0, next); tested++;
    if (formula(t, q, 0) != kronecker(t, q), bad++);
    if (formula(t, q, 1) != kronecker(t, q), badrad++)));
  print("   pairs (t, q) tested: ", tested, "; disagreements with t': ", bad, "; with the radical: ", badrad);
  ok("B5 the case-4 formula with the squarefree part (0 disagreements)", bad == 0);
  ctl("B-c2 the formula with the radical of |t| in place of t'", badrad == 0);
}

\\ ---------------------------------------------------------------------------------------------
print("== C. Lemma 3.1(d) and Lemma 3.2 (Larsen's Lemma 7 with the class c mod 4K) ==");
\\ For odd t not in E, K = rad|t|: c = 3 mod 4, c not 0,1 mod l for l | K, and (t/q) = 1 for q = c mod 4K, q = 3 mod 4,
\\ with q = 2 mod 3 when 3 does not divide K (Property 5 forces q = 2 mod 3 in Larsen's family).
findc(t) = {
  my(K = lcm(3, if (abs(t) == 1, 1, factorback(factor(abs(t))[,1]))), M = 4*K);   \\ K = lcm(3, rad|t|), classes mod 4K (Lemma 3.1(d))
  for (c = 1, M, if (c % 4 != 3 || c % 3 != 2, next);
    my(okc = 1, f = if (K == 1, [], factor(K)[,1]));
    for (i = 1, #f, if (c % f[i] == 0 || c % f[i] == 1, okc = 0; break));
    if (!okc, next);
    if (formula(t, c, 0) == 1, return(c)));
  0;
}
{
  missing = 0; wrongq = 0; nt = 0; nq = 0;
  forstep (t = -1001, 1001, 2, if (inE(t), next); nt++;
    c = findc(t); if (c == 0, missing++; next);
    K = lcm(3, if (abs(t)==1, 1, factorback(factor(abs(t))[,1])));
    \\ every prime q = c mod 4K (the full class of Lemma 3.1(d); q not dividing t) below 10^5 has (t/q) = 1
    forprime (q = 5, 10^5, if (q % (4*K) == c && t % q, nq++; if (kronecker(t, q) != 1, wrongq++))));
  print("   odd t not in E tested: ", nt, "; without a class: ", missing, "; primes q <= 10^5 in the classes mod 4K: ", nq, "; with (t/q) != 1: ", wrongq);
  ok("C1 a class c exists for every odd t not in E, |t| <= 1001", missing == 0);
  ok("C2 every prime q = c (mod 4K), K = lcm(3, rad t), has (t/q) = 1", wrongq == 0 && nq > 0);
  nE = 0; forstep (t = -1001, 1001, 2, if (inE(t), nE += (findc(t) != 0)));
  ctl("C-c1 a class c exists for some t in E", nE > 0);
}

\\ ---------------------------------------------------------------------------------------------
print("== D. Definition 1.2 and Proposition 5.2: admissible multipliers for b in E, |b| <= 1000, a = +-1 ==");
\\ P squarefree; every prime r | P: r odd, r does not divide b, r = a+2 (mod 4); M = lcm((r-a)/2) (odd);
\\ gcd(M, bP) = 1; b/P has odd order mod M; bP not in E.  For P = 1 the conditions reduce to b not in E.
lam(P, a) = if (P == 1, 1, lcm(apply(r -> (r - a)/2, factor(P)[,1]~)));
oddpart(n) = n >> valuation(n, 2);
isodd_order(u, M) = if (M == 1, 1, my(e = oddpart(znstar(M).cyc[1])); u^e == Mod(1, M));
admissible(a, b, P) = {
  if (!issquarefree(P) || P % 2 == 0, return(0));
  my(f = if (P == 1, [], factor(P)[,1]));
  for (i = 1, #f, my(r = f[i]); if (b % r == 0 || (r - a) % 4 != 2, return(0)));
  my(M = lam(P, a));
  if (gcd(M, b*P) != 1, return(0));
  if (inE(b*P), return(0));
  isodd_order(Mod(b, M)/Mod(P, M), M);
}
\\ search order: P = 1; then single primes; then products r1 < r2; then r1 < r2 < r3; primes up to RMAX
RMAX = 400;
findP(a, b) = {
  if (admissible(a, b, 1), return(1));
  my(pr = select(r -> r > 2 && (r - a) % 4 == 2 && b % r, primes([3, RMAX])), best = 0);
  for (i = 1, #pr, if (admissible(a, b, pr[i]), return(pr[i])));
  for (j = 2, #pr, for (i = 1, j - 1, my(P = pr[i]*pr[j]); if (admissible(a, b, P) && (best == 0 || P < best), best = P)));
  if (best, return(best));
  for (k = 3, #pr, for (j = 2, k - 1, for (i = 1, j - 1, my(P = pr[i]*pr[j]*pr[k]); if (admissible(a, b, P) && (best == 0 || P < best), best = P))));
  best;
}
sqonly(a, b, P) = my(M = lam(P, a), f = factor(P)[,1], okp = issquarefree(P) && gcd(M, b*P) == 1 && !inE(b*P)); for (i = 1, #f, if (b % f[i] == 0 || (f[i] - a) % 4 != 2, okp = 0)); okp && issquare(Mod(b, M)/Mod(P, M));
Elist = select(b -> inE(b), vector(500, j, -2*j + 1));
print("   b in E with |b| <= 1000: ", #Elist, " values");
{
  table = List(); nfound = 0;
  foreach ([1, -1], a, foreach (Elist, b,
    P = findP(a, b);
    if (P, nfound++);
    listput(table, [a, b, P])));
  table = Vec(table);
  for (i = 1, #table, [a, b, P] = table[i];
    if (abs(b) <= 75 || P == 0, print("   (a,b) = (", a, ",", b, "):  P = ", P, if (P > 1, Str(" = ", factor(P)[,1]~, ", M = ", lam(P, a)), ""))));
  print("   found for ", nfound, " of ", #table, " pairs; largest P: ", vecmax(apply(v -> v[3], table)));
  ok("D1 an admissible P exists for every (a,b), a = +-1, b in E, |b| <= 1000", nfound == #table);
  \\ the headline pairs
  P11 = findP(1, -1); Pm1 = findP(-1, -1);
  print("   (1,-1): P = ", P11, " = ", factor(P11)[,1]~, ";  (-1,-1): P = ", Pm1);
  ok("D2 (1,-1) and (-1,-1) have admissible multipliers", admissible(1, -1, P11) && admissible(-1, -1, Pm1));
  ok("D3 no single prime is admissible for (1,-1) (b/r = -1 mod (r-1)/2)", #select(r -> admissible(1, -1, r), primes([3, 2000])) == 0);
  ctl("D-c1 P = 3 is admissible for some (a,b), b in E", #select(b -> admissible(1, b, 3) || admissible(-1, b, 3), Elist) > 0);
  ctl("D-c2 P = 1 is admissible for some b in E", #select(b -> admissible(1, b, 1) || admissible(-1, b, 1), Elist) > 0);
  \\ control: drop the odd-order condition (keep only "b/P is a square mod M"): it admits P that fail the true test
  nbadsq = 0; for (j = 1, 60, my(r1 = prime(j+2)); for (k = j+1, 60, my(P = r1*prime(k+2));
    if (sqonly(-1, -9, P) && !admissible(-1, -9, P), nbadsq++)));
  print("   products of two primes <= 290 that are squares-but-not-odd-order targets for (-1,-9): ", nbadsq);
  ctl("D-c3 'b/P is a square mod M' is equivalent to 'b/P has odd order mod M' on these P", nbadsq == 0);
  \\ the table is written to multipliers.out in the working directory (opened fresh, so a re-run overwrites);
  \\ it is the same as the shipped multipliers.txt, which this script never writes
  fdm = fileopen("multipliers.out", "w");
  for (i = 1, #table, [a, b, P] = table[i]; filewrite(fdm, Str(a, " ", b, " ", P)));
  fileclose(fdm);
}

\\ ---------------------------------------------------------------------------------------------
print("== E. Lemma 5.1: the residue a0 for every multiplier of D ==");
\\ a0 with a0^2 = b/P mod M, a0 = a+2 mod 4, gcd(a0 - a, M) = 1; q0 = 4M; l0 = lcm(2, ord(a0 mod q0)) = 2 mod 4.
choose_a0(a, b, P) = {
  my(M = lam(P, a), u, o, c, f, a0, q0, l0);
  if (M == 1, a0 = Mod(a + 2, 4); q0 = 4,
    u = Mod(b, M)/Mod(P, M); o = znorder(u); c = u^((o + 1)/2);   \\ c^2 = u, c of odd order
    f = factor(M); my(comps = vector(matsize(f)[1], i, my(pe = f[i,1]^f[i,2], ci = Mod(lift(c), pe)); if (lift(ci) % f[i,1] == (a % f[i,1] + f[i,1]) % f[i,1], -ci, ci)));
    a0 = chinese(concat(comps, [Mod(a + 2, 4)])); q0 = 4*M);
  l0 = lcm(2, znorder(a0));
  [a0, q0, l0];
}
{
  bad = 0; n = 0;
  for (i = 1, #table, [a, b, P] = table[i]; if (P == 0, next); n++;
    [a0, q0, l0] = choose_a0(a, b, P); M = lam(P, a);
    if (gcd(lift(a0) - a, q0) != 2, bad++);
    if (l0 % 4 != 2, bad++);
    if (M > 1 && Mod(lift(a0)^2, M) != Mod(b, M)/Mod(P, M), bad++);
    \\ a product of omega primes = a0 (mod q0) with omega = 2 (mod l0) is = a0^2 (mod q0): check omega = 2 + l0
    if (M > 1 && Mod(lift(a0), M)^(2 + l0) * Mod(P, M) != Mod(b, M), bad++));
  print("   multipliers tested: ", n, "; failures: ", bad);
  ok("E1 (a0 - a, q0) = 2, l0 = 2 mod 4, a0^2 = b/P mod M, and P * a0^omega = b mod M", bad == 0);
  \\ control: without the sign change, (a0 - a, q0) = 2 fails for some multiplier
  bad2 = 0; for (i = 1, #table, [a, b, P] = table[i]; M = lam(P, a); if (M == 1, next);
    u = Mod(b, M)/Mod(P, M); c = u^((znorder(u)+1)/2); a0 = chinese(Mod(lift(c), M), Mod(a+2, 4));
    if (gcd(lift(a0) - a, 4*M) != 2, bad2++));
  print("   multipliers where the plain root c fails (a0 - a, q0) = 2: ", bad2);
  ctl("D/E-c4 the plain square root always satisfies (a0 - a, q0) = 2", bad2 == 0);
}

\\ ---------------------------------------------------------------------------------------------
print("== F. Section 5.2 (Larsen's Lemma 18 with the shift, three-prime form): residues of P/b ==");
\\ P = p1 p2 p3, N1 = (p1-a)/2, N2 = (p2-a)/2, N3 = (p3-a)/2. a = 1: p2 = -1 mod N1; a = -1: p2 = 1 mod N1.
\\ Then P/b = -A1/b mod N1 (p3 = A1 mod N1), = a p1 A2 / b ... checked numerically on random admissible triples.
{
  bad = 0; tries = 0; ctlbad = 0;
  for (trial = 1, 400, a = if (trial % 2, 1, -1); b = [-1, -3, -9, 5, -25, 7][1 + trial % 6];
    p1 = 0; until (isprime(p1) && (p1 - a) % 4 == 2 && b % p1 && gcd((p1 - a)/2, b) == 1 && p1 > 5, p1 = 2*random(5000) + 7);
    N1 = (p1 - a)/2;
    c2 = if (a == 1, -1, 1);           \\ class of p2 mod N1
    p2 = 0; until (isprime(p2) && (p2 - a) % 4 == 2 && Mod(p2, N1) == c2 && b % p2 && p2 != p1 && (p2 - a) % p1 && gcd((p2 - a)/2, b) == 1, p2 = 2*random(10^6) + 7);
    N2 = (p2 - a)/2;
    if (gcd(N1, N2) != 1 || gcd(p1, N2) != 1, bad++; next);
    A1 = Mod(random(N1), N1); while (gcd(lift(A1), N1) != 1, A1 = Mod(random(N1), N1));
    A2 = Mod(random(N2), N2); while (gcd(lift(A2), N2) != 1, A2 = Mod(random(N2), N2));
    p3 = 0; until (isprime(p3) && Mod(p3, N1) == A1 && Mod(p3, N2) == A2 && b % p3, p3 = lift(chinese(A1, A2)) + N1*N2*random(10^4));
    N3 = (p3 - a)/2; if (gcd(N3, p1*p2) != 1, next); tries++;
    P = p1*p2*p3;
    \\ predicted residues (a = 1: -A1, p1 A2, p1 p2; a = -1: -A1, -p1 A2, -p1 p2, all divided by b)
    e1 = Mod(P, N1)/Mod(b, N1) == -A1/Mod(b, N1);
    e2 = Mod(P, N2)/Mod(b, N2) == Mod(a, N2)*Mod(p1, N2)*A2/Mod(b, N2);
    e3 = (gcd(b, N3) != 1) || Mod(P, N3)/Mod(b, N3) == Mod(a, N3)*Mod(p1*p2, N3)/Mod(b, N3);
    if (!(e1 && e2 && e3), bad++));
  print("   triples tested: ", tries, "; residue failures: ", bad);
  ok("F1 residues of P/b mod N1, N2, N3 as in the paragraph after Proposition 5.5, both signs of a", bad == 0 && tries > 100);
  \\ control: with a = -1 and the literal class p2 = -1 mod N1, N1 divides (p2+1)/2's numerator: gcd(N1, (p2+1)/2) > 1
  litbad = 0; forprime (p1 = 7, 400, if (p1 % 4 != 1, next); N1 = (p1 + 1)/2; if (N1 == 1, next);
    forprime (p2 = 5, 20000, if (p2 % 4 == 1 && Mod(p2, N1) == -1, if (gcd(N1, (p2 + 1)/2) == 1, litbad++))));
  ctl("F-c1 the literal substitution p2 = -1 mod (p1+1)/2 keeps N1 and N2 coprime", litbad > 0);
}

\\ ---------------------------------------------------------------------------------------------
print("== G. Larsen's w0 (Section 2.5): 4 w0 = 2 mod l0, odd additive order; even when l0 = 2 mod 4 ==");
w0(l) = if (l % 2, (l+1)/2, if (l % 8 == 6, (l+2)/4, (3*l+2)/4));
{
  bad = 0; badev = 0;
  for (l = 1, 2000, if (l % 4 == 0, next); w = w0(l);
    if ((4*w - 2) % l != 0, bad++);
    if (oddpart(l/gcd(l, w)) != l/gcd(l, w), bad++);         \\ additive order l/gcd(l,w) is odd
    if (l % 4 == 2 && w % 2 != 0, badev++));
  ok("G1 4w0 = 2 mod l0 and w0 has odd additive order, all l0 <= 2000, 4 not dividing l0", bad == 0);
  ok("G2 w0 is even whenever l0 = 2 mod 4 (so every piece has an even number of primes)", badev == 0);
  nodd = 0; for (l = 1, 2000, if (l % 2 == 1 && w0(l) % 2 == 1, nodd++));
  ctl("G-c1 w0 is even for every odd l0 as well", nodd == 0);
}

\\ ---------------------------------------------------------------------------------------------
print("== H. Lemmas 7.1, 7.2, 7.3 and the binomial inequality of Remark 10.1 ==");
dist(u) = abs(u - round(u));
fcount(v, eta) = #select(t -> t >= eta, v)/#v;      \\ top level: a closure defined mid-block would swallow the statements after it
{
  \\ Lemma 7.2: |(1-e) + e*e(u)| <= exp(-8 e (1-e) ||u||^2), e in [0,1]; grid
  bad = 0; badc = 0;
  for (i = 0, 200, e = i/200.; for (j = 0, 400, u = j/400. - 1/2;
    lhs = abs((1 - e) + e*exp(2*Pi*I*u)); if (lhs > exp(-8*e*(1-e)*dist(u)^2) + 1e-30, bad++);
    if (lhs > exp(-8.5*e*(1-e)*dist(u)^2) + 1e-30, badc++)));
  ok("H1 Lemma 7.2 (Jordan): |(1-e)+e e(u)| <= exp(-8e(1-e)||u||^2) on a 201x401 grid", bad == 0);
  ctl("H-c1 the same with 8.5 in place of 8", badc == 0);
  \\ Lemma 7.1: for a uniform k-subset m of n reals u_i in (-1/2,1/2], |E e(sum)| >= 1 - 2 pi^2 k Var(u);
  \\ exact expectation by the elementary symmetric generating function, small n.
  bad = 0; badc = 0; ncase = 0;
  for (trial = 1, 300, n = 4 + random(9); k = 1 + random(n - 1);
    v = vector(n, i, (random(2001) - 1000)/2000. * (if (trial % 3 == 0, 0.2, 1)));
    pol = prod(i = 1, n, 1 + 'z*exp(2*Pi*I*v[i])); Ee = polcoef(pol, k, 'z)/binomial(n, k);
    mu = vecsum(v)/n; Var = vecsum(apply(t -> (t - mu)^2, v))/n; ncase++;
    if (abs(Ee) < 1 - 2*Pi^2*k*Var - 1e-20, bad++);
    if (abs(Ee) < 1 - 2*Pi^2*k*Var/4 - 1e-20, badc++));
  ok(Str("H2 Lemma 7.1 (k-subsets): ", ncase, " random cases, exact expectation"), bad == 0);
  ctl("H-c2 the same with 2 pi^2/4 in place of 2 pi^2", badc == 0);
  \\ Remark 10.1 (binomial ratio): C(n-j, w-j)/C(n, w) <= (w/n)^j, exact
  bad = 0; badc = 0;
  for (n = 1, 80, for (w = 0, n, for (j = 0, w,
    if (binomial(n - j, w - j) * n^j > binomial(n, w) * w^j, bad++);
    if (2 * binomial(n - j, w - j) * n^j > binomial(n, w) * w^j, badc++))));
  ok("H3 C(n-j,w-j)/C(n,w) <= (w/n)^j for all 0<=j<=w<=n<=80", bad == 0);
  ctl("H-c3 the same with a factor 2 on the left", badc == 0);
  \\ Lemma 7.3 (dyadic pigeonhole): v in [0,1/2], V = mean of v^2, J = ceil(log_4(2/V)), f(eta) = #{v >= eta}/n;
  \\ some eta in {2^-1, ..., 2^-J} has f(eta) eta^2 >= V/(16 J^2). Random multisets spreading V over many scales.
  bad = 0; badc = 0; ncase = 0;
  for (trial = 1, 3000,
    if (trial % 2,
      n = 5 + random(200); K = 1 + random(24); v = vector(n, i, 2.^(-1 - random(K)) * random(1000)/1000.),
      \\ the spreading law: 4^(j-1) points at 2^-j, j = 1..K, so every scale carries the same share of V
      K = 3 + random(6); v = concat(vector(K, j, vector(4^(j-1), i, 2.^(-j)))); n = #v);
    V = vecsum(apply(t -> t^2, v))/n; if (V == 0, next); ncase++;
    J = ceil(log(2/V)/log(4));
    if (#select(j -> fcount(v, 2.^(-j))*4.^(-j) >= V/(16*J^2), [1..J]) == 0, bad++);
    if (#select(j -> fcount(v, 2.^(-j))*4.^(-j) >= V/2, [1..J]) == 0, badc++));
  ok(Str("H4 Lemma 7.3: an admissible scale exists in all ", ncase, " random cases"), bad == 0);
  ctl("H-c4 the same with V/2 in place of V/(16 J^2)", badc == 0);
}

\\ ---------------------------------------------------------------------------------------------
print("== I. Small (1,-1)- and (-1,-1)-numbers prime to 2b, as a sanity check of the definitions ==");
isab(n, a, b) = { if (n < 2 || !issquarefree(n) || isprime(n) || n == b, return(0)); my(f = factor(n)[,1]);
  for (i = 1, #f, if (f[i] - a == 0, if (n - b != 0, return(0)), if ((n - b) % (f[i] - a), return(0)))); 1; }
{
  l11 = select(n -> n % 2 && isab(n, 1, -1), [1..2000]);
  print("   (1,-1)-numbers below 2000, odd: ", l11);
  ok("I1 15 and 35 are (1,-1)-numbers (OEIS A208728 begins 15, 35, ...)", isab(15, 1, -1) && isab(35, 1, -1));
  ctl("I-c1 21 is a (1,-1)-number", isab(21, 1, -1));
}

\\ ---------------------------------------------------------------------------------------------
print("== J. Theorem 1.6 (every reduced class): the device algebra, all reduced classes r mod m, 2 <= m <= 30 ==");
\\ p0 = least prime > max(m,3) with p0 = r (mod m).  (a) q0 = lcm(4,m,p0-1), a0 = q0-1: products of an even number of
\\ actual primes = -1 (mod q0) give Pi = 1 (mod q0), n = p0*PP = r (mod m), p0-1 | n-1.  (b) q0 = lcm(4,m,p0+1), primes
\\ = 1 (mod q0): n = r (mod m), p0+1 | n+1.  Checks the algebra only, not Theorem 1.5 or Proposition 4.1.
leastp0(r, m) = my(p = nextprime(max(m, 3) + 1)); while (p % m != r % m, p = nextprime(p + 1)); p;
primesin(c, q, k) = my(v = List(), p = c); while (#v < k, if (p > 2 && isprime(p), listput(v, p)); p += q); Vec(v);
{
  ncls = 0; bada = 0; badb = 0; ctla = 0; ctlodd = 0; ctlb = 0; larsenfail = 0; larsenwit = 0; ownfail = 0; ex17 = 0;
  for (m = 2, 30, for (r = 0, m - 1, if (gcd(r, m) != 1, next); ncls++;
    p0 = leastp0(r, m);
    \\ (a)
    q0 = lcm([4, m, p0 - 1]); a0 = q0 - 1;
    if (gcd(a0 - 1, q0) != 2 || gcd(a0, q0) != 1, bada++);
    pr = primesin(q0 - 1, q0, 6);
    forsubset([6, 2], S, PP = prod(i = 1, 2, pr[S[i]]); n = p0 * PP;
      if (PP % q0 != 1 || n % m != r % m || (n - 1) % (p0 - 1), bada++));
    forsubset([6, 4], S, PP = prod(i = 1, 4, pr[S[i]]); n = p0 * PP;
      if (PP % q0 != 1 || n % m != r % m || (n - 1) % (p0 - 1), bada++));
    \\ control: odd products (1 or 3 primes) must break n = r (mod m) or p0-1 | n-1
    forsubset([6, 1], S, n = p0 * pr[S[1]]; if (n % m == r % m && (n - 1) % (p0 - 1) == 0, ctlodd++));
    forsubset([6, 3], S, n = p0 * prod(i = 1, 3, pr[S[i]]); if (n % m == r % m && (n - 1) % (p0 - 1) == 0, ctlodd++));
    \\ Larsen's modulus lcm(4, m, (p0-1)/2) in place of q0: p0-1 | n-1 for all Pi = 1 mod it iff p0-1 divides it
    qL = lcm([4, m, (p0 - 1)/2]);
    if (qL % (p0 - 1), larsenfail++; if (p0 == 17 && m == 8 && r == 1, ex17++);
      \\ an explicit failing instance: a product of two primes = -1 (mod qL) with p0-1 not dividing n-1
      prL = primesin(qL - 1, qL, 10); hit = 0;
      forsubset([10, 2], S, if ((p0 * prL[S[1]] * prL[S[2]] - 1) % (p0 - 1), hit = 1));
      larsenwit += hit);
    if (q0 % (p0 - 1), ownfail++);
    \\ (b)
    q0 = lcm([4, m, p0 + 1]);
    if (gcd(0, q0) != q0 || gcd(2, q0) != 2, badb++);
    pr = primesin(q0 + 1, q0, 6);
    forsubset([6, 2], S, PP = prod(i = 1, 2, pr[S[i]]); n = p0 * PP;
      if (PP % q0 != 1 || n % m != r % m || (n + 1) % (p0 + 1), badb++));
    forsubset([6, 4], S, PP = prod(i = 1, 4, pr[S[i]]); n = p0 * PP;
      if (PP % q0 != 1 || n % m != r % m || (n + 1) % (p0 + 1), badb++));
    \\ control for (b): without the factor p0+1 in q0 the divisibility p0+1 | n+1 is lost in some class
    q1 = lcm(4, m); pr1 = primesin(q1 + 1, q1, 4); n = p0 * pr1[1] * pr1[2]; if ((n + 1) % (p0 + 1), ctlb++)));
  print("   reduced classes: ", ncls, "; failures (a): ", bada, "; failures (b): ", badb);
  print("   Larsen's modulus does not force p0-1 | n-1 in ", larsenfail, " classes (explicit failing product found in ", larsenwit, "; the class 1 mod 8 with p0 = 17 among them: ", ex17, ")");
  ok("J1 277 reduced classes with 2 <= m <= 30", ncls == 277);
  ok("J2 device (a): PP = 1 mod q0, n = r mod m, p0-1 | n-1 for even products of real primes = -1 mod q0", bada == 0);
  ok("J3 device (b): PP = 1 mod q0, n = r mod m, p0+1 | n+1 for even products of real primes = 1 mod q0", badb == 0);
  ok("J4 Larsen's modulus (p0-1)/2 fails to force p0-1 | n-1 in exactly 43 classes, each with an explicit failing product, among them 1 mod 8 (p0 = 17)", larsenfail == 43 && larsenwit == 43 && ex17 == 1);
  ctl("J-c1 some odd product of primes = -1 mod q0 also satisfies both conditions", ctlodd > 0);
  ctl("J-c2 q0 = lcm(4,m) without p0+1 keeps p0+1 | n+1 in every class", ctlb == 0);
  \\ control: in the class 1 mod 8 (p0 = 17), Larsen's modulus lcm(4, 8, 8) = 8 forces p0-1 | n-1 for every product of
  \\ two primes = -1 (mod 8) among the first 20 -- must fail (a failing product exists)
  qL = lcm([4, 8, 8]); prL = primesin(qL - 1, qL, 20); nofail = 1;
  forsubset([20, 2], S, if ((17 * prL[S[1]] * prL[S[2]] - 1) % 16, nofail = 0));
  ctl("J-c3 Larsen's modulus forces p0-1 | n-1 for every product of two primes in the class 1 mod 8 (p0 = 17)", nofail);
}

\\ ---------------------------------------------------------------------------------------------
print("== K. Larsen's Lemma 18 with g = 1 for the same 277 classes (Section 5.3) ==");
\\ Larsen's form: P squarefree, primes p = 3 (mod 4), p not dividing m; L = lcm((p-1)/2) odd, gcd(L, 2m) = gcd(L, P) = 1;
\\ r^-1 P of odd order mod m and P of odd order mod L.  P = 1: r of odd order mod m.
oddord(u, M) = if (M <= 2, 1, my(e = oddpart(znstar(M).cyc[1])); Mod(u, M)^e == Mod(1, M));
larsenP(r, m, P) = { my(f = factor(P)[,1], L = 1);
  for (i = 1, #f, if (f[i] % 4 != 3 || m % f[i] == 0, return(0)); L = lcm(L, (f[i] - 1)/2));
  if (gcd(L, 2*m) != 1 || gcd(L, P) != 1, return(0));
  oddord(lift(Mod(P, m)/Mod(r, m)), m) && (L == 1 || oddord(P, L)); }
fermat = [3, 5, 17, 257, 65537];
{
  nP1 = 0; nS = 0; n23 = 0; nnone = 0; none = List(); rulebad = 0; rulectl = 0;
  pr3 = select(p -> p % 4 == 3, primes([3, 600]));
  for (m = 2, 30, for (r = 0, m - 1, if (gcd(r, m) != 1, next);
    if (oddord(r, m), nP1++; next);
    single = 0; forprime (p = 3, 10^5, if (p % 4 == 3 && m % p && larsenP(r, m, p), single = 1; break));
    \\ the rule: single prime iff (4 does not divide m or r = 3 mod 4) and r != 1 mod every Fermat prime dividing m
    rule = (m % 4 || r % 4 == 3) && #select(l -> m % l == 0 && r % l == 1, fermat) == 0;
    rulenof = (m % 4 || r % 4 == 3);
    if (rule != single, rulebad++); if (rulenof != single, rulectl++);
    if (single, nS++; next);
    found = 0;
    for (j = 2, #pr3, if (found, break); for (i = 1, j - 1, if (larsenP(r, m, pr3[i]*pr3[j]), found = 1; break)));
    if (!found, for (k = 3, #pr3, if (found, break); for (j = 2, k - 1, if (found, break); for (i = 1, j - 1,
      if (larsenP(r, m, pr3[i]*pr3[j]*pr3[k]), found = 1; break)))));
    if (found, n23++, nnone++; listput(none, [r, m]))));
  print("   P = 1: ", nP1, "; single prime: ", nS, "; two or three primes < 600: ", n23, "; none: ", nnone, " ", Vec(none));
  ok("K1 89 + 159 + 23 + 6 = 277", nP1 == 89 && nS == 159 && n23 == 23 && nnone == 6);
  ok("K2 the classes with no P are 5, 7 mod 12 and 5, 7, 17, 19 mod 24", Set(Vec(none)) == Set([[5,12],[7,12],[5,24],[7,24],[17,24],[19,24]]));
  ok("K3 the single-prime rule (with its Fermat-prime clause) is exact", rulebad == 0);
  ctl("K-c1 the rule without the Fermat-prime clause is exact as well", rulectl == 0);
}

\\ ---------------------------------------------------------------------------------------------
print("== L. Section 5.3: the device for (a,b) = (1,5) in the class 23 mod 30 with p0 = 23 ==");
{
  okadm = admissible(1, 5, 23);
  \\ targets: PP = 1 (mod 30) and PP = 5/23 (mod 11); they agree mod gcd(30, 22) = 2 (both odd)
  t = lift(chinese(Mod(1, 15), Mod(5, 11)/Mod(23, 11)));   \\ target mod 165 (odd part)
  oddt = oddord(t, 165);
  o = znorder(Mod(t, 165)); c = Mod(t, 165)^((o + 1)/2);
  comps = [Mod(lift(c), 3), Mod(lift(c), 5), Mod(lift(c), 11)];
  for (i = 1, 3, if (lift(comps[i]) % [3,5,11][i] == 1, comps[i] = -comps[i]));
  a0 = chinese(concat(comps, [Mod(3, 4)])); q0 = 660; l0 = lcm(2, znorder(a0));
  pr = primesin(lift(a0), q0, 6); bad = 0; cnt = 0;
  forsubset([6, 2], S, PP = pr[S[1]] * pr[S[2]]; n = 23 * PP; cnt++;
    if (n % 30 != 23 || (n - 5) % 22, bad++));
  print("   23 admissible for (1,5): ", okadm, "; target of odd order: ", oddt, "; a0 = ", lift(a0), " mod 660, l0 = ", l0, "; products: ", cnt, ", failures: ", bad);
  ok("L1 p0 = 23 is an admissible multiplier for (1,5), the target has odd order, gcd(a0-1, 660) = 2, l0 = 2 mod 4", okadm && oddt && gcd(lift(a0) - 1, 660) == 2 && l0 % 4 == 2);
  ok("L2 n = 23*PP = 23 (mod 30) and 22 | n - 5 for products of two primes = a0 (mod 660)", bad == 0 && cnt == 15);
  ctl("L-c1 p0 = 23 is an admissible multiplier for (1,7)", admissible(1, 7, 23));
}

\\ ---------------------------------------------------------------------------------------------
print("== M. Section 9: Lemma 9.4 (residues), Lemma 9.6 (Lemma 18+), the composition of Theorem 1.8, Lemma 9.9 (witnesses), the hypotheses of Lemma 9.5 ==");
\\ Finite and elementary statements of Section 9 only. Not checked: Proposition 9.2 (a character sum over Larsen's
\\ groups), Lemma 9.5 (the sieve), Theorem 1.7; the last prime of Lemma 9.6 is found by search, not by the sieve.
\\ M1. Lemma 9.4: residues a_i = 3 (mod 4), a_i != 1 mod every odd prime of q, prod a_i = a (mod q), k in {2,3}.
resunits(q) = { my(Q = lcm(q, 4), f = factor(q)[,1]~, v = List());
  for (u = 1, Q - 1, if (gcd(u, Q) != 1 || u % 4 != 3, next);
    if (#select(l -> l > 2 && (u - 1) % l == 0, f) > 0, next); listput(v, u % q)); Set(Vec(v)); }
prodset(A, B, q) = { my(v = List()); for (i = 1, #A, for (j = 1, #B, listput(v, (A[i]*B[j]) % q))); Set(Vec(v)); }
{
  m1cls = 0; m1bad = 0; m1excl = 0; m1exclhit = 0; m1k2 = 0;
  for (q = 2, 120, R1 = resunits(q); R2 = prodset(R1, R1, q); R3 = prodset(R2, R1, q); R4 = prodset(R3, R1, q);
    for (a = 1, q - 1, if (gcd(a, q) != 1, next);
      if (q % 12 == 0 && (a % 12 == 5 || a % 12 == 7),
        m1excl++; if (setsearch(R2, a) || setsearch(R3, a) || setsearch(R4, a), m1exclhit++); next);
      m1cls++; if (setsearch(R2, a), m1k2++); if (!setsearch(R2, a) && !setsearch(R3, a), m1bad++)));
  print("   reduced classes a mod q, 2 <= q <= 120, with integers = 1 or 11 (mod 12): ", m1cls, "; without k in {2,3}: ", m1bad,
        "; with k = 2: ", m1k2, "; excluded classes (12 | q, a = 5, 7 mod 12): ", m1excl);
  ok("M1 Lemma 9.4: k in {2,3} exists for every such class", m1bad == 0 && m1cls > 0);
  ctl("M1-c1 the excluded classes 5, 7 mod 12 (12 | q) have such residues for some k in {2,3,4}", m1exclhit > 0);
}
\\ M2. Lemma 9.6, following its proof: residues by search, p_1 (,p_2) by Dirichlet search, the last prime by a direct
\\ search under the class conditions of step 3 and the split condition (in place of Lemma 9.5).
lift3(t, q, oq) = { my(x = if (q % 4 == 0, lift(t), lift(chinese(t, Mod(3, 4)))));
  if (x % 4 != 3 || #select(l -> (x - 1) % l == 0, oq) > 0, -1, x); }
findres(a, q) = { my(Q = lcm(q, 4), oq = select(l -> l > 2, factor(q)[,1]~), U = List(), x);
  for (u = 1, Q - 1, if (gcd(u, Q) == 1 && u % 4 == 3 && #select(l -> (u - 1) % l == 0, oq) == 0, listput(U, u)));
  U = Vec(U);
  for (i = 1, #U, x = lift3(Mod(a, q)/Mod(U[i], q), q, oq); if (x >= 0, return([U[i], x])));
  for (i = 1, #U, for (j = 1, #U, x = lift3(Mod(a, q)/Mod(U[i]*U[j], q), q, oq); if (x >= 0, return([U[i], U[j], x]))));
  0; }
classok(p, q, g, ps, L) = { my(gf = if (g == 1, [], factor(g)[,1]~));
  if (q % 3 != 0 && p % 3 != 2, return(0));
  for (i = 1, #gf, if (q % gf[i] != 0 && (p % gf[i] == 0 || p % gf[i] == 1), return(0)));
  for (i = 1, #ps, if (p % ps[i] == 0 || p % ps[i] == 1, return(0)));
  for (i = 1, #L, if (p % L[i] == 0 || p % L[i] == 1, return(0)));
  1; }
allsplit(n, v) = { my(f = factor(n)[,1]); for (i = 1, #f, if (kronecker(v, f[i]) != 1, return(0))); 1; }
\\ returns [P, list of primes, v, gP square mod lambda(P)/2, gP of odd order mod lambda(P)/2]; mode 0: Lemma 9.6;
\\ mode 1: control, last prime without the split condition; mode 2: control, a last prime with chi((p-1)/2) = -1 and all split
lemma18plus(a, q, g, mode) = {
  my(Q = lcm(q, 4), as = findres(a, q), k, ps = List(), L = List(), p, v, Lv, M, pk, cnt, LL, P, gP);
  if (as == 0, return(0)); k = #as;
  for (i = 1, k - 1, p = as[i] + Q * (1 + (10^3 + g) \ Q);
    while (!isprime(p) || p <= g || !classok(p, q, g, Vec(ps), []), p += Q); listput(ps, p));
  ps = Vec(ps); v = g * prod(i = 1, #ps, ps[i]);
  Lv = []; for (i = 1, #ps, Lv = setunion(Lv, Set(factor((ps[i] - 1)/2)[,1]~)));
  p = as[k] + Q * (1 + ps[#ps] \ Q); cnt = 0;
  while (cnt < 10^6, cnt++; p += Q;
    if (!isprime(p) || !classok(p, q, g, ps, Lv), next);
    if (#select(l -> kronecker(p, l) != kronecker(v, l), Lv) > 0, next);
    M = (p - 1)/2;
    if (mode == 0 && !allsplit(M, v), next);
    if (mode == 2 && (kronecker(v, M) != -1 || !allsplit(M, v)), next);
    pk = p; break);
  if (cnt >= 10^6, return(0));
  P = prod(i = 1, #ps, ps[i]) * pk; LL = lcm(apply(t -> (t - 1)/2, concat(ps, [pk]))); gP = g * P;
  [P, concat(ps, [pk]), v, LL, issquare(Mod(gP, LL)), oddord(gP, LL)]; }
check18(a, q, g, R) = { my(P = R[1], LL = R[4], f = factor(P)[,1]);
  issquarefree(P) && P % 2 && #f >= 2 && gcd(P, g) == 1 && #select(t -> t % 4 != 3, f~) == 0 && LL % 2 &&
  LL == lcm(apply(t -> (t - 1)/2, f~)) && gcd(LL, q) == 1 && gcd(LL, g * P) == 1 &&
  Mod(P, q) == Mod(a, q) && R[5]; }
\\ M3. The composition of Theorem 1.8 for a few compatible classes that are not reduced, from Larsen's a mod q onward.
lamsf(n) = if (n == 1, 1, lcm(apply(t -> t - 1, factor(n)[,1]~)));
compatible(r, m) = { my(g = gcd(r, m), h = gcd(lamsf(g), m));
  if (gcd(g, 2 * eulerphi(g)) > 1 || (r - 1) % h != 0, return(0));
  if (m % 36 == 0 && r % 12 == 3 && ((r/g) % 12 == 5 || (r/g) % 12 == 7), return(0)); 1; }
\\ Larsen's class a mod q (p. 50) from the representative r; returns [a, q] or 0 if not reduced
larsenclass(r, m) = { my(g = gcd(r, m), mt = if (g % 3 == 0 && m % 9 != 0, m/3, m), lg = lamsf(g), q = lcm(mt, lg), x);
  x = iferr(chinese(Mod(r/g, mt), Mod(1, lg)/Mod(g, lg)), E, 0); if (x == 0, return(0));
  if (gcd(lift(x), q) != 1, return(0)); [lift(x), q]; }
goodrep(r, m) = { my(g = gcd(r, m), j = 0); while (gcd((r + j*m)/g, m) != 1, j++); r + j*m; }
has1or11(a, q) = #select(j -> (a + j*q) % 12 == 1 || (a + j*q) % 12 == 11, [0..11]) > 0;
sqrtnot1(x, N) = { my(f = factor(N), c = []); for (i = 1, #f~, my(pe = f[i,1]^f[i,2], s);
    if (!issquare(Mod(x, pe), &s), return(0)); if (lift(s) % f[i,1] == 1, s = -s); c = concat(c, [s]));
  if (#c == 0, Mod(0, 1), chinese(c)); }
{
  \\ M2: Lemma 9.6 on a list of (a, q, g); the classes include q divisible by 3, 4, 8, 12 and g with primes in and outside q
  cases = [[1, 4, 1], [13, 20, 3], [11, 20, 15], [67, 110, 33], [117, 140, 5], [177, 220, 33], [1, 24, 1], [23, 24, 35],
           [7, 15, 11], [1, 12, 7], [11, 36, 1], [5, 8, 3]];
  m2ok = 0; m2odd = 0; m2tot = 0; m2ctl1 = 0; m2ctl2 = 0;
  for (i = 1, #cases, my(a = cases[i][1], q = cases[i][2], g = cases[i][3], R, R1, R2);
    if (!has1or11(a, q), print("   case ", cases[i], " does not contain 1 or 11 mod 12; skipped"); next);
    m2tot++; R = lemma18plus(a, q, g, 0);
    if (R == 0, print("   case ", cases[i], ": no P found"); next);
    if (check18(a, q, g, R), m2ok++); if (R[6], m2odd++);
    print("   (a,q,g) = ", cases[i], ": P = ", R[2], ", lambda(P)/2 = ", R[4], ", gP square: ", R[5], ", gP of odd order: ", R[6]);
    R1 = lemma18plus(a, q, g, 1); if (R1 != 0 && !R1[5], m2ctl1++);
    R2 = lemma18plus(a, q, g, 2); if (R2 != 0, m2ctl2++));
  ok("M2 Lemma 9.6: P found and every conclusion re-checked from the definitions, in every case", m2ok == m2tot && m2tot >= 10);
  print("   cases where gP even has odd order (the printed Lemma 18's conclusion): ", m2odd, " of ", m2tot);
  ok("M2b in some case gP is a square but not of odd order (Lemma 18+ is weaker than the printed Lemma 18)", m2odd < m2tot);
  ctl("M2-c1 without the split condition the first admissible last prime still makes gP a square, in every case", m2ctl1 == 0);
  ctl("M2-c2 a last prime with chi((p-1)/2) = -1 has every prime factor of (p-1)/2 split (implementation check)", m2ctl2 > 0);
}
{
  \\ M3: Theorem 1.8's bookkeeping for compatible classes that are not reduced
  cls = [[39, 60], [0, 15], [0, 33], [25, 35], [33, 132], [0, 561], [21, 45], [0, 7*23]];
  m3tot = 0; m3ok = 0; m3bad = 0; m3l04 = 0; m3ctl = 0; m3rep = 0;
  for (i = 1, #cls, my(r = cls[i][1], m = cls[i][2], g, rr, LC, a, q, R, P, LL, ap, qp, a0, q0, l0, pr, n, okc, bad3);
    if (!compatible(r, m), print("   ", cls[i], " incompatible; skipped"); next);
    g = gcd(r, m);
    if (larsenclass(r, m) == 0, m3rep++);
    rr = goodrep(r, m); LC = larsenclass(rr, m); a = LC[1]; q = LC[2];
    if (!has1or11(a, q), print("   ", cls[i], ": needs Larsen's Lemmas 16-17; skipped"); next);
    m3tot++; R = lemma18plus(a, q, g, 0); P = R[1]; LL = R[4];
    ap = lift(chinese(Mod(1, q), Mod(1, LL)/Mod(g*P, LL))); qp = lcm(q, LL);
    q0 = lcm(qp, 4);
    a0 = lift(chinese([Mod(-1, oddpart(q)), Mod(-1, 2^max(2, valuation(q, 2))), sqrtnot1(ap, LL)]));
    l0 = znorder(Mod(a0, q0)); if (l0 % 4 == 0, m3l04++);
    okc = Mod(a0, qp)^2 == Mod(ap, qp) && a0 % 4 == 3 && gcd(a0 - 1, q0) == 2 && l0 % 2 == 0;
    pr = primesin(a0, q0, 6); bad3 = 0;
    forsubset([6, 2], S, n = g * P * pr[S[1]] * pr[S[2]];
      if (n % m != r % m || (n - 1) % lamsf(g * P) != 0, okc = 0));
    forsubset([6, 3], S, n = g * P * pr[S[1]] * pr[S[2]] * pr[S[3]];
      if (n % m != r % m || (n - 1) % lamsf(g * P) != 0, bad3++));
    if (bad3 == 0, m3ctl++);
    if (okc, m3ok++, m3bad++);
    print("   ", r, " mod ", m, ": representative ", rr, ", a = ", a, " mod ", q, ", P = ", R[2], ", a0 = ", a0, " mod ", q0, ", l0 = ", l0));
  print("   classes: ", m3tot, "; with 4 | l0: ", m3l04, "; representatives that make Larsen's a mod q non-reduced: ", m3rep);
  ok("M3 Theorem 1.8 bookkeeping: a0^2 = a' (mod q'), a0 = 3 (mod 4), gcd(a0-1,q0) = 2, and n = gP*PP = r (mod m), lambda(gP) | n-1 for products of two primes = a0 (mod q0)", m3ok == m3tot && m3tot >= 6);
  ok("M3b some class needs 4 | l0 (Theorem 1.7 beyond Larsen's 4 not dividing l0)", m3l04 > 0);
  ok("M3c some listed representative makes Larsen's a mod q non-reduced (25 mod 35; 0 mod 15, 33, 561)", m3rep > 0);
  ctl("M3-c1 products of three primes = a0 (mod q0) also give n = r (mod m) and lambda(gP) | n-1, in some class", m3ctl > 0);
}
\\ M4: Definition 9.8 (odd-order witness, sq = 0; square witness, sq = 1) and the construction of Lemma 9.9
witt(M, r, m) = { my(g = gcd(r, m), lM, x);
  if (M % 2 == 0 || !issquarefree(M) || gcd(M, eulerphi(M)) != 1 || gcd(M, m) != g, return(0));
  lM = lamsf(M);
  x = iferr(chinese(Mod(1, lM)/Mod(M, lM), Mod(r/g, m/g)/Mod(M/g, m/g)), E, 0); x; }
iswit(M, r, m, sq) = { my(t = witt(M, r, m)); if (t == 0, return(0)); if (sq, issquare(t), oddord(lift(t), t.mod)); }
{
  carm = List(); forstep (n = 3, 10^6, 2, if (!isprime(n) && issquarefree(n),
    my(f = factor(n)[,1]); if (#select(p -> (n - 1) % (p - 1) != 0, f~) == 0, listput(carm, n))));
  carm = Vec(carm);
  m4a = #select(n -> iswit(n, n % 480, 480, 0), carm);
  print("   Carmichael numbers below 10^6: ", #carm, "; odd-order witnesses of their own classes mod 480: ", m4a);
  ok("M4 every Carmichael number below 10^6 (43) is an odd-order witness of its class mod 480 ((i) => (ii) of Corollary 1.10)", #carm == 43 && m4a == 43);
  \\ the class 39 mod 60 and its witness 8319 = 3*47*59 (no Carmichael number below 2^64 is = 39 mod 60, Remark 9.10)
  M = 8319; r = 39; m = 60; g = gcd(r, m); t = witt(M, r, m); Qw = t.mod; q0 = lcm(4, Qw);
  o = znorder(t); s = t^((o + 1)/2);
  a0 = lift(chinese([Mod(-1, 2^max(2, valuation(Qw, 2))), sqrtnot1(lift(s^2), oddpart(Qw))]));
  l0 = znorder(Mod(a0, q0)); pr = primesin(a0, q0, 6); bad = 0;
  forsubset([6, 2], S, n = M * pr[S[1]] * pr[S[2]]; if (n % m != r || (n - 1) % lamsf(M) != 0, bad++));
  print("   39 mod 60: M = 8319 witness: ", iswit(M, r, m, 0), "; t = ", lift(t), " mod ", Qw, " (order ", o, "); a0 = ", a0, " mod ", q0, ", l0 = ", l0, "; failures: ", bad);
  ok("M4b 8319 is an odd-order witness of 39 mod 60; gcd(a0-1, q0) = 2, 4 does not divide l0, and n = M*PP = 39 (mod 60), lambda(M) | n-1 for products of two primes = a0 (mod q0)",
     iswit(M, r, m, 0) && gcd(a0 - 1, q0) == 2 && a0 % 4 == 3 && l0 % 4 != 0 && bad == 0);
  ctl("M4-c1 M = g = 3 is an odd-order witness of 39 mod 60", iswit(3, 39, 60, 0));
  ctl("M4-c2 15 (not a Carmichael number) is an odd-order witness of 15 mod 480", iswit(15, 15, 480, 0));
  ctl("M4-c3 the base-2 pseudoprime 341 is an odd-order witness of 341 mod 480", iswit(341, 341, 480, 0));
  ok("M4c 561 is a witness of 561 mod 480 in both forms; 33 is not a square witness of 33 mod 480 (3 is not a square mod 5)", iswit(561, 561 % 480, 480, 0) && iswit(561, 561 % 480, 480, 1) && !iswit(33, 33, 480, 1));
}

{
  \\ M5: the hypotheses of Lemma 9.5. chi_F = kronecker(coredisc(v), .); for odd n > 0 it is the Jacobi symbol (v/n).
  vs = [-1, -3, 2, 3, 5, 6, 7, 10, -10, 15, 21, 30, 35, -6]; m5id = 0; m5par = 0; m5par4 = 0; m5cls = 0;
  for (i = 1, #vs, my(v = vs[i], D = coredisc(v), W8 = 8*abs(v), W4 = 4*abs(v), cnt);
    forstep (n = 1, 2001, 2, if (kronecker(D, n) != kronecker(v, n), m5id++));
    \\ every admissible class c mod 8|v|: chi_F((p-1)/2) is constant (= chi_F((c-1)/2)) on the primes p = c (mod 8|v|), p < 10^5
    for (c = 1, W8 - 1, if (gcd(c, W8) != 1 || c % 4 != 3 || gcd((c - 1)/2, W8/2) != 1, next); m5cls++;
      forprime (p = 3, 10^5, if (p % W8 == c && kronecker(D, (p - 1)/2) != kronecker(D, (c - 1)/2), m5par++)));
    \\ the same with 4|v| in place of 8|v| (only a divisor of 8v when v is odd; the claim concerns v even or v = 3 mod 4)
    if (v % 2 == 0 || v % 4 == 3,
      for (c = 1, W4 - 1, if (gcd(c, W4) != 1 || c % 4 != 3 || gcd((c - 1)/2, W4/2) != 1, next);
        my(vals = Set()); forprime (p = 3, 10^4, if (p % W4 == c, vals = setunion(vals, [kronecker(D, (p - 1)/2)])));
        if (#vals > 1, m5par4++))));
  print("   v in ", vs, ": chi_F(n) != (v/n) for odd n <= 2001: ", m5id, "; admissible classes mod 8|v|: ", m5cls,
        "; primes p < 10^5 where chi_F((p-1)/2) != chi_F((c-1)/2): ", m5par, "; classes mod 4|v| with both values: ", m5par4);
  ok("M5 chi_F(n) = (v/n) for odd n, and with 8v | W the value chi_F((p-1)/2) is constant on each admissible class (the parity congruence of Lemma 9.5)",
     m5id == 0 && m5par == 0 && m5cls > 0);
  ctl("M5-c1 with 4|v| in place of 8|v| (v even or v = 3 mod 4) the value is constant on every admissible class as well", m5par4 == 0);
  \\ the two examples after Lemma 9.5
  c3 = 0; forprime (p = 5, 10^5, if (p % 48 == 3, c3++));
  e1 = 1; forprime (p = 3, 10^5, if (p % 24 == 11 && kronecker(12, (p - 1)/2) != -1, e1 = 0); if (p % 24 == 23 && kronecker(12, (p - 1)/2) != 1, e1 = 0));
  e2 = 1; forprime (p = 3, 10^5, if (p % 16 == 3 && kronecker(8, (p - 1)/2) != 1, e2 = 0); if (p % 16 == 11 && kronecker(8, (p - 1)/2) != -1, e2 = 0));
  ok("M5b (v,W,c) = (2,48,3) meets every hypothesis but (c,W) = 1, and no prime 5 <= p < 10^5 is = 3 (mod 48); for v = 3, W = 12, c = 11: chi_F((p-1)/2) = -1 for p = 11 and +1 for p = 23 (mod 24); for v = 2, W = 8, c = 3 (d_F | W, 8 | W): +1 for p = 3 and -1 for p = 11 (mod 16)",
     c3 == 0 && 48 % (8*2) == 0 && 3 % 4 == 3 && gcd((3-1)/2, 48/2) == 1 && kronecker(coredisc(2), (3-1)/2) == 1 && gcd(3, 48) > 1
     && gcd(11, 12) == 1 && 11 % 4 == 3 && gcd((11-1)/2, 12/2) == 1 && 12 % (8*3) != 0 && e1
     && 8 % coredisc(2) == 0 && 8 % 8 == 0 && 8 % (8*2) != 0 && gcd(3, 8) == 1 && gcd((3-1)/2, 8/2) == 1 && kronecker(8, 1) == 1 && e2);
}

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
  MN = 1000; ncomp = 0; n12fail = 0; nA = 0; nB = 0; nother = 0; fixok = 0; fixbad = 0; ctlfix = 0; ex = [];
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

\\ ---------------------------------------------------------------------------------------------
print("== O. Section 4.6: the double count of Lemma 4.10 (exact identity on small cases) ==");
\\ Elements x_1..x_n of Z/mm, target gg, window I = [lo, hi]. Z_I = subsets T with |T| in I and sum(T) = gg.
\\ Identity: sum over J-subsets P of #{T in Z_I, T subset of P} = sum_{T in Z_I} C(n-|T|, J-|T|)
\\           = C(n,J) * sum_{T in Z_I} C(J,|T|)/C(n,|T|).   Control: the last sum without C(J,|T|).
cntsz(v, mm) = { my(n = #v, c = matrix(n + 1, mm)); c[1, 1] = 1;
  for (i = 1, n, forstep (s = i, 1, -1, for (r = 0, mm - 1, c[s + 1, (r + v[i]) % mm + 1] += c[s, r + 1])));
  c; }   \\ c[s+1, r+1] = number of T with |T| = s and sum = r (mod mm)
{
  ocases = [[14, 7, 2, 5, 7], [16, 8, 3, 5, 9], [15, 6, 2, 4, 6]];   \\ [n, J, lo, hi, mm]
  okid = 0; okineq = 0; ctlid = 0;
  for (ci = 1, #ocases, my(n = ocases[ci][1], JJ = ocases[ci][2], lo = ocases[ci][3], hi = ocases[ci][4], mm = ocases[ci][5],
      v, gg, c, lhs = 0, r1 = 0, r2 = 0, r3 = 0, zi = 0, s0 = lo);
    setrand(1000 + ci); v = vector(n, i, random(mm)); gg = random(mm);
    c = cntsz(v, mm);
    for (s = lo, hi, my(z = c[s + 1, gg + 1]); zi += z; r1 += z * binomial(n - s, JJ - s);
      r2 += z * binomial(JJ, s) / binomial(n, s); r3 += z / binomial(n, s));
    r2 *= binomial(n, JJ); r3 *= binomial(n, JJ);
    forsubset([n, JJ], P, my(w = vector(JJ, i, v[P[i]]), cp = cntsz(w, mm));
      for (s = lo, hi, lhs += cp[s + 1, gg + 1]));
    print("   n = ", n, ", J' = ", JJ, ", I = [", lo, ",", hi, "], Z/", mm, ": LHS = ", lhs, ", sum C(n-|T|,J'-|T|) = ", r1,
          ", C(n,J') sum C(J',|T|)/C(n,|T|) = ", r2, ", without C(J',|T|): ", r3, ", |Z_I| = ", zi);
    if (lhs == r1 && lhs == r2, okid++);
    if (zi >= binomial(n, s0) * lhs / (binomial(n, JJ) * 2^JJ), okineq++);
    if (r3 == lhs, ctlid++));
  ok("O1 Lemma 4.10's identity holds exactly in all 3 cases", okid == #ocases);
  ok("O2 the upper estimate |Z_I| >= C(n,s0) LHS / (C(n,J') 2^J') holds in all 3 cases", okineq == #ocases);
  ctl("O-c1 the identity without the factor C(J',|T|) holds in some case", ctlid > 0);
}

print();
print("passes: ", npass, "   failures: ", nfail, "   controls: ", ncontrol, "   controls that held (defects): ", ncontrolbad);
if (nfail == 0 && ncontrolbad == 0, print("ALL CHECKS PASS; ALL CONTROLS FAIL AS REQUIRED"), print("THERE ARE DEFECTS"));
quit;
