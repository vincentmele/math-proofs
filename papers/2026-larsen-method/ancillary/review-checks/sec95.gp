\\ sec95.gp: independent checks of Section 9.5 of the paper (PARI/GP 2.19.1). Written for a review; shares no code with
\\ every-odd-b/{sqmult/main.go, check-sqmult.gp}.
\\ Run:  gp -q sec95.gp < /dev/null   in a directory holding construct.out (every-odd-b/run1001).
\\
\\ R1  The sieve inputs.  For every row of construct.out in cases B, C, D, recompute v from the case
\\     (B: -1; C: 3; D: -3 p1, p1 the smaller prime of P) and re-check, from Lemma 9.5 (sigma = -1),
\\     every hypothesis on (v, W, c): v squarefree, v != 1, 8v | W, (c, W) = 1, c = sigma + 2 (mod 4),
\\     ((c - sigma)/2, W/2) = 1, kronecker(v, (c - sigma)/2) = 1; and that the last prime is = c (mod W),
\\     exceeds W, and has every prime of (p - sigma)/2 split (kronecker(v, l) = 1).
\\ R2  The parity identity for sigma = -1 (the step of Lemma 9.5 that sees the sign).  For several
\\     (v, W) with 8v | W and every admissible class c mod W, and every prime p <= X in the class:
\\     (-1)^{Omega_I((p+1)/2)} = kronecker(v, (c+1)/2), I = {l prime, l !| W, kronecker(v,l) = -1}.
\\     Must-fail: classes with kronecker(v, (c+1)/2) = -1 contain NO prime with all l | (p+1)/2 split.
\\     Positive: classes with +1 contain such primes.  Control on the hypothesis 8v | W: with only
\\     4v | W (v = 3, W = 12) the parity is not constant on a class.
\\ R3  The case-D parity formula at EVERY admissible c1 (the construction checks it only at the chosen c1):
\\     kronecker(-3 p1, n) = -kronecker(n, p1), n = (c-1)/2, for p1 = 11 (12) prime < 2000, s = 1, 5, 7, 35.
\\     Must-fail: the formula with the sign reversed holds nowhere.
\\ R4  The last claim of Remark 9.14 for EVERY admissible a0 (the first check took one a0 per P): if b/P is a
\\     square but not of odd order modulo M, every a0 with a0^2 = b/P (M), a0 = a+2 (4), (a0 - a, 4M) = 2
\\     has 4 | lcm(2, ord_{4M} a0); if of odd order, some such a0 has 4 !| l0.

default(parisize, 10^8);
nok = 0; nfail = 0;
ok(name, c) = if (c, nok++; print("PASS  ", name), nfail++; print("FAIL  ", name));

readrows(fname) = {
  my(L = readstr(fname), R = List());
  for (i = 1, #L, my(w = strsplit(L[i], " ")); if (#w >= 3, listput(R, w)));
  Vec(R);
}
num(s) = eval(s);

\\ ---------- R1 ----------
print("== R1: the classes fed to the sieve satisfy the lemma's hypotheses ==");
{
  rows = readrows("construct.out");
  nB = 0; nC = 0; nD = 0; bad = 0;
  for (i = 1, #rows,
    my(w = rows[i], a = num(w[1]), b = num(w[2]), P = num(w[3]), k = w[4], W = num(w[5]), c = num(w[6]));
    if (k == "A", next);
    my(sig, v, p);
    if (k == "B", sig = 1; v = -1; p = P; nB++);
    if (k == "C", sig = -1; v = 3; p = P; nC++);
    if (k == "D", my(f = factor(P)[, 1]); sig = 1; v = -3 * f[1]; p = f[2]; nD++);
    my(n = (c - sig) / 2, good = 1);
    good = good && issquarefree(v) && v != 1;
    good = good && (W % (8 * abs(v)) == 0);
    good = good && gcd(c, W) == 1 && (c - sig - 2) % 4 == 0;
    good = good && denominator(n) == 1 && gcd(n, W / 2) == 1 && kronecker(v, n) == 1;
    good = good && isprime(p) && p > W && (p - c) % W == 0;
    my(m = (p - sig) / 2, fm = factor(m)[, 1]);
    for (j = 1, #fm, if (kronecker(v, fm[j]) != 1, good = 0));
    if (k == "D", my(p1 = factor(P)[1, 1]); good = good && p1 % 12 == 11 && p1 < W && W % p1 == 0);
    if (!good, bad++; if (bad <= 5, print("   bad row: ", w))));
  print("   rows checked: B ", nB, ", C ", nC, ", D ", nD, "; failing: ", bad);
  ok("R1 every sieve input (v, W, c) meets the hypotheses and the last prime has the split property", bad == 0 && nB == 501 && nC == 501 && nD == 501);
}

\\ ---------- R2 ----------
print("== R2: the parity identity for sigma = -1 ==");
\\ omegaI(n, v, W): number of prime factors of n (with multiplicity) that are inert, i.e. l !| W, kronecker(v,l) = -1
omegaI(n, v, W) = { my(F = factor(n), t = 0); for (i = 1, #F~, my(l = F[i, 1]); if (W % l != 0 && kronecker(v, l) == -1, t += F[i, 2])); t; }
allsplit(n, v) = { my(F = factor(n)[, 1]); for (i = 1, #F, if (kronecker(v, F[i]) != 1, return(0))); 1; }
\\ test(v, W, X): for each admissible class c mod W, check the identity on every prime p <= X, p = c (W)
test(v, W, X) = {
  my(nid = 0, nbad = 0, zeroneg = 1, pospos = 1, ncl = 0, nneg = 0, npos = 0, cntpos = 0);
  for (c = 1, W - 1,
    if (gcd(c, W) != 1 || c % 4 != 1 || gcd((c + 1) / 2, W / 2) != 1, next);
    ncl++;
    my(chi = kronecker(v, (c + 1) / 2), cnt = 0);
    forstep (p = c, X, W, if (isprime(p),
      my(n = (p + 1) / 2);
      nid++; if ((-1)^omegaI(n, v, W) != chi, nbad++);
      if (allsplit(n, v), cnt++)));
    if (chi == -1, nneg++; if (cnt > 0, zeroneg = 0), npos++; cntpos += cnt; if (cnt == 0, pospos = 0)));
  [ncl, nneg, npos, nid, nbad, zeroneg, pospos, cntpos];
}
{
  X = 2 * 10^5;
  cases = [[3, 24], [3, 120], [-1, 8], [-1, 24], [2, 16], [-3, 24], [-3*11, 24*11], [5, 40], [-7, 56], [-5*7, 8*35]];
  \\ (v = -3, W = 24 has no class with chi = -1: (-3/n) = (n/3) = 1 for n = 1, 7 mod 12; so the must-fail
  \\  side is required over all cases together, not case by case)
  allgood = 1; totneg = 0;
  for (i = 1, #cases, my(v = cases[i][1], W = cases[i][2], r = test(v, W, X));
    print("   v = ", v, ", W = ", W, ": classes ", r[1], " (chi = -1: ", r[2], ", chi = +1: ", r[3], "); primes tested ", r[4],
          "; identity failures ", r[5], "; chi=-1 classes all empty: ", r[6], "; chi=+1 classes all non-empty: ", r[7],
          " (", r[8], " split-all primes)");
    totneg += r[2];
    if (r[5] != 0 || !r[6] || !r[7] || r[3] == 0, allgood = 0));
  print("   classes with chi = -1, over all cases: ", totneg);
  ok("R2a parity identity holds on every prime; chi = -1 classes empty (must-fail); chi = +1 classes non-empty (positive)", allgood && totneg > 0);
  \\ control on 8v | W: v = 3, W = 12 (only 4v | W): the class 1 mod 12 has both parities
  my(par = Set());
  forstep (p = 1, 10^4, 12, if (isprime(p), par = setunion(par, [kronecker(3, (p + 1) / 2)])));
  print("   v = 3, W = 12, class 1: values of kronecker(3, (p+1)/2) seen: ", par);
  ok("R2b control: with 4v | W only, the parity is not constant on a class (so 8v | W is needed)", #par == 2);
}

\\ ---------- R3 ----------
print("== R3: the case-D parity formula at every admissible c1 ==");
\\ build c mod W from (c1) 3 mod 8, (c2) 2 mod 3, (c3) -1 mod l in S', (c4) residues at L, (c5) c1 mod p1
caseDclass(s, p1) = {
  my(Sp = if (s == 1, [], select(l -> l != 3, factor(s)[, 1]~)), L = factor((p1 - 1) / 2)[, 1]~, x = Mod(3, 8));
  x = chinese(x, Mod(2, 3));
  for (i = 1, #Sp, x = chinese(x, Mod(-1, Sp[i])));
  for (i = 1, #L, my(l = L[i], want = kronecker(-3, l), cl = 0);
    for (t = 2, l - 1, if (kronecker(t, l) == want, cl = t; break));
    x = chinese(x, Mod(cl, l)));
  x;
}
{
  svals = [1, 5, 7, 35];
  ntot = 0; nform = 0; nrev = 0; nsat = 0; np1 = 0;
  for (si = 1, #svals, my(s = svals[si], Sp = if (s == 1, [], select(l -> l != 3, factor(s)[, 1]~)));
    forprime (p1 = 11, 2000, if (p1 % 12 != 11, next);
      my(skip = 0); for (i = 1, #Sp, if (p1 % Sp[i] == 0 || p1 % Sp[i] == 1, skip = 1)); if (skip, next);
      np1++;
      my(x0 = caseDclass(s, p1), v = -3 * p1, any = 0);
      for (c1 = 2, p1 - 1,
        my(x = chinese(x0, Mod(c1, p1)), c = lift(x), n = (c - 1) / 2);
        if (c <= 1, c += x.mod; n = (c - 1) / 2);
        ntot++;
        my(lhs = kronecker(v, n), r = kronecker(n, p1));
        if (lhs == -r, nform++);
        if (lhs == r, nrev++);
        if (lhs == 1, any = 1));
      if (any, nsat++)));
  print("   (s, p1) pairs: ", np1, "; classes tested: ", ntot, "; formula holds: ", nform, "; reversed formula holds: ", nrev,
        "; pairs with an admissible c1: ", nsat);
  ok("R3a chi_F(n) = -(n/p1) at every admissible c1", nform == ntot);
  ok("R3b must-fail: the reversed sign holds nowhere", nrev == 0);
  ok("R3c every (s, p1) has a c1 with chi_F(n) = 1", nsat == np1);
}

\\ ---------- R4 ----------
print("== R4: Remark 9.14 for every admissible a0 ==");
lamA(P, a) = lcm(apply(r -> (r - a) / 2, factor(P)[, 1]~));
{
  rows = readrows("construct.out");
  nrows = 0; nnot = 0; nnotall4 = 0; nodd = 0; nodd_some = 0; nroots = 0;
  for (i = 1, #rows, my(w = rows[i], a = num(w[1]), b = num(w[2]), P = num(w[3]), M = lamA(P, a));
    nrows++;
    my(u = Mod(b, M) / Mod(P, M), F = factor(M), od = (znorder(u) % 2 == 1));
    \\ the allowed roots at each l^e: both square roots +-t, minus the one = a (mod l)
    my(choices = vector(#F~, j, my(l = F[j, 1], e = F[j, 2], q = l^e, t = Mod(truncate(sqrt(lift(u) + O(l^e))), q));
        if (t^2 != Mod(lift(u), q), error("no root at ", [w, l]));
        select(y -> lift(y) % l != a % l, [t, -t])));
    my(all4 = 1, some2 = 0, cnt = 0);
    forvec (z = vector(#F~, j, [1, #choices[j]]),
      my(x = Mod(a + 2, 4)); for (j = 1, #F~, x = chinese(x, choices[j][z[j]]));
      my(a0 = lift(x), q0 = 4 * M);
      if (Mod(a0, M)^2 != u || (a0 - a) % 4 != 2 || gcd(a0 - a, q0) != 2, error("bad a0 ", w));
      my(l0 = lcm(2, znorder(Mod(a0, q0)))); cnt++;
      if (l0 % 4 != 0, all4 = 0, ); if (l0 % 4 == 2, some2 = 1));
    nroots += cnt;
    if (od, nodd++; nodd_some += some2, nnot++; nnotall4 += all4));
  print("   multipliers: ", nrows, "; admissible roots a0 examined: ", nroots, "; not of odd order: ", nnot,
        " (all roots with 4 | l0: ", nnotall4, "); odd order: ", nodd, " (some root with 4 !| l0: ", nodd_some, ")");
  ok("R4a every admissible a0 of every square-not-odd-order multiplier has 4 | l0", nnotall4 == nnot);
  ok("R4b control: every odd-order multiplier has an admissible a0 with l0 = 2 (mod 4)", nodd_some == nodd);
}

print("== summary: ", nok, " passed, ", nfail, " failed ==");
