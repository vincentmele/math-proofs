\\ construct.gp: explicit run of the construction of Lemmas 9.21-9.23 of the paper, for every
\\ LC-compatible progression r mod m with m <= MMAX: the reduction primes p3, p4, the residues a1, a2, the first
\\ prime p1, the class c mod W, and the last prime p2, found here by search among p = c + jW (where the paper uses the
\\ half-dimensional sieve, Lemma 9.5). Output: witdata_constr.gp, W = [[r, m, [p3?, p4?, p1, p2]], ...], for the
\\ separate witness checker (census/census_check.gp, function witcheck), and a log.
\\ Mode NOR = 1 (control): skip Lemma 9.23; then classes with an obstruction at 3 or 4 must fail.
\\ Mode BADPAR = 1 (control): choose c1 with the wrong parity, chi_F((c+1)/2) = -1; then no p2 can exist.
\\ Run: gp -q construct.gp < /dev/null   (MMAX, NOR, BADPAR, JMAX set below or by the driver)

default(parisizemax, 4*10^9);
if (type(MMAX) == "t_POL", MMAX = 60);
if (type(NOR) == "t_POL", NOR = 0);
if (type(BADPAR) == "t_POL", BADPAR = 0);
if (type(JMAX) == "t_POL", JMAX = 200000);
if (type(OUTF) == "t_POL", OUTF = "witdata_constr.gp");

NORBAD = List();
lamp(g) = { my(f = factor(g)[,1], l = 1); for (i = 1, #f, l = lcm(l, f[i] + 1)); l; }
psicop(g) = { my(f = factor(g)[,1]); for (i = 1, #f, if (gcd(g, f[i] + 1) != 1, return(0))); 1; }
lccompat(r, m) = {
  my(g = gcd(r, m), f, h);
  if (g % 2 == 0 || !issquarefree(g), return(1));
  if (!psicop(g), return(1));
  h = gcd(lamp(g), m);
  if ((r + 1) % h != 0, return(2));
  if (g % 3 == 0 && m % 9 == 0 && r % 9 != 3, return(3));
  0;
}
\\ Larsen-type class: a mod q, q = lcm(m/g, lam(g')), a = (r/g)(g'/g)^{-1} mod m/g, a = -(g')^{-1} mod lam(g')
lcclass(r, m, g, gp) = {
  my(mg = m / g, l = lamp(gp), q = lcm(mg, l), A, B);
  A = if (mg == 1, Mod(0, 1), Mod(r / g, mg) / Mod(gp / g, mg));
  B = if (l == 1, Mod(0, 1), Mod(-1, l) / Mod(gp, l));
  [lift(chinese(A, B)), q];
}
\\ least prime p > lo satisfying the congruences in the list of Mods
prime_in(lo, cong) = {
  my(C = Mod(0, 1));
  for (i = 1, #cong, C = chinese(C, cong[i]));
  my(n = component(C, 1), a = lift(C), p);
  p = a + n * ((lo - a) \ n + 1);
  while (!isprime(p), p += n);
  p;
}

construct(r, m) = {
  my(g = gcd(r, m), ap, q, aq, qq, p3 = 1, p4 = 1, gp, Q, a1, a2, f, ell, e, pe, s, p1, cong, M1, LL, v, c, pieces, Wm, n, p2, jj = 0, ok, fl, P0 = []);
  my(mprimes = factor(m)[,1]);
  [ap, q] = lcclass(r, m, g, g);
  \\ Lemma 9.23
  if (!NOR,
    if (q % 3 == 0 && ap % 3 == 2,
      if (g % 3 == 0, error("F3 with 3 | g: ", [r, m]));
      cong = [Mod(5, 12)];
      for (i = 1, #mprimes, if (mprimes[i] >= 5, cong = concat(cong, [Mod(1, mprimes[i])])));
      p3 = prime_in(m + 1, cong);
      while (p3 % 9 == 8, p3 = prime_in(p3, cong));
      P0 = concat(P0, [p3]));
    [aq, qq] = lcclass(r, m, g, g * p3);
    if (qq % 4 == 0 && aq % 4 == 3,
      cong = [Mod(3, 8), Mod(1, 3)];
      for (i = 1, #mprimes, if (mprimes[i] >= 5, cong = concat(cong, [Mod(1, mprimes[i])])));
      if (p3 > 1, cong = concat(cong, [Mod(1, p3)]));
      p4 = prime_in(max(m, p3) + 1, cong);
      P0 = concat(P0, [p4])));
  gp = g * p3 * p4;
  if (!psicop(gp), error("psi fails for g' ", [r, m, gp]));
  [ap, q] = lcclass(r, m, g, gp);
  if (!NOR, if ((q % 3 == 0 && ap % 3 != 1) || (q % 4 == 0 && ap % 4 != 1), error("Lemma 9.23 failed ", [r, m])));
  \\ Lemma 9.21 (residues), k = 2
  Q = lcm(q, 4); f = factor(Q); a1 = Mod(0, 1); a2 = Mod(0, 1);
  for (i = 1, #f[,1],
    ell = f[i, 1]; e = f[i, 2]; pe = ell^e;
    if (ell == 2,
      a1 = chinese(a1, Mod(1, pe)); a2 = chinese(a2, Mod(if (q % 4 == 0, ap, 1), pe)),
    if (ell == 3,
      a1 = chinese(a1, Mod(1, pe)); a2 = chinese(a2, Mod(ap, pe)),
      s = 1; while (s % ell == 0 || (s + 1) % ell == 0 || (s + ap) % ell == 0, s++);
      a1 = chinese(a1, Mod(s, pe)); a2 = chinese(a2, Mod(ap, pe) / Mod(s, pe)))));
  a1 = lift(a1); a2 = lift(a2);
  if (!NOR,
    if ((a1 * a2 - ap) % q != 0 || a1 % 4 != 1 || a2 % 4 != 1, error("residues ", [r, m]));
    fl = factor(q)[,1];
    for (i = 1, #fl, if (fl[i] > 2 && ((a1 + 1) % fl[i] == 0 || (a2 + 1) % fl[i] == 0), error("residues -1 ", [r, m]))));
  \\ the first prime
  cong = [Mod(a1, Q)];
  if (q % 3 != 0, cong = concat(cong, [Mod(1, 3)]));
  fl = factor(gp)[,1];
  for (i = 1, #fl, if (fl[i] != 3 && q % fl[i] != 0, cong = concat(cong, [Mod(1, fl[i])])));
  p1 = prime_in(max(max(3, q), gp + 1), cong);
  M1 = (p1 + 1) / 2; LL = factor(M1)[,1];
  for (i = 1, #LL, if (LL[i] < 5 || gcd(LL[i], 6 * q * gp * p1) != 1, if (!NOR, error("L ", [r, m, LL[i]]))));
  \\ the class c mod W
  v = gp * p1;
  pieces = [Mod(a2, Q)];
  if (Q % 8 != 0, pieces = concat(pieces, [Mod(1, 8)]));
  if (Q % 3 != 0, pieces = concat(pieces, [Mod(1, 3)]));
  for (i = 1, #fl, if (fl[i] != 3 && Q % fl[i] != 0, pieces = concat(pieces, [Mod(1, fl[i])])));
  for (i = 1, #LL,
    s = 1; while (s % LL[i] == 0 || (s + 1) % LL[i] == 0 || kronecker(s, LL[i]) != kronecker(gp, LL[i]), s++);
    pieces = concat(pieces, [Mod(s, LL[i])]));
  ok = 0;
  for (c1 = 1, p1 - 2,
    my(C = Mod(0, 1));
    for (i = 1, #pieces, C = chinese(C, pieces[i]));
    C = chinese(C, Mod(c1, p1));
    c = lift(C); Wm = component(C, 1); if (c == 1, c += Wm);
    n = (c + 1) / 2;
    if (kronecker(v, n) == if (BADPAR, -1, 1), ok = 1; break));
  if (!ok, error("no c1 ", [r, m]));
  if (Wm != lcm([24, Q, v, prod(i = 1, #LL, LL[i])]), error("W ", [r, m]));
  if (gcd(c, Wm) != 1 || c % 4 != 1 || gcd((c + 1) / 2, Wm / 2) != 1, if (!NOR, error("hyp 5.1 ", [r, m]), listput(NORBAD, [r, m])));
  \\ the last prime, by search
  p2 = 0;
  for (j = 1, JMAX,
    my(p = c + j * Wm, fa, good);
    if (ispseudoprime(p),
      fa = factor((p + 1) / 2)[,1]; good = 1;
      for (i = 1, #fa, if (kronecker(v, fa[i]) != 1, good = 0; break));
      if (good, p2 = p; jj = j; break)));
  [P0, p1, p2, jj, #digits(Wm)];
}

{
  my(out = List(), fails = List(), cnt = 0, t0 = getwalltime());
  for (m = 2, MMAX, for (r = 0, m - 1,
    if (lccompat(r, m) == 0,
      cnt++;
      my(res = iferr(construct(r, m), E, [E]));
      if (#res == 1, listput(fails, [r, m, Str(res[1])]); if (NOR, listput(NORBAD, [r, m])),
        if (res[3] == 0, listput(fails, [r, m, "no p2 within JMAX"]),
          listput(out, [r, m, concat(res[1], [res[2], res[3]])]))))));
  print("MMAX=", MMAX, " NOR=", NOR, " BADPAR=", BADPAR, ": compatible classes ", cnt, ", constructed ", #out,
        ", failed ", #fails, ", wall ", (getwalltime() - t0) \ 1000, " s");
  for (i = 1, min(#fails, 8), print("  fail: ", fails[i]));
  if (NOR,
    my(ob = List(), S1, S2);
    for (m = 2, MMAX, for (r = 0, m - 1, if (lccompat(r, m) == 0,
      my(g = gcd(r, m), aq, qq); [aq, qq] = lcclass(r, m, g, g);
      if ((qq % 3 == 0 && aq % 3 == 2) || (qq % 4 == 0 && aq % 4 == 3), listput(ob, [r, m])))));
    S1 = Set(Vec(ob)); S2 = Set(Vec(NORBAD));
    print("control NOR: classes with an obstruction at 3 or 4: ", #S1, "; classes where, without Lemma 9.23, the class c",
          " violates the hypotheses of Lemma 9.5 or does not exist: ", #S2, "; equal sets: ", S1 == S2));
  write1(OUTF, "W = "); write(OUTF, Vec(out)); write(OUTF, ";");
}
