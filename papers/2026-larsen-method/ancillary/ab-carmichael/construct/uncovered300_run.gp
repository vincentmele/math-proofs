U=[[1,3,57,280],[1,3,137,280],[1,3,177,280],[1,-9,37,280],[1,-9,53,280],[1,-9,93,280],[1,-9,197,280],[1,-9,253,280],[1,-9,277,280],[1,15,137,280],[1,15,177,280],[1,15,193,280],[1,15,233,280],[1,27,113,280],[1,27,193,280],[1,27,233,280]];
PAIRS=[];MMAX=0;OUTF="uncov.gp";
\\ construct.gp: the route of Section 9.7 of the paper run literally. For a pair (a,b) and a compatible r mod m:
\\   (R)  the reduction: auxiliary primes P0 (Lemma 9.29), so that the class A mod q of r mod m with g' = g P0
\\        contains integers = 1 (mod 12) (a = -1), or = +-1 (mod 12) (a = 1);
\\   (S1) residues a_1..a_k mod Q = lcm(q,4) (Lemmas 9.4 and 9.21; k = 2, or k in {2,3} for a = 1);
\\   (S2) first primes p_1..p_{k-1} (Dirichlet), the field Q(sqrt v), v = core(a b g' p_1...p_{k-1}), the class c mod W
\\        (conditions (c1)-(c5)) with chi_F((c-a)/2) = 1;
\\   (S3) the last prime: the first p = c + jW (j >= 1) with every prime factor l of (p-a)/2 split, kronecker(v,l) = 1
\\        (a search, in place of Lemma 9.5).
\\ Output: the witness M = g P0 p_1 ... p_k as the list of its primes; checked separately by wcheck.gp.
\\ Usage: set PAIRS = [[a,b],...], MMAX, OUTF, then read this file.  gp -q run.gp < /dev/null
\\ Controls: NOR = 1 skips (R) and records the classes where (S1)-(S2) then have no solution; BADPAR = 1 takes the
\\ class c with chi_F((c-a)/2) = -1 and records whether a last prime is found within JMAX steps.

default(parisize, "200M");
if(type(NOR) == "t_POL", NOR = 0);
if(type(BADPAR) == "t_POL", BADPAR = 0);
if(type(JMAX) == "t_POL", JMAX = 200000);

lam1(a, pl) = if(#pl == 0, 2, lcm(vector(#pl, i, pl[i] - a)));
oddprimes(n) = my(f = factor(abs(n))[, 1]~); select(x -> x > 2, f);

\\ the class A mod q of the progression with g' = g*P0 (P0 = product of the list p0)
\\ A = (r/g) P0^{-1} mod m/g,  A g' = b mod lambda(g'); returns [A, q] or 0 if inconsistent
cls(a, b, rg, mg, gpl, p0) =
{
  my(all = concat(gpl, p0), G = prod(i = 1, #all, all[i]), P0 = prod(i = 1, #p0, p0[i]), L = lam1(a, all), x);
  x = iferr(chinese(Mod(rg, mg) / Mod(P0, mg), Mod(b, L) / Mod(G, L)), E, return(0));
  [lift(x), x.mod];
}

\\ least prime p > lo with p = res mod md
primeinclass(res, md, lo) =
{
  my(p = res % md + md * ((lo - res % md) \ md + 1));
  while(!isprime(p), p += md);
  p;
}

\\ conditions as a list of [residue, modulus] -> a CRT class
crt(cl) = my(x = Mod(0, 1)); for(i = 1, #cl, x = chinese(x, Mod(cl[i][1], cl[i][2]))); x;

construct(a, b, r, m) =
{
  my(g = gcd(r, m), rg, mg, gpl, p0 = [], A, q, Q, k, ai, pl, cl, x, Ms, LL, v, W, c, n, ok, p, j, Mk, f, smallb,
     N4, N3, mb, big, ell, res);
  rg = r / g; mg = m / g;
  gpl = if(g == 1, [], factor(g)[, 1]~);
  res = cls(a, b, rg, mg, gpl, []);
  if(res == 0, return(["NOCLASS"]));
  A = res[1]; q = res[2];
  mb = oddprimes(m * b);                       \\ odd primes of m b
  big = max(m, abs(b)) + 2;
  N4 = (m % 4 == 0) && ((r - b) % 4 != 0);
  N3 = (b % 3 == 0) || ((m % 3 == 0) && ((r - b) % 3 != 0));
  \\ ---- (R) the reduction ----
  if(!NOR,
    if(a == -1,
      if(q % 3 == 0 && A % 3 == 2,
        cl = [[5, 12]]; for(i = 1, #mb, if(mb[i] >= 5, cl = concat(cl, [[1, mb[i]]])));
        x = crt(cl);
        p = lift(x); while(p <= big || !isprime(p) || p % 9 == 8, p += x.mod);
        p0 = concat(p0, [p]);
        res = cls(a, b, rg, mg, gpl, p0); if(res == 0, return(["RFAIL3"])); A = res[1]; q = res[2]);
      if(q % 4 == 0 && A % 4 == 3,
        cl = [[3, 8], [1, 3]]; for(i = 1, #mb, if(mb[i] >= 5, cl = concat(cl, [[1, mb[i]]])));
        for(i = 1, #p0, cl = concat(cl, [[1, p0[i]]]));
        x = crt(cl);
        p = lift(x); while(p <= big || !isprime(p), p += x.mod);
        p0 = concat(p0, [p]);
        res = cls(a, b, rg, mg, gpl, p0); if(res == 0, return(["RFAIL4"])); A = res[1]; q = res[2]);
      if((q % 3 == 0 && A % 3 != 1) || (q % 4 == 0 && A % 4 != 1), return(["RFAILEND"])),
    \\ a = 1
      if(q % 12 == 0 && A % 12 != 1 && A % 12 != 11,
        if(!N4,
          cl = [[5, 24]],
          if(!N3, cl = [[7, 12]], return(["RFAILC3"])));
        for(i = 1, #mb, if(mb[i] >= 5, cl = concat(cl, [[2, mb[i]]])));
        x = crt(cl);
        p = lift(x); while(p <= big || !isprime(p) || (cl[1][2] == 12 && p % 9 == 1), p += x.mod);
        p0 = concat(p0, [p]);
        res = cls(a, b, rg, mg, gpl, p0); if(res == 0, return(["RFAIL1"])); A = res[1]; q = res[2];
        if(q % 12 == 0 && A % 12 != 1 && A % 12 != 11, return(["RFAILEND"])))));
  \\ ---- (S1) residues ----
  Q = lcm(q, 4);
  if(a == -1, k = 2,
    my(s3 = -1, s4 = -1);
    if(q % 3 == 0, s3 = (A % 3 != 1));
    if(q % 4 == 0, s4 = (A % 4 != 1));
    if(s3 >= 0 && s4 >= 0 && s3 != s4, return(["NOK"]));
    k = if(max(s3, s4) == 1, 3, 2));
  my(oq = oddprimes(q), tries = 0, ak);
  while(1,
    tries++; if(tries > 20000, return(["NORES"]));
    ai = vector(k - 1, i, random(Q));
    ok = 1;
    for(i = 1, k - 1,
      if(gcd(ai[i], Q) != 1 || (ai[i] - a - 2) % 4 != 0, ok = 0; break);
      for(s = 1, #oq, if((ai[i] - a) % oq[s] == 0, ok = 0; break)); if(!ok, break));
    if(!ok, next);
    ak = iferr(chinese(Mod(A, q) / Mod(prod(i = 1, k - 1, ai[i]), q), Mod(a + 2, 4)), E, next);
    ak = lift(ak);
    for(s = 1, #oq, if((ak - a) % oq[s] == 0, ok = 0; break));
    if(ok, break));
  ai = concat(ai, [ak]);
  \\ ---- (S2) first primes ----
  my(G = prod(i = 1, #gpl, gpl[i]) * prod(i = 1, #p0, p0[i]), gall = concat(gpl, p0), extra = []);
  \\ odd primes l of G b with l not dividing 3q
  for(i = 1, #gall, if(gall[i] != 3 && q % gall[i] != 0, extra = concat(extra, [gall[i]])));
  smallb = oddprimes(b);
  for(i = 1, #smallb, if(smallb[i] != 3 && q % smallb[i] != 0 && !setsearch(Set(extra), smallb[i]), extra = concat(extra, [smallb[i]])));
  pl = [];
  for(i = 1, k - 1,
    cl = [[ai[i], Q]];
    if(q % 3 != 0, cl = concat(cl, [[-a, 3]]));
    for(s = 1, #extra, cl = concat(cl, [[-a, extra[s]]]));
    for(s = 1, #pl, cl = concat(cl, [[-a, pl[s]]]));
    x = crt(cl);
    p = primeinclass(lift(x), x.mod, max(max(3, q), max(G, max(abs(b), if(#pl, pl[#pl], 0)))));
    pl = concat(pl, [p]));
  Ms = vector(k - 1, i, (pl[i] - a) / 2);
  for(i = 1, k - 1,
    if(Ms[i] % 2 == 0 || gcd(Ms[i], 3 * q * G * b * prod(s = 1, #pl, pl[s])) != 1, return(["MFAIL"])));
  LL = [];
  for(i = 1, k - 1, if(Ms[i] > 1, LL = setunion(LL, Set(factor(Ms[i])[, 1]~))));
  v = core(a * b * G * prod(i = 1, k - 1, pl[i]));
  W = lcm([24, Q, abs(v), prod(i = 1, #LL, LL[i]), prod(i = 1, #smallb, smallb[i]), prod(i = 1, #pl, pl[i])]);
  \\ conditions on c, except at p_1
  cl = [[ai[k], Q]];
  if(Q % 8 != 0, cl = concat(cl, [[a + 2, 8]]));
  if(q % 3 != 0, cl = concat(cl, [[-a, 3]]));
  for(s = 1, #extra, cl = concat(cl, [[-a, extra[s]]]));
  for(s = 2, #pl, cl = concat(cl, [[-a, pl[s]]]));
  for(s = 1, #LL,
    ell = LL[s]; my(found = 0);
    for(cc = 1, ell - 1,
      if((cc - a) % ell == 0, next);
      if(kronecker(b * G * prod(i = 1, k - 1, pl[i]) * cc, ell) == 1, cl = concat(cl, [[cc, ell]]); found = 1; break));
    if(!found, return(["C4FAIL"])));
  x = crt(cl);
  \\ (c5): c_1 mod p_1 for the parity
  my(p1 = pl[1], got = 0, want = if(BADPAR, -1, 1));
  for(c1 = 1, p1 - 1,
    if((c1 - a) % p1 == 0, next);
    c = chinese(x, Mod(c1, p1));
    if(c.mod != W, return(["WMOD"]));
    n = (lift(c) - a) / 2;
    if(kronecker(v, n) == want, got = 1; break));
  if(!got, return(["NOPARITY"]));
  c = lift(c);
  \\ hypotheses of Lemma 9.5 (sigma = a)
  if(gcd(c, W) != 1 || (c - a - 2) % 4 != 0 || gcd((c - a) / 2, W / 2) != 1 || W % (8 * abs(v)) != 0,
    return(["HYPFAIL"]));
  \\ ---- (S3) the last prime: search ----
  for(j = 1, JMAX,
    p = c + j * W;
    if(!ispseudoprime(p), next);
    Mk = (p - a) / 2;
    f = factor(Mk, 10^5);
    ok = 1;
    for(s = 1, #f[, 1],
      my(l = f[s, 1]);
      if(l < 10^10 || ispseudoprime(l),
        if(kronecker(v, l) != 1, ok = 0; break),
        \\ a composite cofactor: factor it if it has at most 30 digits, otherwise skip this candidate (no
        \\ effect on correctness: only verified candidates are accepted)
        if(l > 10^30, ok = 0; break);
        my(ff = factor(l)[, 1]);
        for(u = 1, #ff, if(kronecker(v, ff[u]) != 1, ok = 0; break)); if(!ok, break)));
    if(ok,
      if(!isprime(p), next);
      return(["OK", concat(concat(gpl, p0), concat(pl, [p])), k, #p0, j])));
  ["NOLAST", j];
}

run() =
{
  my(fh, cnt = Map(), res, tag, nok = 0, tot = 0, t0 = getwalltime());
  for(ip = 1, #PAIRS,
    my(a = PAIRS[ip][1], b = PAIRS[ip][2]);
    for(m = 1, MMAX, for(r = 0, m - 1,
      if(compatN(a, b, r, m) != 0, next);
      tot++;
      res = construct(a, b, r, m);
      tag = res[1];
      if(mapisdefined(cnt, tag), mapput(cnt, tag, mapget(cnt, tag) + 1), mapput(cnt, tag, 1));
      if(tag == "OK", nok++; write(OUTF, [a, b, r, m, res[2], res[3], res[4], res[5]]),
        write(OUTF, [a, b, r, m, tag])))));
  print("classes ", tot, ", OK ", nok, ", tags ", Mat(cnt), ", wall ", (getwalltime() - t0) / 1000., " s");
}

\\ the compatibility of Definition 1.16 in its explicit form (written again here; wcheck.gp has the monoid form)
compatN(a, b, r, m) =
{
  my(g = gcd(r, m), pl, L, N4, N3, rg = 0, mg);
  if(g % 2 == 0 || !issquarefree(g) || gcd(g, b) != 1, return(1));
  pl = if(g == 1, [], factor(g)[, 1]~);
  L = lam1(a, pl);
  if(gcd(g * b, L) != 1, return(1));
  if((r - b) % gcd(L, m) != 0, return(2));
  N4 = (m % 4 == 0) && ((r - b) % 4 != 0);
  N3 = (b % 3 == 0) || ((m % 3 == 0) && ((r - b) % 3 != 0));
  mg = m / g; rg = r / g;
  if(a == -1,
    if(N4 && rg % 4 != 1, return(3));
    if(N3 && mg % 3 == 0 && rg % 3 != 1, return(3)),
    if(N4 && N3 && mg % 3 == 0 && rg % 12 != 1 && rg % 12 != 11, return(3)));
  0;
}
read("../compat/wcheck.gp");
{ my(nok = 0);
  for(i = 1, #U, my(u = U[i], res = construct(u[1], u[2], u[3], u[4]), w);
    if(res[1] != "OK", print("FAIL ", u, " ", res); next);
    w = wit(u[1], u[2], u[3], u[4], res[2]);
    print(u, " -> primes ", res[2], " k=", res[3], " #P0=", res[4], " j=", res[5], "  check ", w);
    if(w[1] && w[2], nok++));
  print("uncovered census classes: ", #U, ", constructed and verified: ", nok); }
