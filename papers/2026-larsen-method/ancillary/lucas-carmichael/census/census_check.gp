\\ census_check.gp: independent PARI/GP check of the Go census. Shares no code with census/main.go.
\\ Input (written by awk from the Go outputs, data only):
\\   lcdata.gp   : lc = [n1, n2, ...]   the Lucas–Carmichael numbers <= 10^11 (lc1e11.txt, checked by lcverify)
\\   witdata.gp  : W = [[r, m, [p1,...]], ...]   the witnesses claimed by census (r mod m, extra primes P)
\\ It recomputes, for 2 <= m <= MMAX, the class of every r mod m (C1/C2/C3 incompatible, reduced, contains a listed
\\ number, other) from the definitions, checks that no listed number lies in an incompatible class, and re-checks
\\ every claimed witness from the definition (odd order of t in (Z/QZ)^*, square, and the conditions on M).
\\ Run: gp -q census_check.gp < /dev/null

default(parisizemax, 2*10^9);
read("lcdata.gp");
read("witdata.gp");
MMAX = 1000;

lamplus(g) = { my(f = factor(g)[,1], l = 1); for (i = 1, #f, l = lcm(l, f[i] + 1)); l; }

\\ 0 compatible; 1, 2, 3: the first condition that fails
lccompat(r, m) = {
  my(g = gcd(r, m), f, h);
  if (g % 2 == 0 || !issquarefree(g), return(1));
  f = factor(g)[,1];
  for (i = 1, #f, if (gcd(g, f[i] + 1) != 1, return(1)));
  h = gcd(lamplus(g), m);
  if ((r + 1) % h != 0, return(2));
  if (g % 3 == 0 && m % 9 == 0 && r % 9 != 3, return(3));
  0;
}

\\ returns [ok, isodd, issq]
witcheck(r, m, P) = {
  my(g = gcd(r, m), M = g * prod(i = 1, #P, P[i]), f, lam, mg, Q, t1, t2, d, t, o);
  if (M % 2 == 0 || M == 1 || M == 3 || !issquarefree(M), return([0, 0, 0]));
  for (i = 1, #P, if (m % P[i] == 0 || !isprime(P[i]), return([0, 0, 0])));
  f = factor(M)[,1];
  for (i = 1, #f, if (gcd(M, f[i] + 1) != 1, return([0, 0, 0])));
  if (gcd(M, m) != g, return([0, 0, 0]));
  lam = lamplus(M); mg = m / g; Q = lcm(lam, mg);
  t1 = lift(Mod(-1, lam) / Mod(M, lam));
  t2 = if (mg == 1, 0, lift(Mod(r / g, mg) / Mod(M / g, mg)));
  d = gcd(lam, mg);
  if ((t1 - t2) % d != 0, return([0, 0, 0]));
  t = lift(chinese(Mod(t1, lam), Mod(t2, mg)));
  if (gcd(t, Q) != 1, return([0, 0, 0]));
  o = znorder(Mod(t, Q));
  [1, o % 2, issquare(Mod(t, Q))];
}

{
  my(cnt = vector(7), bad = 0, has, c, g, nec = 0, wbad = 0, wodd = 0, wsq = 0, need = Map(), key);
  \\ necessity: every listed number in a compatible class for every m <= MMAX
  for (m = 2, MMAX, for (i = 1, #lc, if (lccompat(lc[i] % m, m) != 0, nec++)));
  print("necessity: pairs (n, m) with n mod m incompatible, m <= ", MMAX, ": ", nec);
  for (m = 2, MMAX,
    has = Set(vector(#lc, i, lc[i] % m));
    for (r = 0, m - 1,
      c = lccompat(r, m); g = gcd(r, m);
      if (c,
        cnt[c]++; if (setsearch(has, r), bad++),
        if (g == 1, cnt[4]++,
          if (setsearch(has, r), cnt[5]++, cnt[6]++; mapput(need, [r, m], 1))))));
  print("classes 2<=m<=", MMAX, ": C1 ", cnt[1], ", C2 ", cnt[2], ", C3 ", cnt[3], ", reduced ", cnt[4],
        ", contains listed LC ", cnt[5], ", other compatible (need a witness) ", cnt[6]);
  print("incompatible classes containing a listed number: ", bad);
  for (i = 1, #W,
    my(w = witcheck(W[i][1], W[i][2], W[i][3]));
    if (!w[1], wbad++; if (wbad <= 5, print("BAD witness ", W[i])), if (w[2], wodd++); if (w[3], wsq++));
    if (mapisdefined(need, [W[i][1], W[i][2]]), mapdelete(need, [W[i][1], W[i][2]])));
  print("witnesses claimed: ", #W, "; invalid: ", wbad, "; odd order: ", wodd, "; square: ", wsq);
  print("classes needing a witness and not covered by a claimed one: ", #need);
}
\\ control that must fail: every claimed witness P, transplanted to an incompatible class r' mod m (C2 or C3
\\ failing) of the same modulus, must be rejected (no witness can exist there, by the necessity proof); and the
\\ checker must accept nothing for r' = r + 1 more often than chance would allow (reported, not required)
{
  my(rej = 0, tot = 0, sh = 0, shtot = 0);
  for (i = 1, #W,
    my(P = W[i][3], r = W[i][1], m = W[i][2], w, rr = -1);
    for (s = 0, m - 1, my(c = lccompat(s, m)); if (c == 2 || c == 3, rr = s; break));
    if (rr >= 0, tot++; w = witcheck(rr, m, P); if (!w[1] || !w[3], rej++));
    if (lccompat((r + 1) % m, m) == 0 && gcd(r + 1, m) > 1, shtot++; w = witcheck((r + 1) % m, m, P); if (w[1] && w[2], sh++)));
  print("control (must fail): witnesses transplanted to an incompatible class of the same modulus, rejected: ", rej, " of ", tot);
  print("informative: witnesses shifted to r+1 (compatible, non-reduced) still odd-order witnesses: ", sh, " of ", shtot);
}
