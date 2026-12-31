\\ sec96.gp: independent checks of Section 9.6 of the paper in PARI/GP. Shares no code with lucas-carmichael/.
\\ E1  examples and numerical claims on Lucas-Carmichael numbers (among them those of Section 1.3 of the paper);
\\ E2  the witnesses of construct.gp (file INF, W = [[r, m, [primes]], ...]) re-checked from Def. 9.18 with this file's
\\     own code: squareness of t by Kronecker symbols at each odd prime of Q and by t mod 8 / mod 4 at 2 (no znorder,
\\     no issquare), and the coprimality conditions prime by prime. Control: the same check with t replaced by a
\\     non-residue modulo one odd prime of Q must reject.
\\ Run: gp -q sec96.gp < /dev/null   (INF set below or by the driver; INF = 0 skips E2)

default(parisizemax, 2*10^9);
if (type(INF) == "t_POL", INF = 0);

lp(v) = { my(l = 1); for (i = 1, #v, l = lcm(l, v[i] + 1)); l; }   \\ lam+ of a list of primes
gprimes(g) = if (g == 1, [], factor(g)[,1]~);
\\ own compatibility: 0 or the first failing condition
lccmp(r, m) = {
  my(g = gcd(r, m), ps, h);
  if (g % 2 == 0 || !issquarefree(g), return(1));
  ps = gprimes(g);
  for (i = 1, #ps, for (j = 1, #ps, if ((ps[i] + 1) % ps[j] == 0, return(1))));
  h = gcd(lp(ps), m);
  if ((r + 1) % h, return(2));
  if (g % 3 == 0 && m % 9 == 0 && r % 9 != 3, return(3));
  0;
}
\\ Carmichael compatibility (Larsen p. 5)
carcmp(r, m) = {
  my(g = gcd(r, m), ps, h, l = 1);
  if (g % 2 == 0 || !issquarefree(g), return(1));
  ps = gprimes(g);
  for (i = 1, #ps, for (j = 1, #ps, if ((ps[i] - 1) % ps[j] == 0, return(1))));
  for (i = 1, #ps, l = lcm(l, ps[i] - 1));
  h = gcd(l, m);
  if ((r - 1) % h, return(2));
  if (m % 36 == 0 && r % 12 == 3 && ((r / g) % 12 == 5 || (r / g) % 12 == 7), return(3));
  0;
}
isLC(n) = {
  my(f = factor(n));
  if (n < 2 || isprime(n) || !issquarefree(n), return(0));
  for (i = 1, #f[,1], if ((n + 1) % (f[i,1] + 1), return(0)));
  1;
}
isCar(n) = {
  my(f = factor(n));
  if (n < 2 || isprime(n) || !issquarefree(n), return(0));
  for (i = 1, #f[,1], if ((n - 1) % (f[i,1] - 1), return(0)));
  1;
}

nfail = 0; ok(c, s) = if (!c, nfail++; print("FAIL ", s), print("ok   ", s));

\\ ---------- E1 ----------
ok(isCar(1105) && 1105 % 15 == 10, "1105 is a Carmichael number in 10 mod 15");
ok(lccmp(10, 15) == 2 && carcmp(10, 15) == 0, "10 mod 15: Carmichael compatible, LC: fails C2 (h = 3, r+1 = 11)");
ok(isLC(399) && 399 % 21 == 0, "399 = 3*7*19 is an LC number in 0 mod 21");
ok(lccmp(0, 21) == 0 && carcmp(0, 21) == 1, "0 mod 21: LC compatible, Carmichael incompatible by (g, 2phi(g)) = 3");
ok(lccmp(6, 9) == 3, "6 mod 9 fails only C3");
ok(lccmp(0, 15) == 1 && carcmp(0, 15) == 0, "0 mod 15: Carmichael compatible, fails C1 (3 | 5+1)");
ok(isLC(14658349) && factor(14658349)[,1]~ == [97, 349, 433] && 14658349 % 12 == 1, "14658349 = 97*349*433, LC, = 1 mod 12");
ok(isLC(395032609) && factor(395032609)[,1]~ == [37, 1861, 5737] && 395032609 % 12 == 1, "395032609 = 37*1861*5737, LC, = 1 mod 12");
{
  my(l = lp([5, 7]), t = lift(Mod(-1, l) / Mod(35, l)));
  ok(l == 24 && t == 13 && !issquare(Mod(t, 8)), "d = 35: lam+ = 24, t = -35^{-1} = 13 mod 24, not a square mod 8");
}
\\ C3 claim: an LC number divisible by 3 has every other prime = 1 mod 3, hence n = 3 mod 9 and n = 3 mod 4
{
  my(c = 0, bad = 0);
  forstep (n = 3, 10^7, 6, if (isLC(n), c++; my(f = factor(n)[,1]);
    for (i = 1, #f, if (f[i] != 3 && f[i] % 3 != 1, bad++)); if (n % 9 != 3 || n % 4 != 3, bad++)));
  ok(bad == 0 && c > 0, Str("LC numbers <= 10^7 divisible by 3: ", c, "; violations of the C3 argument: ", bad));
}
\\ the first terms
{
  my(v = List());
  forstep (n = 3, 91000, 2, if (isLC(n), listput(v, n)));
  ok(Vec(v)[1..10] == [399, 935, 2015, 2915, 4991, 5719, 7055, 8855, 12719, 18095],
     Str("first LC numbers by brute force: ", Vec(v)[1..10]));
}

\\ ---------- E2 ----------
wit(r, m, P, ctl) = {
  my(g = gcd(r, m), gp = gprimes(g), all = concat(gp, P), M = g * prod(i = 1, #P, P[i]), lam, mg, Q, t, fa, e2);
  for (i = 1, #P, if (!isprime(P[i]) || m % P[i] == 0, return(0)));
  if (M % 2 == 0 || M == 1 || M == 3 || #Set(all) != #all, return(0));
  for (i = 1, #all, for (j = 1, #all, if ((all[i] + 1) % all[j] == 0, return(0))));
  if (gcd(M, m) != g, return(0));
  lam = lp(all); mg = m / g; Q = lcm(lam, mg);
  \\ solve t*M = -1 (lam), t*(M/g) = r/g (mg)
  my(A = Mod(-1, lam) / Mod(M, lam), B = if (mg == 1, Mod(0, 1), Mod(r / g, mg) / Mod(M / g, mg)));
  if ((lift(A) - lift(B)) % gcd(lam, mg), return(0));
  t = lift(chinese(A, B));
  if (gcd(t, Q) != 1, return(0));
  \\ the odd primes of Q: those of m/g and of the p+1, p | M
  my(S = Set());
  if (mg > 1, S = setunion(S, Set(factor(mg)[,1]~)));
  for (i = 1, #all, S = setunion(S, Set(factor(all[i] + 1)[,1]~)));
  my(nq = 0, first = 1);
  for (i = 1, #S, my(l = S[i]); if (l > 2 && Q % l == 0,
    my(k = kronecker(t, l));
    if (ctl && first, first = 0; my(u = 2); while (kronecker(u, l) != -1, u++); k = kronecker(t * u, l));
    if (k != 1, return(0))));
  e2 = valuation(Q, 2);
  if (e2 >= 3 && t % 8 != 1, return(0));
  if (e2 == 2 && t % 4 != 1, return(0));
  1;
}
E2() = {
  my(good = 0, cbad = 0, comp = 0, T0 = getwalltime());
  for (i = 1, #W, my(w = W[i]);
    if (lccmp(w[1], w[2]) == 0, comp++);
    if (wit(w[1], w[2], w[3], 0), good++);
    if (!wit(w[1], w[2], w[3], 1), cbad++));
  ok(good == #W && comp == #W, Str("E2: witnesses read ", #W, " (in LC-compatible classes ", comp, "); square witnesses by Def. 9.18: ", good));
  ok(cbad == #W, Str("E2 control (must reject all): t times a non-residue at one odd prime of Q: rejected ", cbad, " of ", #W));
  print("E2 wall ", (getwalltime() - T0) \ 1000, " s");
}
if (INF != 0, read(INF); E2());
print(if (nfail, Str(nfail, " FAILED"), "all passed"));
