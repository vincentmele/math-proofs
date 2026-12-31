\\ check_constr.gp: checks the witnesses written by construct.gp with the functions lamplus, lccompat, witcheck
\\ copied verbatim from census/census_check.gp (written before construct.gp, shares no code with it).
\\ Run: cat <(echo "INF=\"w.gp\";") check_constr.gp | gp -q
default(parisizemax, 4*10^9);
lamplus(g) = { my(f = factor(g)[,1], l = 1); for (i = 1, #f, l = lcm(l, f[i] + 1)); l; }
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
read(INF);
{
  my(ok = 0, sq = 0, od = 0, bad = List(), comp = 0);
  for (i = 1, #W,
    my(w = witcheck(W[i][1], W[i][2], W[i][3]));
    if (lccompat(W[i][1], W[i][2]) == 0, comp++);
    if (w[1], ok++; if (w[3], sq++); if (w[2], od++), listput(bad, W[i])));
  print("witnesses read: ", #W, " (in compatible classes: ", comp, "); valid: ", ok, "; square: ", sq, "; odd order: ", od);
  for (i = 1, min(#bad, 5), print("  not valid: ", bad[i][1..2]));
}
