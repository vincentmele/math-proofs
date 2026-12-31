\\ witfast.gp: the square test of wcheck.gp's wit(), computed prime by prime. Instead of factoring
\\ Q = lcm(lambda_a(M), m/g) as one number, it factors each p - a (p | M) and m/g separately, and tests t at each
\\ prime power of Q: a Kronecker symbol at odd primes, t = 1 mod 4 or mod 8 at 2. For witnesses whose Q is too large
\\ for issquare(Mod(t, Q)) in reasonable time. Same checks (W1)-(W3) as wit(); no code shared with construct.gp.
witfast(a, b, r, m, pl) =
{
  my(g = gcd(r, m), M = prod(i = 1, #pl, pl[i]), L, mg = m / g, t, F = Map(), ps, ok = 1);
  for(i = 1, #pl, if(!isprime(pl[i]) || pl[i] == 2, return([0, 0])));
  if(#Set(pl) != #pl || gcd(M, b) != 1 || gcd(M, m) != g, return([0, 0]));
  L = lamA(a, pl);
  if(gcd(M, L) != 1 || gcd(b, L) != 1 || inE(b * M), return([0, 0]));
  t = iferr(chinese(Mod(b, L) / Mod(M, L), Mod(r / g, mg) / Mod(M / g, mg)), E, return([0, 0]));
  t = lift(t);
  \\ the primes of Q, from the separate factorisations
  for(i = 1, #pl, my(f = factor(pl[i] - a)); for(j = 1, #f[, 1], mapput(F, f[j, 1], 1)));
  if(mg > 1, my(f = factor(mg)); for(j = 1, #f[, 1], mapput(F, f[j, 1], 1)));
  ps = vecsort(Mat(F)[, 1]~);
  for(i = 1, #ps, my(l = ps[i], e = valuation(lcm(L, mg), l));
    if(!isprime(l), return([0, 0]));
    if(l == 2,
      if(e >= 3 && t % 8 != 1, ok = 0);
      if(e == 2 && t % 4 != 1, ok = 0),
      if(kronecker(t, l) != 1, ok = 0)));
  [1, ok];
}
