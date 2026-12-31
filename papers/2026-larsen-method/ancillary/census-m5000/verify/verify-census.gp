\\ Independent check (PARI/GP) of the Go census and witness search.
\\ Shares no code with census/ or witness/. Recomputes from the definitions:
\\   Larsen's compatibility (arXiv:2504.09056v2, p. 5 and p. 48), the category of a class,
\\   the witness condition of Definition 9.8 of the paper by the Chinese remainder theorem and znorder,
\\   and Korselt's criterion for each Carmichael witness (factor()).
\\ Run: gp -q -s 2000000000 verify-census.gp < /dev/null   (expects the files named below in the cwd)

lam(n) = if(n <= 2, 1, my(c = znstar(n).cyc); if(#c == 0, 1, c[1]));

compat(m, r) =
{
  my(g = gcd(r, m), h);
  if (gcd(g, 2*eulerphi(g)) > 1, return(0));
  h = gcd(lam(g), m);
  if ((r - 1) % h != 0, return(0));
  if (m % 36 == 0 && r % 12 == 3 && ((r/g) % 12 == 5 || (r/g) % 12 == 7), return(0));
  1;
}

\\ witness: M odd squarefree, gcd(M, phi(M)) = 1, gcd(M, m) = gcd(r, m) = G, and
\\ t = M^-1 mod lambda(M), t = (r/G)(M/G)^-1 mod m/G consistent with odd order
witnessQ(m, r, M) =
{
  my(G, L, t1, t2, t, o);
  if (M % 2 == 0 || !issquarefree(M), return(0));
  if (gcd(M, eulerphi(M)) != 1, return(0));
  G = gcd(M, m);
  if (G != gcd(r, m), return(0));
  L = lam(M);
  t1 = Mod(lift(1/Mod(M, L)), L);
  if (m/G == 1, t2 = Mod(0, 1), t2 = Mod((r/G) * lift(1/Mod(M/G, m/G)), m/G));
  t = iferr(chinese(t1, t2), E, return(0));
  if (t.mod == 1, return(1));
  o = znorder(t);
  o % 2 == 1;
}

cat(m, r) =
{
  if (!compat(m, r), return("I"));
  if (gcd(r, m) == 1, return("A"));
  if (witnessQ(m, r, gcd(r, m)), return("B"));
  "C";
}

carmQ(n) =
{
  my(f);
  if (n < 3 || n % 2 == 0 || isprime(n) || !issquarefree(n), return(0));
  f = factor(n)[,1];
  for (i = 1, #f, if ((n - 1) % (f[i] - 1) != 0, return(0)));
  1;
}

\\ ---- 1. categories for every class mod m, 2 <= m <= MMAX, against the Go counts ----
if (type(MMAX) != "t_INT", MMAX = 1000);
cnt = readvec("counts.gpv");   \\ [m, I, A, B, C, hitI, hitA, hitB, hitC, Cmissing]
bad = 0; totals = vector(4);
{
for (k = 1, #cnt,
  my(m = cnt[k][1], c = vector(4));
  if (m > MMAX, next);
  for (r = 0, m - 1,
    my(x = cat(m, r));
    if (x == "I", c[1]++, if (x == "A", c[2]++, if (x == "B", c[3]++, c[4]++))));
  totals += c;
  if (c != cnt[k][2..5], bad++; print("category mismatch at m = ", m, ": gp ", c, " go ", cnt[k][2..5])));
}
print("1. categories, moduli 2..", MMAX, ": gp totals I,A,B,C = ", totals, "; moduli with a mismatch: ", bad);

\\ ---- 2. Carmichael witnesses of the category-C classes ----
W = readvec("witcarm.gpv");   \\ [m, r, n0] with n0 > 0
ok = 0; fail = 0;
{
for (k = 1, #W,
  my(m = W[k][1], r = W[k][2], n = W[k][3]);
  if (carmQ(n) && n % m == r && cat(m, r) == "C", ok++, fail++; if (fail <= 5, print("  witness fails: ", W[k]))));
}
print("2. Carmichael witnesses of category-C classes: ", #W, " checked, ", ok, " pass, ", fail, " fail");

\\ ---- 3. multiplier witnesses M = g P for the classes with no Carmichael number below 2^64 ----
V = readvec("witM.gpv");      \\ [m, r, M]
ok = 0; fail = 0; nprime = vector(5);
{
for (k = 1, #V,
  my(m = V[k][1], r = V[k][2], M = V[k][3]);
  if (witnessQ(m, r, M) && cat(m, r) == "C", ok++; nprime[min(5, omega(M/gcd(r, m)))]++,
     fail++; if (fail <= 5, print("  M-witness fails: ", V[k]))));
}
print("3. multiplier witnesses: ", #V, " checked, ", ok, " pass, ", fail, " fail; omega(P) = 1..5+: ", nprime);

\\ ---- 4. must-fail controls ----
\\ 4a. M = g itself must fail the witness test for every category-C class (else it would be B)
c4a = 0; { for (k = 1, #V, my(m = V[k][1], r = V[k][2]); if (witnessQ(m, r, gcd(r, m)), c4a++)); }
print("4a. M = g passes for ", c4a, " of ", #V, " category-C classes (must be 0)");
\\ 4b. corrupted multiplier witnesses: replace the largest prime p of P by the least prime p' > p
\\     with p' = p (mod 4m) (same class of M mod m); count how many still pass (should be few)
c4b = 0; n4b = 0;
{
for (k = 1, #V,
  my(m = V[k][1], r = V[k][2], M = V[k][3], g = gcd(r, m), P, p, q);
  P = M / g; p = vecmax(factor(P)[,1]); q = p + 4*m; while (!isprime(q), q += 4*m);
  n4b++; if (witnessQ(m, r, g * P / p * q), c4b++));
}
print("4b. corrupted multiplier witnesses (one prime moved within its class mod 4m): ", c4b, " of ", n4b, " still pass");
\\ 4c. corrupted Carmichael witnesses: n0 + 2m (same class) must fail Korselt
c4c = 0; { for (k = 1, #W, if (carmQ(W[k][3] + 2*W[k][1]), c4c++)); }
print("4c. corrupted Carmichael witnesses n0 + 2m: ", c4c, " of ", #W, " still Carmichael");
\\ 4d. the witness test itself: 15 is not good; 561 is; every Carmichael number below 10^6 passes as a
\\     witness of its own class mod 2^5*3*5
print("4d. witnessQ(1,0,15) = ", witnessQ(1, 0, 15), " (must be 0: 15 = 3 mod lambda(15) = 4, even order); witnessQ(1,0,561) = ", witnessQ(1, 0, 561), " (must be 1)");
c4d = 0; n4d = 0; forstep(n = 3, 10^6, 2, if (carmQ(n), n4d++; if (witnessQ(480, n % 480, n), c4d++)));
print("4d. Carmichael numbers below 10^6 that are witnesses of their class mod 480: ", c4d, " of ", n4d);
quit;
