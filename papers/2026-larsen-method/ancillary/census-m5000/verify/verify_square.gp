\\ Independent check (PARI/GP) of the census in square mode (census -square):
\\ category B = M = g is a square-witness (t a square modulo Q, tested with issquare on Mod(t, Q)).
\\ Reads compat() from verify-census.gp's definitions (repeated here so the file stands alone).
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
sqwitnessQ(m, r, M) =
{
  my(G, L, t1, t2, t);
  if (M % 2 == 0 || !issquarefree(M) || gcd(M, eulerphi(M)) != 1, return(0));
  G = gcd(M, m); if (G != gcd(r, m), return(0));
  L = lam(M);
  t1 = Mod(lift(1/Mod(M, L)), L);
  if (m/G == 1, t2 = Mod(0, 1), t2 = Mod((r/G) * lift(1/Mod(M/G, m/G)), m/G));
  t = iferr(chinese(t1, t2), E, return(0));
  if (t.mod == 1, return(1));
  issquare(t);
}
cat2(m, r) = if (!compat(m, r), "I", if (gcd(r, m) == 1, "A", if (sqwitnessQ(m, r, gcd(r, m)), "B", "C")));
cnt = readvec("counts-square.gpv"); bad = 0; totals = vector(4);
{
for (k = 1, #cnt,
  my(m = cnt[k][1], c = vector(4));
  for (r = 0, m - 1, my(x = cat2(m, r));
    if (x == "I", c[1]++, if (x == "A", c[2]++, if (x == "B", c[3]++, c[4]++))));
  totals += c;
  if (c != cnt[k][2..5], bad++; print("mismatch m = ", m, ": gp ", c, " go ", cnt[k][2..5])));
}
print("square mode, moduli 2..", cnt[#cnt][1], ": gp totals I,A,B,C = ", totals, "; moduli with a mismatch: ", bad);
\\ control: 15 is not a square-witness of 0 mod 1 (15 = 3 mod 4 = lambda(15): 3 is not a square mod 4);
\\ 3*5*7 is excluded (gcd(105, phi(105)) = 3); 561 is
print("controls: sq(1,0,15) = ", sqwitnessQ(1,0,15), " (0); sq(1,0,105) = ", sqwitnessQ(1,0,105), " (0); sq(1,0,561) = ", sqwitnessQ(1,0,561), " (1); sq(1,0,33) = ", sqwitnessQ(1,0,33), " (33 = 3 mod 10, 3 not a square mod 5: 0)");
quit;
