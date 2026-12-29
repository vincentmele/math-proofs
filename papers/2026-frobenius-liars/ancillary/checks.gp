\\ Numerical checks of every number stated in the paper
\\ "Odd composites without quadratic Frobenius liars of Jacobi symbol -1".
\\ Run: gp -q checks.gp < /dev/null > checks.log      (PARI/GP 2.19.1, about 1-2 minutes, one thread)
\\ Written from the definitions in the manuscript; it does not read the two census programs.
\\ Groups A-D and F-J each have at least one control that must FAIL (a false variant of a true statement), or a
\\ positive control that the search must find; group E (the four numbers of Remark 2.6) has none of its own.
\\ Statement numbers are those of the paper, version of 26 December 2026 (Lemma 2.3, Theorem 2.4, Corollary 2.5, Remark 2.6,
\\ Theorem 1.3, Lemma 5.1, Lemma 6.1, Section 8.2).
\\ What this does not check: any step of the proof of Theorem 1.3(ii) beyond their numerical
\\ inputs, any "for large x", the quoted theorems of Halberstam-Richert and
\\ Iwaniec-Kowalski, and the census rows above 10^7 (those are compared with the tables of the two census
\\ programs only for internal consistency, group H).

default(realprecision, 50);
default(parisize, 2*10^8);
npass = 0; nfail = 0; ncontrol = 0; ncontrolbad = 0;
ok(name, cond) = if(cond, npass++; print("PASS    ", name), nfail++; print("FAIL    ", name));
ctl(name, cond) = ncontrol++; if(cond, ncontrolbad++; print("CONTROL HELD (defect) ", name), print("control fails as required: ", name));

oddpart(m) = m >> valuation(m, 2);

\\ ---------------------------------------------------------------------------------------------
\\ FS Theorem 16, evaluated exactly from the factorisation fa of the odd composite n.
\\ u_p = (gcd(n^2-1,p-1) - gcd(n-1,p-1))/2 (FS Lemma 14), v_p = (gcd(p^2-1,n^2-1,n-p) - gcd(n-1,p-1))/2 (Lemma 15).
fs16(n, fa) =
{
  my(pa = 1, pe = 1, po = 1, p, r, a, u, v);
  for (i = 1, #fa~, p = fa[i,1]; r = fa[i,2];
    a = gcd(n-1, p-1);
    u = (gcd(n^2-1, p-1) - a) / 2;
    v = (gcd(gcd(p^2-1, n^2-1), n-p) - a) / 2;
    pa *= (u + v);
    if (r % 2 == 0, pe *= (u + v), po *= (u - v)));
  (pa - pe * po) / 2;
}

\\ Lemma 2.3 (local factors): booleans u_p > 0, v_p > 0 from v_2 and odd parts.  sh = +1 is the lemma;
\\ sh = -1 is a control (n - 1 in place of n + 1).
locu(n, p, s, sh) = (valuation(p-1, 2) > s) || (oddpart(gcd(n+sh, p-1)) > 1);
locv(n, p, s, sh) = (valuation(p-1, 2) == s) || (oddpart(gcd(n+sh, p+1)) > 1);

\\ Theorem 2.4 (criterion).  mode 0: the theorem; mode 1: clause (b) dropped (control);
\\ mode 2: n - 1 in place of n + 1 (control); mode 3: "every p has v_p > 0" (the earlier reading, control).
crit(n, fa, mode) =
{
  my(s = valuation(n-1, 2), sh = if(mode == 2, -1, 1), free = 0, inodd = 0, p, r, U, W);
  for (i = 1, #fa~, p = fa[i,1]; r = fa[i,2];
    U = locu(n, p, s, sh); W = locv(n, p, s, sh);
    if (mode == 3, if (!W, return(0)); next);
    if (!U && !W, return(0));
    if (r % 2, if (U && W, free = 1); if (W, inodd++)));
  if (mode == 3, return(1));
  if (mode == 1, return(1));
  free || (inodd % 2 == 1);
}

\\ clause (a) alone
clauseA(n, fa) =
{
  my(s = valuation(n-1, 2), p);
  for (i = 1, #fa~, p = fa[i,1]; if (!locu(n, p, s, 1) && !locv(n, p, s, 1), return(0)));
  1;
}

print("== A. Lemma 2.3 against the gcds, Theorem 2.4 against FS Theorem 16 (paper Thm 2.1), all odd composite n <= 10^6 ==");
{
  my(lemBad = 0, pairs = 0, critBad = 0, negodd = 0, c1 = 0, c2 = 0, c3 = 0, cnt = 0, n, fa, L, s, p, a, u, v);
  forfactored(N = 9, 10^6,
    n = N[1]; if (n % 2 == 0, next); fa = N[2]; if (#fa~ == 1 && fa[1,2] == 1, next);
    cnt++;
    s = valuation(n-1, 2);
    for (i = 1, #fa~, p = fa[i,1]; a = gcd(n-1, p-1);
      u = gcd(n^2-1, p-1) - a; v = gcd(gcd(p^2-1, n^2-1), n-p) - a; pairs++;
      if ((u > 0) != locu(n, p, s, 1) || (v > 0) != locv(n, p, s, 1), lemBad++));
    L = 2 * fs16(n, fa);
    if (L < 0 || L % 2, negodd++);
    if ((L != 0) != crit(n, fa, 0), critBad++);
    if ((L != 0) != crit(n, fa, 1), c1++);
    if ((L != 0) != crit(n, fa, 2), c2++);
    if ((L != 0) != crit(n, fa, 3), c3++));
  print("   odd composites: ", cnt, "; (n,p) pairs: ", pairs);
  ok("A1 Lemma 2.3 characterisation = gcd test at every (n,p), n <= 10^6", lemBad == 0);
  ok("A2 Theorem 2.4 = (FS Thm 16 != 0) at every odd composite n <= 10^6", critBad == 0);
  ok("A3 FS Thm 16 before halving is never negative or odd", negodd == 0);
  print("   disagreements: without (b) ", c1, "; n-1 for n+1 ", c2, "; every p inert-positive ", c3);
  ctl("A-c1 criterion without clause (b) agrees everywhere", c1 == 0);
  ctl("A-c2 criterion with n-1 in place of n+1 agrees everywhere", c2 == 0);
  ctl("A-c3 reading 'every p has v_p > 0' agrees everywhere", c3 == 0);
}

print("== B. Census (Table 1) by FS Theorem 16, rows 10^3 .. 10^7 ==");
\\ columns: x, odd composites, V (L != 0), Z (L = 0), class-1 composites, nonzero in class 1,
\\ parity cancellations ((a) holds, L = 0, n not a square), squares with (a)
{
tab = [10^3, 332, 215, 117, 47, 13, 0, 0;
       10^4, 3771, 2569, 1202, 533, 164, 0, 0;
       10^5, 40408, 27949, 12459, 5959, 1833, 5, 1;
       10^6, 421502, 293359, 128143, 63769, 18959, 84, 5;
       10^7, 4335421, 3025798, 1309623, 667322, 191032, 1266, 34];
}
{
  my(row = 1, oc = 0, V = 0, Z = 0, c1 = 0, nz1 = 0, par = 0, sq = 0, nzCls = vector(12), cpCls = vector(12),
     bad = 0, ctlbad = 0, firstPar = List(), V2 = 0, n, fa, L, A);
  forfactored(N = 2, 10^7,
    n = N[1];
    if (n % 2 == 1 && n > 1,
      fa = N[2];
      if (!(#fa~ == 1 && fa[1,2] == 1),
        oc++; L = fs16(n, fa);
        cpCls[n % 12 + 1]++;
        if (L != 0, V++; nzCls[n % 12 + 1]++, Z++);
        if (crit(n, fa, 2), V2++);
        if (n % 12 == 1, c1++; if (L != 0, nz1++));
        if (L == 0, A = clauseA(n, fa);
          if (A, if (#firstPar < 4, listput(firstPar, n)); if (issquare(n), sq++, par++)))));
    if (n == tab[row,1],
      if ([oc, V, Z, c1, nz1, par, sq] != tab[row, 2..8], bad++;
        print("   MISMATCH at x = ", n, ": ", [oc, V, Z, c1, nz1, par, sq]),
        printf("   x = %d: %s  Z/x = %.4f  nz1/c1 = %.3f\n", n, [oc, V, Z, c1, nz1, par, sq], Z/n, nz1/c1));
      if (V2 == V, ctlbad++);
      row++; if (row > #tab~, break)));
  ok("B1 rows 10^3..10^7 of Table 1 recomputed exactly (odd comp., V, Z, class 1, nonzero, parity, squares)", bad == 0);
  ok("B2 classes 3,5,7,11 mod 12: nonzero = composite count; class 9: nonzero = 0 (n <= 10^7)",
     nzCls[4] == cpCls[4] && nzCls[6] == cpCls[6] && nzCls[8] == cpCls[8] && nzCls[12] == cpCls[12] && nzCls[10] == 0 && cpCls[10] > 0);
  print("   first four n with (a) and L = 0: ", Vec(firstPar));
  ok("B3 they are 26809, 34969, 41005, 46189 (34969 = 187^2)", Vec(firstPar) == [26809, 34969, 41005, 46189]);
  ctl("B-c1 the census with n-1 in place of n+1 reproduces V at some checkpoint", ctlbad > 0);
}

\\ ---------------------------------------------------------------------------------------------
\\ Definition 1.1 (Grantham; FS Definition 6) in its equivalent form for Jacobi -1 (F_1 = 1, F_2 = f; FS Prop. 8): f = x^2 + a x + b
\\ over Z/n, D = a^2 - 4b, (D|n) = -1, gcd(n, b D) = 1, and in R = (Z/n)[x]/(f): x^n - x is a unit,
\\ x^(n^2) = x, f(x^n) = 0.  An element c x + d of R is a unit iff its norm d^2 - a c d + b c^2 is.
\\ mode 0: the definition; mode 1: the unit condition dropped (control).
isliar(n, a, b, mode) =
{
  my(f, X, g, c, d);
  if (kronecker(a^2 - 4*b, n) != -1 || gcd(b, n) != 1, return(0));
  f = Mod(1, n) * (x^2 + a*x + b);
  X = Mod(Mod(1, n) * x, f)^n;
  g = lift(X); c = polcoef(g, 1); d = polcoef(g, 0) ;
  c = lift(c); d = lift(d); c = c - 1;              \\ x^n - x = c x + d
  if (mode == 0 && gcd(d^2 - a*c*d + b*c^2, n) != 1, return(0));
  if (X^n != Mod(Mod(1, n) * x, f), return(0));
  if (subst(lift(f), x, X) != 0, return(0));
  1;
}
brute(n, mode) = sum(a = 0, n-1, sum(b = 0, n-1, isliar(n, a, b, mode)));

print("== C. Definition 1.1, in its equivalent form for Jacobi -1 (FS Prop. 8), against FS Theorem 16 and Theorem 2.4, all odd n <= 135 ==");
{
  my(bad = 0, cnt = 0, pbad = 0, pc = 0, ctlb = 0, L, Lb);
  forstep (n = 3, 135, 2,
    Lb = brute(n, 0);
    if (isprime(n), pc++; if (Lb != n*(n-1)/2, pbad++),
      cnt++; L = fs16(n, factor(n));
      if (Lb != L || (Lb != 0) != crit(n, factor(n), 0), bad++; print("   mismatch at n = ", n, ": ", Lb, " ", L));
      if (brute(n, 1) != Lb, ctlb++)));
  print("   composites: ", cnt, "; primes: ", pc);
  ok("C1 definition = FS Thm 16 = criterion at every odd composite n <= 135", bad == 0);
  ok("C2 positive control: L = n(n-1)/2 at every odd prime n <= 135", pbad == 0);
  ok("C3 L(9) = L(21) = 0 (FS Section 3.4)", brute(9, 0) == 0 && brute(21, 0) == 0);
  ctl("C-c1 dropping the unit condition changes no count", ctlb == 0);
}

print("== D. Theorem 1.2(i), Corollary 2.5(i),(ii) and Remark 2.7: the witnesses x^2+1, x^2+x+1, x^2-x+1, by the definition, odd composite n <= 3001 ==");
{
  my(b1 = 0, n1 = 0, b2 = 0, n2 = 0, b3 = 0, c4 = 0, cbad = 0);
  forstep (n = 9, 3001, 2, if (isprime(n), next);
    if (n % 4 == 3, n1++; if (!isliar(n, 0, 1, 0), b1++));
    if (n % 3 == 2, n2++; if (!isliar(n, 1, 1, 0), b2++); if (!isliar(n, n - 1, 1, 0), b3++));
    if (n % 4 == 3 && !isliar(n, 2, 2, 0), c4++);
    if (n % 4 == 1 && isliar(n, 0, 1, 0), cbad++));
  print("   n = 3 (mod 4): ", n1, "; n = 2 (mod 3): ", n2);
  ok("D1 x^2+1 is a liar at every composite n = 3 (mod 4) <= 3001", b1 == 0);
  ok("D2 x^2+x+1 is a liar at every composite n = 2 (mod 3) <= 3001", b2 == 0);
  ok("D3 x^2-x+1 is a liar at every composite n = 2 (mod 3) <= 3001 (Remark 2.7)", b3 == 0);
  ctl("D-c1 x^2+1 is a liar at some composite n = 1 (mod 4) <= 3001 (it cannot be: Jacobi +1)", cbad > 0);
  print("   x^2+2x+2 (discriminant -4) fails to be a liar at ", c4, " of ", n1, " composite n = 3 (mod 4)");
  ctl("D-c2 x^2+2x+2 is a liar at every composite n = 3 (mod 4) <= 3001", c4 == 0);
}

print("== E. Remark 2.6: the four n with (a) and L = 0 ==");
{
  my(ex = [26809, 34969, 41005, 46189], fa, s, st, bad = 0);
  foreach (ex, n, fa = factor(n); s = valuation(n-1, 2);
    st = vector(#fa~, i, my(p = fa[i,1], U = locu(n, p, s, 1), W = locv(n, p, s, 1));
      if (U && W, "free", if (W, "in", if (U, "out", "fails (a)"))));
    print("   ", n, " = ", fa, "  s = ", s, "  n+1 = ", factor(n+1)[,1]~, "  ", st,
          "  FS16 = ", fs16(n, fa));
    if (fs16(n, fa) != 0 || !clauseA(n, fa), bad++));
  ok("E1 each has (a), FS Thm 16 = 0", bad == 0);
  ok("E2 26809 = 17*19*83, 41005 = 5*59*139, 46189 = 11*13*17*19, 34969 = 11^2*17^2",
     26809 == 17*19*83 && 41005 == 5*59*139 && 46189 == 11*13*17*19 && 34969 == 11^2*17^2);
}

print("== F. The family of Lemma 5.1 (general form, w = 5, 7, 11, free prime q = 61) and the key step (Lemma 6.1, universal form), n <= 10^7 ==");
\\ Q_w = primes in [5, w] (= {5}, {5,7}, {5,7,11}); q = 61 = least prime = 21 (mod 40) above w; M = 24 prod Q_w;
\\ general form of Lemma 5.1: n = a (mod M), 61 || n, every other prime of n in P_w (p not dividing M, p != 61, and
\\ p = 1 (mod 4) or p = +-1 (mod l), l in Q_w). Lemma 5.1 is the subset with the largest prime P > M, P = 1 (mod 4).
big5(m) = my(t = oddpart(m)); t /= 3^valuation(t, 3); t > 1;     \\ some prime >= 5 divides m
inPk(p, Q) = (p % 4 == 1) || sum(i = 1, #Q, (p % Q[i] == 1) || (p % Q[i] == Q[i]-1)) > 0;
{
  my(Qs = [[5], [5, 7], [5, 7, 11]], fam = vector(3), famz = vector(3), ct = vector(3), ctz = vector(3),
     kp = 0, kf = 0, kc = 0, n, fa, L, ok1, okc, Q, M, has61, p, e61);
  forfactored(N = 2, 10^7, n = N[1]; if (n % 2 == 0 || n == 1, next); fa = N[2];
    if (#fa~ == 1 && fa[1,2] == 1, next);
    L = -1;
    for (k = 1, 3, Q = Qs[k];
      if (n % 24 != 13, break);
      if (sum(i = 1, #Q, (n + 1) % Q[i] != 0) > 0, next);
      M = 24 * prod(i = 1, #Q, Q[i]);
      e61 = 0; ok1 = 1;
      for (i = 1, #fa~, p = fa[i,1];
        if (p == 61, e61 = fa[i,2]; next);
        if (M % p == 0 || !inPk(p, Q), ok1 = 0; break));
      if (!ok1, next);
      if (L < 0, L = fs16(n, fa));
      if (e61 == 1, fam[k]++; if (L == 0, famz[k]++));
      if (e61 == 0, ct[k]++; if (L == 0, ctz[k]++)));
    if (n % 12 == 1,
      if (L < 0, L = fs16(n, fa));
      if (L != 0,
        for (i = 1, #fa~, p = fa[i,1]; if (p % 4 != 3, next); kp++;
          if (!big5(gcd(n+1, p^2-1)), kf++);
          if (!big5(gcd(n-1, p^2-1)), kc++)))));
  for (k = 1, 3, print("   w = ", [5, 7, 11][k], ": family ", fam[k], " members, ", famz[k], " with L = 0; control without 61: ",
                       ctz[k], " of ", ct[k], " with L = 0"));
  ok("F1 every member of the general family has L != 0 (w = 5, 7, 11)", famz == [0, 0, 0] && fam[1] > 0 && fam[2] > 0 && fam[3] > 0);
  ok("F2 family counts at 10^7 are 946 (w=5) and 165 (w=7), as in the first census program", fam[1] == 946 && fam[2] == 165);
  ctl("F-c1 the control family (61 removed) has no zero", ctz[1] + ctz[2] + ctz[3] == 0);
  print("   key step: pairs (n, p), n = 1 (mod 12), L != 0, p | n, p = 3 (mod 4): ", kp,
        "; without a prime >= 5 in gcd(n+1, p^2-1): ", kf, "; with n-1 in place of n+1: ", kc);
  ok("F3 key step (Lemma 6.1, universal form) holds at every pair (a prime >= 5 divides gcd(n+1, p^2-1))", kf == 0 && kp == 81089);
  ctl("F-c2 key step with n-1 in place of n+1 holds at every pair", kc == 0);
}

print("== G. Constants ==");
{
  my(P = 1., V = 1., S = 0., part = List(), y = 100, g = Euler, k0, tail);
  forprime (l = 5, 10^7,
    while (l >= y, listput(part, [y, log(y)^2 * V]); y *= 10);
    P *= l^2 * (l - 3) / (l - 1)^3; V *= 1 - 2 / (l - 1); S += log(l) / (l * (l - 1)));
  listput(part, [y, log(y)^2 * V]);
  \\ tail of log P beyond 10^7: sum over primes l > 10^7 of log(1 - (3l-1)/(l-1)^3), |.| <= 4/l^2, total < 4/10^7
  tail = 4. / 10^7;
  k0 = 9 * exp(-2 * g) * P;
  printf("   prod_{5<=l<10^7} l^2(l-3)/(l-1)^3 = %.9f   kappa_0 = 9 e^(-2 gamma) * prod = %.8f   kappa_0/2 = %.8f   (relative tail < %.1e)\n", P, k0, k0/2, tail);
  printf("   (log y)^2 prod_{5<=l<y}(1-2/(l-1)) at y = 10^2..10^7: %s\n", vector(#part, i, strprintf("%.4f", part[i][2])));
  \\ the factors with l >= 10^7 lie in (0, 1): kappa_0 lies in [k0 * exp(-tail), k0]
  printf("   so %.8f < kappa_0 < %.8f, and %.8f < kappa_0/2 < %.8f\n", k0 * exp(-tail), k0, k0 * exp(-tail) / 2, k0 / 2);
  ok("G1 kappa_0 = 1.8020... is certified: both ends of the interval begin 1.8020",
     floor(k0 * exp(-tail) * 10^4) == 18020 && floor(k0 * 10^4) == 18020);
  ok("G2 kappa_0/2 = 0.9010... is certified, and kappa_0/2 > 0.9 (lower end)",
     floor(k0 * exp(-tail) / 2 * 10^4) == 9010 && floor(k0 / 2 * 10^4) == 9010 && k0 * exp(-tail) / 2 > 0.9);
  ctl("G-c5 the five-digit value 1.80205... is certified by the product over l < 10^7 with this tail bound",
      floor(k0 * exp(-tail) * 10^5) == 180205 && floor(k0 * 10^5) == 180205);
  ok("G3 partial values approach kappa_0: |(log y)^2 V(y) - kappa_0| < 0.002 at y = 10^7", abs(part[#part][2] - k0) < 0.002);
  ctl("G-c1 9 e^(-gamma) * prod (wrong power of e^-gamma) also equals 1.8020...", abs(9 * exp(-g) * P - 1.8020) < 0.001);
  \\ (Omega_2(2)) for omega(l) = 2l/(l-1): sum_{w<=l<z} 2 log l/(l-1) <= 2 log(z/w) + 2 + 2 S, with HR (3.2)
  printf("   sum_{l>=5} log l/(l(l-1)) up to 10^7: %.6f (tail beyond 10^7 < 2*10^-6)\n", S);
  ok("G4 2 + 2 * sum_{l>=5} log l/(l(l-1)) < 3, so A_2 = 3 in (Omega_2(2))", 2 + 2 * (S + 2.*10^-6) < 3);
  ctl("G-c2 the same sum from l = 2 is also below 1/2", sum(l = 2, 4, if (isprime(l), log(l)/(l*(l-1)), 0)) + S < 0.5);
}
li(t) = intnum(u = 2, t, 1 / log(u));
{
  ok("G5 li(10) > 10/log 10 (so li(t) >= t/log t for t >= 10, the difference being increasing)", li(10) > 10 / log(10));
  ctl("G-c3 li(3) > 3/log 3", li(3) > 3 / log(3));
  my(th = vector(3, k, my(Q = [[5], [5, 7], [5, 7, 11]][k]); 1/2 * prod(i = 1, #Q, 1 - 2 / (Q[i] - 1))));
  print("   (1/2) V_{Q_w} = (1/2) prod_{l in Q_w} (1 - 2/(l-1)), w = 5, 7, 11: ", th);
  ok("G6 (1/2)V_{Q_w} = 1/4, 1/6, 2/15 for w = 5, 7, 11", th == [1/4, 1/6, 2/15]);
  \\ density of the classes of B_w (= 3 (mod 4), != +-1 mod every l in Q_w) in (Z/M)^*, M = 24 prod Q_w, by direct count
  my(cnt = vector(2));
  for (k = 1, 2, my(Q = [[5], [5, 7]][k], M = 24 * prod(i = 1, #Q, Q[i]), c = 0, t = 0);
    for (b = 1, M, if (gcd(b, M) != 1, next); t++;
      if (b % 4 == 3 && sum(i = 1, #Q, (b % Q[i] == 1) || (b % Q[i] == Q[i] - 1)) == 0, c++));
    cnt[k] = c / t);
  ok("G7 the classes of B_w modulo M have density (1/2)V_{Q_w} (w = 5, 7), by count", cnt == [1/4, 1/6]);
  ctl("G-c4 the density of the classes of B_5 is 1/2", cnt[1] == 1/2);
}

print("== H. Table 1, rows above 10^7: internal consistency; the arithmetic of Proposition 3.1 at 10^9 ==");
{
big = [10^8, 44238545, 30912032, 13326513, 6893312, 1900132, 16060, 130;
       10^9, 449152466, 313967246, 135185220, 70622467, 18770580, 190409, 444;
       10^10, 4544947489, 3176893940, 1368053549, 719573907, 184853691, 2159766, 1514;
       5*10^10, 22880345422, 15990403591, 6889941831, 3636760470, 913485305, 11589224, 3492];
}
allrows = matconcat([tab; big]);
cls(X, r) = if (X < r, 0, (X - r) \ 12 + 1);      \\ #{1 <= n <= X : n = r (mod 12)}
{
  my(bad = 0, X, oc);
  for (i = 1, #allrows~, X = allrows[i,1];
    oc = (X + 1) \ 2 - 1 - (primepi(X) - 1);        \\ odd n <= X, minus 1, minus odd primes
    if (oc != allrows[i,2], bad++; print("   odd composite count differs at ", X));
    if (allrows[i,3] + allrows[i,4] != allrows[i,2], bad++);
    if (cls(X, 9) + allrows[i,5] - allrows[i,6] != allrows[i,4], bad++; print("   Z identity fails at ", X));
    printf("   x = %d:  Z/x = %.4f,  nonzero fraction in class 1 = %.3f\n", X, allrows[i,4] / X, allrows[i,6] / allrows[i,5]));
  ok("H1 each row: odd composites = (odd n <= x) - 1 - (odd primes <= x), via primepi", bad == 0);
  ok("H2 each row: V + Z = odd composites and Z = #{n = 9 (12)} + (class-1 composites) - (nonzero in class 1)", bad == 0);
  my(pr = vector(3, i, allrows[6 + i, 7] / allrows[6 + i, 6]));
  printf("   parity cancellations / V_1 at 10^9, 10^10, 5*10^10: %.4f %.4f %.4f\n", pr[1], pr[2], pr[3]);
  ok("H5 Remark 7.3: the ratios are 0.0101, 0.0117, 0.0127 (4 decimals, rounded)",
     round(pr[1] * 10^4) == 101 && round(pr[2] * 10^4) == 117 && round(pr[3] * 10^4) == 127);
  my(c = 0, t = getabstime());
  forprime (p = 13, 10^9, if (p % 12 == 1, c++));
  print("   pi(10^9; 12, 1) = ", c, "  (", getabstime() - t, " ms)");
  ok("H3 class-1 composites at 10^9 = #{n = 1 (12)} - 1 - pi(10^9;12,1) = 70622467", cls(10^9, 1) - 1 - c == 70622467);
  ok("H4 Prop. 3.1 at 10^9: #{n = 9 (12)} + #{composite n = 1 (12)} - V_1 = 135185220 = Z",
     cls(10^9, 9) + (cls(10^9, 1) - 1 - c) - 18770580 == 135185220);
  printf("   x/6 - pi(x;12,1) - V_1(x) at x = 10^9: %.1f\n", 10^9/6 - c - 18770580);
  ctl("H-c1 the Z identity with pi(10^9)/4 (rounded down) in place of pi(10^9;12,1) holds at 10^9",
      cls(10^9, 9) + (cls(10^9, 1) - 1 - primepi(10^9) \ 4) - 18770580 == 135185220);
}

print("== I. Section 1.4: Fiori-Shallue's first family (FS Section 3.4) lies in Corollary 2.5(iii); for p = 3 it is n = 9 (12), 9 not | n, density 1/18 ==");
\\ FS family: n = p s, gcd(p, s) = 1, no odd prime l | p^2 - 1 divides n + 1, and s = 1 + 2^r (mod 2^(r+1)) where r = v_2(p - 1).
fsfam(n, p) =
{
  my(s = n / p, r = valuation(p - 1, 2));
  if (s % p == 0, return(0));
  if (oddpart(gcd(n + 1, p^2 - 1)) > 1, return(0));
  (s - 1 - 2^r) % 2^(r + 1) == 0;
}
{
  my(pairs = 0, bad = 0, notC = 0, ctlz = 0, ctln = 0, c3 = 0, d3 = 0, X = 10^6, n, fa, p, s, r, A);
  forfactored(N = 9, X, n = N[1]; if (n % 2 == 0, next); fa = N[2]; if (#fa~ == 1 && fa[1,2] == 1, next);
    for (i = 1, #fa~, p = fa[i,1];
      if (fsfam(n, p), pairs++;
        if (fs16(n, fa) != 0, bad++);
        \\ hypotheses of Corollary 2.5(iii) at p: n = 1 (4), v_2(p-1) < s, gcd(n+1, p^2-1) a power of 2
        if (!(n % 4 == 1 && valuation(p-1, 2) < valuation(n-1, 2) && oddpart(gcd(n+1, p^2-1)) == 1), notC++));
      \\ control: the same family without the congruence at 2
      if (fa[i,2] == 1 && oddpart(gcd(n+1, p^2-1)) == 1 && !fsfam(n, p), ctln++; if (fs16(n, fa) != 0, ctlz++)));
    \\ p = 3: FS family membership against n = 9 (mod 12), 9 not dividing n
    if (n % 3 == 0, if (fsfam(n, 3) != (n % 12 == 9 && n % 9 != 0), c3++)));
  d3 = sum(n = 1, X, n % 12 == 9 && n % 9 != 0);
  print("   pairs (n, p) in FS's first family, odd composite n <= 10^6: ", pairs, "; with FS Thm 16 != 0: ", bad,
        "; outside the hypotheses of Cor 2.5(iii): ", notC);
  ok("I1 FS's first family gives L = 0 and lies in Corollary 2.5(iii) (n <= 10^6)", pairs > 0 && bad == 0 && notC == 0);
  ok("I2 for p = 3 the family is exactly {n = 9 (mod 12), 9 not | n} (odd composite n <= 10^6)", c3 == 0);
  printf("   #{n <= 10^6 : n = 9 (12), 9 not | n} = %d; 10^6/18 = %.1f; 1/12 - 1/36 = %s\n", d3, X/18., 1/12 - 1/36);
  ok("I3 density 1/12 - 1/36 = 1/18, and the count is within 1 of 10^6/18", 1/12 - 1/36 == 1/18 && abs(d3 - X/18) < 1);
  print("   control (congruence at 2 dropped): ", ctlz, " of ", ctln, " pairs have L != 0");
  ctl("I-c1 the family without the congruence at 2 still has L = 0 everywhere", ctlz == 0);
}

print("== J. Section 8.2: F(L) = min over w of (1/2)V_{[5,w]} L + log P_w, and the crossings ==");
\\ w ranges over the empty set (V = 1, log P = 0, recorded as w = 4) and the primes 5 <= w <= 10^6.
{
  JW = List(); JV = List(); JO = List(); JP = List(); my(V = 1., V1 = 1., lp = 0.);
  forprime (l = 5, 10^6, V *= 1 - 2/(l-1); V1 *= 1 - 1/(l-1); lp += log(l);
    listput(JW, l); listput(JV, V); listput(JO, V1); listput(JP, lp));
}
Fmin(L, one) = my(best = L/2, bw = 4, val); for (i = 1, #JW, val = if(one, JO[i], JV[i]) * L/2 + JP[i]; if (val < best, best = val; bw = JW[i])); [best, bw];
{
  my(Ls = [3, 10, 100, 10^4, 10^6, 10^8], fexp = [1.50, 4.11, 19.29, 480.58, 16897.49, 777852.79], expw = [4, 5, 11, 139, 3347, 114077],
     k0 = 1.80205004, rat = vector(6), crat = vector(6), bad = 0, f, g, lead);
  for (i = 1, 6, my(L = Ls[i]); f = Fmin(L, 0); g = Fmin(L, 1); lead = k0/2 * L / log(L)^2;
    rat[i] = f[1] / lead; crat[i] = g[1] / lead;
    printf("   L = %d: log10 log10 x = %.2f, F(L) = %.2f, minimising w = %d, ratio = %.2f; control (one-sided density) ratio = %.2f\n",
           L, (L - log(log(10))) / log(10), f[1], f[2], rat[i], crat[i]);
    if (abs(f[1] - fexp[i]) > 0.01 || f[2] != expw[i], bad++));
  ok("J1 the F(L) table of Section 8.2 (values to 2 decimals, minimising w)", bad == 0);
  ok("J2 the ratio F(L)/((kappa_0/2) L/(log L)^2) decreases for L = 10^4, 10^6, 10^8", rat[4] > rat[5] && rat[5] > rat[6]);
  ctl("J-c1 with the one-sided density prod(1 - 1/(l-1)) the ratio also decreases for L = 10^4, 10^6, 10^8", crat[4] > crat[5] && crat[5] > crat[6]);
  \\ crossings: {5} beats the empty set at L = 4 log 5 (log x = 5^4 = 625); [5,7] beats {5} at 12 log 7; [5,11] beats [5,7] at 30 log 11
  printf("   4 log 5 = %.4f (log x = %.4f, log10 x = %.2f); 12 log 7 = %.3f; 30 log 11 = %.3f\n",
         4*log(5), exp(4*log(5)), exp(4*log(5))/log(10), 12*log(7), 30*log(11));
  ok("J3 the minimiser is the empty set just below 4 log 5 and {5} just above; [5,7] above 12 log 7; [5,11] above 30 log 11",
     Fmin(4*log(5) - 0.001, 0)[2] == 4 && Fmin(4*log(5) + 0.001, 0)[2] == 5 && Fmin(12*log(7) - 0.01, 0)[2] == 5
     && Fmin(12*log(7) + 0.01, 0)[2] == 7 && Fmin(30*log(11) - 0.01, 0)[2] == 7 && Fmin(30*log(11) + 0.01, 0)[2] == 11);
  ok("J4 exp(4 log 5) = 625 and 625/log 10 = 271.43...", abs(exp(4*log(5)) - 625) < 10^-20 && floor(100 * 625 / log(10)) == 27143);
}

print("== Summary ==");
print("checks passed: ", npass, "; failed: ", nfail, "; controls: ", ncontrol, ", of which held (defects): ", ncontrolbad);
