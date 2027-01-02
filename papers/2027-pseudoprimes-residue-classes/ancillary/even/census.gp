\\ Independent PARI/GP cross-check of the census PW (i)-(iii) vs (i)+(iii*),
\\ written separately from the Go program (residues and Jacobi symbols only; no pseudoprime enumerated).
stripcop(n, a) = {my(d); while((d = gcd(n, a)) > 1, n /= d); n};
ordm(a, n) = if(n == 1, 1, znorder(Mod(a, n)));
pwI(a, r, m) = {my(g = gcd(r, m), ga = stripcop(g, a), h = gcd(ordm(a, ga), m)); (r - 1) % h == 0};
pwII(a, r, m) = {my(g = gcd(r, m), ga = stripcop(g, a)); a % (g / ga) == 0};
pwIII(a, r, m) = {my(k, k2); for(j = 0, 4095, k = r + j*m; if(k <= 0, next); k2 = stripcop(k, 2*a);
  if(kronecker(a, k2) == 1, return(1))); 0};
starIII(a, r, m) = {my(g = gcd(r, m), mg = m/g, ps = factor(2*a)[,1], us = [1], p, emax, vg, nu, G, Ga, l, al, q0, q1, b);
  for(i = 1, #ps, p = ps[i]; if(mg % p == 0, next);
    emax = if(a % p == 0, valuation(a, p), valuation(a - 1, 2)); vg = valuation(g, p);
    nu = List(); for(t = 1, #us, listput(nu, us[t]); for(e = 1, emax - vg, listput(nu, us[t] * p^e))); us = Vec(nu));
  for(t = 1, #us, G = g * us[t];
    if(sum(i = 1, #ps, (a % ps[i] == 0) && valuation(G, ps[i]) > valuation(a, ps[i])) > 0, next);
    Ga = stripcop(G, a); l = ordm(a, Ga); if(l % 2 == 0, next); if(gcd(G, l) > 1, next);
    al = chinese(Mod((r/g) * lift(Mod(us[t], mg)^(-1)), mg), Mod(lift(Mod(G, l)^(-1)), l));
    q0 = al.mod; q1 = lcm(q0, 4*a);
    forstep(b = lift(al), q1 - 1, q0, if(b > 0 && gcd(b, q1) == 1 && kronecker(a, b) == 1, return(1))));
  0};
census(a, M) = {my(ev = 0, pw = 0, st = 0, bad = 0, rev = 0, ex = List(), okI, okP, okS);
  forstep(m = 2, M, 2, forstep(r = 0, m - 1, 2, if(gcd(r, m) % 2, next); ev++;
    okI = pwI(a, r, m); okP = okI && pwII(a, r, m) && pwIII(a, r, m); okS = okI && starIII(a, r, m);
    pw += okP; st += okS; if(okP && !okS, bad++; if(#ex < 8, listput(ex, [r, m]))); if(okS && !okP, rev++)));
  printf("a=%d m<=%d: even %d, PW %d, (iii*) %d, PW-not-(iii*) %d, (iii*)-not-PW %d; first %s\n", a, M, ev, pw, st, bad, rev, Vec(ex))};
census(2, 300); census(3, 300); census(5, 200); census(7, 300); census(13, 150); census(18, 200); census(21, 200); census(29, 150);
