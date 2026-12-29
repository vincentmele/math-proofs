\\ Numerical checks of the paper "Carmichael numbers with (log x)^nu prime factors ..."
\\ Run: gp -q checks.gp < /dev/null > checks.log      (PARI/GP 2.19.1)
\\ Every group has at least one control that must FAIL (a false variant of a true statement).
\\ Groups: A Lemma 3.1 constants; B Lemma 3.1 test instances (Remark 3.2); C Proposition 4.1 and Step 6 constants;
\\ D Lemma 6.3/6.4 numbers; E exponent algebra (Sections 1, 5, 7, 8); F census recount (Section 9, Y <= 2^24);
\\ G the derived columns and summary claims of Table 1 (from the committed logs);
\\ H (version 2) the constants of Lemma 2.7, and the exponents of Theorems 1.3, 1.6, 1.8, 1.9 and Remark 10.6.
\\ What this does not check: any step of logic, any "for large Y", the GRH input, the quoted lemmas of [Mel], [Pres],
\\ and the census rows with Y >= 2^28 (only their derived columns are recomputed from the logged counts).

default(realprecision, 60);
default(parisizemax, 2*10^9);
npass = 0; nfail = 0; ncontrol = 0; ncontrolbad = 0;
ok(name, cond) = if(cond, npass++; print("PASS    ", name), nfail++; print("FAIL    ", name));
ctl(name, cond) = ncontrol++; if(cond, ncontrolbad++; print("CONTROL HELD (defect) ", name), print("control fails as required: ", name));
ee(t) = exp(2 * Pi * I * t);

print("== A. Lemma 3.1: the constants of the proof ==");
\\ s = rho/(1-rho) <= (4/3) rho for rho <= 1/4; sr <= 4/9; |v|^2/(2(1-|v|)) <= (9/10)|v|^2 at |v| <= 4/9;
\\ 1/(9(1-rho)^2) <= 16/81 < 1/5; (1+r)/2 <= r for r >= 1; R - kappa = m - ceil(kappa/2)
ok("A1 1/(1-1/4) = 4/3 (so s <= 4 rho/3 for rho <= 1/4)", 1/(1-1/4) == 4/3);
ok("A2 (4/3)*rho/(3 eta) <= 4/9 for rho <= eta", (4/3)/3 == 4/9);
ok("A3 1/(2(1-4/9)) = 9/10", 1/(2*(1-4/9)) == 9/10);
ok("A4 1/(9 (3/4)^2) = 16/81 < 1/5", 1/(9*(3/4)^2) == 16/81 && 16/81 < 1/5);
ok("A5 (1+r)/2 <= r for r in [1, 100]", prod(j = 0, 1000, my(r = 1 + j/10); (1+r)/2 <= r));
ok("A6 R - kappa = m - ceil(kappa/2), all m <= 50, kappa <= 60", prod(m = 1, 50, prod(k = 0, 60, (m + k\2) - k == m - ceil(k/2))));
{
  setrand(241); bad = 0; badc = 0;
  for (j = 1, 20000, my(r = random(1.) * 4/9, v = r * ee(random(1.)));
    if (log(abs(1 + v)) > real(v) + abs(v)^2 + 1e-50, bad++);
    if (log(abs(1 + v)) <= real(v) + 1e-50, badc++));
  ok("A7 log|1+v| <= Re v + |v|^2 for 20000 random |v| <= 4/9", bad == 0);
  ctl("A-c1 log|1+v| <= Re v (drop the square term)", badc == 20000);
}
ctl("A-c2 1/(9(1-rho)^2) < 1/5 at rho = 1/2 (needs rho <= 1/4)", 1/(9*(1/2)^2) < 1/5);
ctl("A-c3 (4/3) rho/(3 eta) <= 4/9 with rho = 2 eta", (4/3)*2/3 <= 4/9);

print("== B. Lemma 3.1: test instances (Remark 3.2) ==");
\\ G(w) = prod_i (1 - rho + rho z_i w) prod_j (1 + zeta_j w)/2 = (1-rho)^n * prod_i (1 + s z_i w) * prod_j (...)
\\ Exact families: the coefficients of prod_i (1 + s z_i w) are exact rationals (series powers); the common positive
\\ factor (1-rho)^n is evaluated to 60 digits. Float families: product of n linear series, 60 digits.
bound(n, m, k, et) = (3*et)^(m - ceil(k/2)) * exp((4/3)*(m/n)*m + m^2/(5*et^2*n));
\\ c: series in w (exact or float) for prod_i (1 + s z_i w); returns |[w^R] G|
coefR(c, n, m, k, zt) = {
  my(R = m + k\2, rho = m/n, Z);
  Z = vecprod(vector(k, j, (1 + zt[j]*w)/2 + O(w^(R+1))));
  if (k == 0, Z = 1 + O(w^(R+1)));
  abs(polcoef(c * Z, R)) * (1 - rho)^n;
}
\\ exact family: a entries +1, b entries -1, the rest 0
exactc(n, m, a, b, R) = my(s = m/(n - m)); (1 + s*w + O(w^(R+1)))^a * (1 - s*w + O(w^(R+1)))^b;
floatc(n, m, z, R) = my(s = m/(n - m)); vecprod(vector(#z, i, 1 + s*z[i]*w + O(w^(R+1))));
{
  sets = [[4000, 8, 4, 2/25], [8000, 10, 6, 1/20], [2000, 6, 3, 1/3], [1000, 50, 7, 1/10], [400, 100, 10, 1/4],
          [20000, 16, 10, 1/25], [50000, 20, 12, 3/100], [10000, 12, 0, 1/20], [6000, 9, 5, 3/50]];
  setrand(20261226);
  ninst = 0; nbad = 0; worst = 0; worstname = "";
  nctl = 0; nctlexc = 0; nctl2 = 0; nctl2exc = 0;
  for (t = 1, #sets, n = sets[t][1]; m = sets[t][2]; k = sets[t][3]; et = sets[t][4]; R = m + k\2; rho = m/n;
    if (!(rho <= min(et, 1/4)), error("set ", t, " violates rho <= min(et, 1/4)"));
    bd = bound(n, m, k, et); ratio2 = m^2/(5*et^2*n);
    zetas = [vector(k, j, 1), vector(k, j, -1), vector(k, j, ee(random(1.)))];
    zname = ["zeta=+1", "zeta=-1", "zeta=random"];
    fams = List();
    M3 = floor(3*et*n);
    listput(fams, ["ones-zeros", 1, M3, 0]);
    listput(fams, ["pm1", 1, n\2, n - n\2]);
    foreach([89/100, 95/100, 99/100], f, my(Mb = floor(f*3*et*n), rest = n - Mb);
      listput(fams, [Str("block ", f), 1, Mb + rest\2 + rest%2, rest\2]));
    listput(fams, ["cube roots", 0, vector(n, i, ee((i%3)/3))]);
    listput(fams, ["random phases 1", 0, vector(n, i, ee(random(1.)))]);
    listput(fams, ["random phases 2", 0, vector(n, i, ee(random(1.)))]);
    listput(fams, ["fifth zero", 0, vector(n, i, if(i%5 == 0, 0, ee(random(1.))))]);
    for (fi = 1, #fams, my(F = fams[fi], c, S);
      if (F[2] == 1, c = exactc(n, m, F[3], F[4], R); S = F[3] - F[4], c = floatc(n, m, F[3], R); S = abs(vecsum(F[3])));
      if (abs(S) > 3*et*n, next);
      for (zi = 1, 3, my(v = coefR(c, n, m, k, zetas[zi]));
        ninst++; if (v > bd, nbad++; print("   EXCEEDS: set ", t, " ", F[1], " ", zname[zi]));
        if (v/bd > worst, worst = v/bd; worstname = Str("set ", t, " ", F[1], " ", zname[zi]))));
    \\ control: z_i = 1 for every i (sum n > 3 et n unless et = 1/3)
    if (et < 1/3, my(c = exactc(n, m, n, 0, R));
      for (zi = 1, 3, my(v = coefR(c, n, m, k, zetas[zi]));
        nctl++; if (v > bd, nctlexc++); printf("      control set %d %s: ratio to the bound %.4g\n", t, zname[zi], v/bd);
        if (ratio2 <= 2, nctl2++; if (v > bd, nctl2exc++))));
    printf("   set %d: n'=%d m=%d kappa=%d eta=%.4f rho=%.5f m^2/(5eta^2 n')=%.3f\n", t, n, m, k, et, rho, ratio2));
  print("   instances meeting the hypotheses: ", ninst, "; above the bound: ", nbad, "; largest ratio to the bound: ",
        precision(worst, 6), " (", worstname, ")");
  print("   control z_i = 1: ", nctlexc, " of ", nctl, " instances exceed the bound; in the sets with m^2/(5 eta^2 n') <= 2: ",
        nctl2exc, " of ", nctl2);
  ok("B1 Lemma 3.1 holds on every instance meeting its hypotheses", nbad == 0);
  ok("B2 the counts quoted in Remark 3.2: 243 instances, largest ratio 0.146", ninst == 243 && abs(worst - 0.1461) < 0.0001);
  ok("B3 the control count quoted in Remark 3.2: 16 of the 18 instances with m^2/(5 eta^2 n') <= 2", nctl2exc == 16 && nctl2 == 18);
  ctl("B-c1 control z_i = 1 stays within the bound in the sets with m^2/(5 eta^2 n') <= 2", nctl2exc == 0);
}

print("== C. Proposition 4.1 and Step 6 of Theorem 6.5: constants ==");
ok("C1 3/20 - 1/40 - 1/40 = 1/10", 3/20 - 1/40 - 1/40 == 1/10);
ok("C2 1.2 * 1.5 * (pi/6)^(1/2)/100 = 0.0130... <= 1/40", abs(1.2*1.5*sqrt(Pi/6)/100 - 0.0130) < 0.0001 && 1.2*1.5*sqrt(Pi/6)/100 <= 1/40);
ok("C3 exp(0.18) <= 1.2", exp(0.18) <= 1.2);
ok("C4 -log(1-t) <= 2t on [0, 1/2] (grid of 10^4)", prod(j = 0, 10^4, my(t = j/(2*10^4)); -log(1 - t) <= 2*t + 1e-50));
ok("C5 (4/3)*5*eta^2 <= 1 at eta = 1/4", (4/3)*5*(1/4)^2 <= 1);
ok("C6 3 kappa + 9 eta kappa <= 6 kappa for eta <= 1/3", 3 + 9*(1/3) <= 6);
c7v = vector(200, j, (j)*0.71^((j-1)/2));
ok("C7 max_k (k+1) 0.71^(k/2) = 2.548... at k = 5, <= 3", vecmax(c7v) == c7v[6] && abs(c7v[6] - 2.548) < 0.001 && c7v[6] <= 3);
ok("C8 0.71^(1/2) = 0.8426... <= exp(-1/6) = 0.8464...", abs(sqrt(0.71) - 0.8426) < 0.0001 && abs(exp(-1/6) - 0.8464) < 0.0001 && sqrt(0.71) <= exp(-1/6));
ok("C9 0.71^2 = 0.5041 >= 0.5002", 0.71^2 == 0.5041 && 0.71^2 >= 0.5002);
ok("C10 ceil(6 log 300) = 35", ceil(6*log(300)) == 35);
ok("C11 m = R - floor(k/2) >= 3R/4 when R >= 2k (all R <= 400)", prod(R = 1, 400, prod(k = 0, R\2, R - k\2 >= 3*R/4)));
ok("C12 rho(1-rho)N >= 3m/4 when rho <= 1/4, N >= n' (pi/(8*3m/4) = pi/(6m))", Pi/(8*3/4) == Pi/6);
ctl("C-c1 3/20 - 1/20 - 1/20 = 1/10 (class terms 1/20 each)", 3/20 - 1/20 - 1/20 == 1/10);
ctl("C-c2 1.2 * 1.5 * (pi/6)^(1/2)/100 <= 1/100", 1.2*1.5*sqrt(Pi/6)/100 <= 1/100);
ctl("C-c3 m >= 3R/4 when only R >= k", prod(R = 1, 400, prod(k = 0, R, R - k\2 >= 3*R/4)));

print("== D. Lemma 6.3 and Lemma 6.4: numbers ==");
ok("D1 6 log(4500) + 1 <= 52", 6*log(4500) + 1 <= 52);
ok("D2 300 * 15 = 4500", 300*15 == 4500);
ok("D3 6 lambda + 52 <= 7 lambda for lambda >= 52", 6*52 + 52 <= 7*52);
ok("D4 18 * 7^2 = 882", 18*49 == 882);
ok("D5 3 kappa <= eta N <= N/4 gives n' >= 3N/4 >= 9 kappa", 3/4*12 == 9);
{
  bad = 0; badc = 0;
  forstep (B = 2.01, 40, 0.01, my(g = (1/2 - 1/B)/4);
    if (abs((1 - 1/B) - (1/2 + 4*g)) > 1e-50, bad++);
    if (!(g > 0 && g < 1/8), bad++);
    if (abs(6*(1/B + 2*g) - (3/2 + 3/B)) > 1e-50 || 6*(1/B + 2*g) <= 1, bad++);
    \\ exponents of Lemma 6.3: N >= Y^(1/2+4g-c) >= Y^(1/2+3g) for c <= g; K <= 15 Y^(1/2-g); eta N >= Y^(1/2+2g); eta^2 N >= Y^(1/2+g)
    my(c = g, e = 1/2 + 4*g - c);
    if (e < 1/2 + 3*g - 1e-50, bad++);
    if (abs((1 + 2*g) - (1/2 + 3*g) - (1/2 - g)) > 1e-50, bad++);
    if (abs(-g + 1/2 + 3*g - (1/2 + 2*g)) > 1e-50 || abs(-2*g + 1/2 + 3*g - (1/2 + g)) > 1e-50, bad++);
    \\ (F1) margin: 1 - 1/B - 2g - c > 1/2
    if (1 - 1/B - 2*g - c <= 1/2, bad++);
    \\ control: with gamma = (1/2 - 1/B)/2 the margin of (F1) vanishes for c = 0
    if (1 - 1/B - 2*((1/2 - 1/B)/2) > 1/2 + 1e-50, badc++));
  ok("D6 gamma = (1/2-1/B)/4: 1-1/B = 1/2+4gamma, 0<gamma<1/8, 6(1/B+2gamma) = 3/2+3/B > 1, exponents of Lemma 6.3 (B = 2.01..40)", bad == 0);
  ctl("D-c1 with gamma = (1/2-1/B)/2 the exponent 1-1/B-2gamma still exceeds 1/2", badc > 0);
}

print("== E. Exponent algebra ==");
\\ E1 (Section 1.1) GP's heuristic: u log u / log Y -> 1 - nu, with log Y = (log x)^(1-nu), u = log Y/log(log x/log log x)
{
  out = List();
  foreach([0.55, 0.75, 0.95], nu, foreach([10^10, 10^40, 10^160], lx,
    my(lY = lx^(1-nu), u = lY/log(lx/log(lx))); listput(out, [nu, lx, u*log(u)/lY])));
  for (i = 1, #out, printf("   nu = %.2f  log x = %.0e  u log u/log Y = %.6f  (1 - nu = %.2f)\n", out[i][1], out[i][2], out[i][3], 1 - out[i][1]));
  my(last = select(v -> v[2] == 10^160, Vec(out)));
  ok("E1 u log u/log Y within 0.03 of 1 - nu at log x = 10^160", prod(i = 1, #last, abs(last[i][3] - (1 - last[i][1])) < 0.03));
  ctl("E-c1 u log u/log Y within 0.03 of nu (the wrong exponent) at log x = 10^160", prod(i = 1, #last, abs(last[i][3] - last[i][1]) < 0.03));
}
\\ E2 (Prop. 5.2) u log u/log Y -> 1/B at y = (log Y)^B; Remark 5.3 at x = sqrt(Y)
{
  bad = 0;
  foreach([1.5, 2.5, 4], B, my(lY = 10.^200, u = lY/(B*log(lY)), u2 = (lY/2)/(B*log(lY)));
    if (abs(u*log(u)/lY - 1/B) > 0.01, bad++);
    if (abs((1/2 - u2*log(u2)/lY) - (1 - 1/B)/2) > 0.01, bad++));
  ok("E2 Prop 5.2: u log u = (1/B + o(1)) log Y; Remark 5.3: Pi*(sqrt Y) exponent (1-1/B)/2 (log Y = 10^200)", bad == 0);
  my(bc = 0); forstep (B = 2.01, 20, 0.01, my(c = min(1, (1/2 - 1/B)/2)); if (1 - 1/B - c/2 - 1/2 < 2*c - c/2 - 1e-40, bc++));
  ok("E3 Prop 5.2: 1 - 1/B - c'/2 - 1/2 >= 2c' - c'/2 > 0 for c' = (1/2-1/B)/2", bc == 0);
}
\\ E4 (Section 1.3, proof of Thm 1.4) Y = x^(1/k), k = (log x)^nu: (log Y)^(A-1) = k
{
  bad = 0;
  foreach([0.51, 0.6, 0.75, 0.9, 0.99], nu, foreach([10^6, 10^30], lx, my(k = lx^nu, lY = lx/k, A = 1/(1 - nu));
    if (abs(log(lY) - (1 - nu)*log(lx)) > 1e-40 || abs(log(lY^(A-1)) - log(k)) > 1e-40, bad++)));
  ok("E4 log Y = (log x)^(1-nu) and (log Y)^(A-1) = k, A = 1/(1-nu)", bad == 0);
}
\\ E5 (proof of Thm 1.4) tau = min(A_- - B, 1/A_+): B - 1 + tau <= A - 1 <= 1/tau on [A_-, A_+]
{
  setrand(5); bad = 0; badc = 0;
  for (j = 1, 20000, my(B = 2 + 10*random(1.), nm = 1 - 1/B + (1/B)*random(1.), np = nm + (1 - nm)*random(1.),
      Am = 1/(1 - nm), Ap = 1/(1 - np), tau = min(Am - B, 1/Ap), nu = nm + (np - nm)*random(1.), A = 1/(1 - nu));
    if (!(B - 1 + tau <= A - 1 + 1e-40 && A - 1 <= 1/tau), bad++);
    my(tauc = Am - B + 0.1); if (B - 1 + tauc <= Am - 1, badc++));
  ok("E5 the choice of tau in the proof of Theorem 1.4 (20000 random cases)", bad == 0);
  ctl("E-c2 tau = A_- - B + 0.1 keeps B - 1 + tau <= A_- - 1", badc == 20000);
}
\\ E6 (proof of Thm 1.2) the grid: J_i cover I, B_i > 2, b_i - eps/4 >= nu - eps on J_i
{
  setrand(6); bad = 0; cnt = 0;
  for (j = 1, 2000, my(nm = 1/2 + 0.49*random(1.), np = nm + (1 - nm)*random(1.)*0.999, eps = (nm - 1/2)*random(1.)*0.999, h = eps/2);
    if (eps <= 0, next);
    for (t = 0, 50, my(nu = nm + (np - nm)*t/50, i = floor((nu - nm)/h), b = nm + i*h - h/2, Bi = 1/(1 - b));
      cnt++;
      if (!(nm + i*h <= nu && nu <= nm + (i+1)*h && nm + i*h <= np), bad++);
      if (!(Bi > 2 && b > 1/2 && b < 1 && nu > b), bad++);
      if (b - eps/4 < nu - eps - 1e-40, bad++)));
  ok(Str("E6 the cover of I in the proof of Theorem 1.2 (", cnt, " points)"), bad == 0);
  my(badc = 0); for (j = 1, 2000, my(nm = 0.6, eps = 0.05, h = eps, nu = nm + 0.999*h, b = nm - h/2); if (b - eps/4 >= nu - eps, badc++));
  ctl("E-c3 the same with h = eps (instead of eps/2) gives b_i - eps/4 >= nu - eps", badc == 2000);
}
\\ E7 (Step 7) (1 - e/8)(1 - 1/B - e/2) - e/8 >= 1 - 1/B - 3e/4, and 1 - 1/B - e/2 > 0, for B > 2, e < 1/2
{
  setrand(7); bad = 0; badc = 0;
  for (j = 1, 100000, my(B = 2 + 30*random(1.), e = random(1.)/2, t = 1 - 1/B - e/2);
    if (t <= 0 || (1 - e/8)*t - e/8 < 1 - 1/B - 3*e/4 - 1e-40, bad++);
    if ((1 - e/8)*t - e/8 >= 1 - 1/B - e/2, badc++));
  ok("E7 the exponent of Step 7 (100000 random B > 2, eps < 1/2)", bad == 0);
  ctl("E-c4 the same with 1 - 1/B - eps/2 on the right", badc == 100000);
}
\\ E8 (Prop 8.1) A(1 - sigma) = 1 - A eps/2 for sigma = 1 - 1/A + eps/2
e8b = 0; for (j = 1, 1000, my(A = 1 + 5*random(1.), e = random(1.)/A, s = 1 - 1/A + e/2); if (abs(A*(1-s) - (1 - A*e/2)) > 1e-40 || s <= 0 || s >= 1, e8b++));
ok("E8 A(1 - sigma) = 1 - A eps/2, 0 < sigma < 1 (1000 random A > 1, eps < 1/A)", e8b == 0);
\\ E9 (Remark 8.3) 1/log(1/0.71) >= 2.9; 2.9(1/2 - 2 eps) > 1 for eps <= 0.07; 15 * 9 = 135
ok("E9 1/log(1/0.71) = 2.92 >= 2.9; 2.9(1/2 - 2*0.07) > 1; 15*9 = 135", 1/log(1/0.71) >= 2.9 && 2.9*(1/2 - 2*0.07) > 1 && 15*9 == 135);
ctl("E-c5 2.9(1/2 - 2 eps) > 1 at eps = 0.1", 2.9*(1/2 - 0.2) > 1);
\\ E10 (Remark 8.5) 1 - 1/(A-1) = 2 - 1/nu; nu - (2 - 1/nu) = (1-nu)^2/nu; B = A-1 > 2 iff nu > 2/3
{
  bad = 0;
  forstep (nu = 0.51, 0.99, 0.01, my(A = 1/(1 - nu));
    if (abs((1 - 1/(A - 1)) - (2 - 1/nu)) > 1e-40 || abs(nu - (2 - 1/nu) - (1 - nu)^2/nu) > 1e-40, bad++);
    if ((A - 1 > 2) != (nu > 2/3), bad++));
  ok("E10 Remark 8.5: exponent 2 - 1/nu, gap (1-nu)^2/nu, A - 1 > 2 iff nu > 2/3", bad == 0);
}
\\ E11 (Remark 8.5) phi(n) >= sqrt(n/2) for n <= 10^6
e11b = 0; e11c = 0; for (n = 1, 10^6, my(f = eulerphi(n)); if (2*f^2 < n, e11b++); if (f^2 < n, e11c++));
ok("E11 phi(n) >= sqrt(n/2), n <= 10^6", e11b == 0);
ctl("E-c6 phi(n) >= sqrt(n), n <= 10^6", e11c == 0);

print("== F. Census recount (Section 9) for Y = 2^16, 2^20, 2^24 ==");
\\ For Y = 2^b and y = floor((log Y)^B): Dall = #{d | L_y : d <= Y}; Deven = #{d | L_y even : sqrt(Y) < d+1 <= Y};
\\ N = #{those d with d+1 prime}; M = sum S(d)/log(d+1), S(d) = 2 C2 prod_{l | d, l > 2} (l-1)/(l-2); M0 = sum 2/log(d+1).
\\ Divisors are enumerated by depth-first search with pruning; d+1 is tested with isprime (a proof, not a pseudoprime test).
C2 = prodeulerrat(1 - 1/(x - 1)^2, 1, 3);
\\ globals of the census: CY = Y, Csq = sqrt(Y), Cpp = [prime, max exponent, local factor], Cacc = counters
crec(i, d, s) = {
  Cacc[1]++;
  if (d % 2 == 0 && d + 1 > Csq,
    Cacc[2]++; Cacc[4] += 2*C2*s/log(d+1); Cacc[5] += 2/log(d+1);
    if (isprime(d + 1), Cacc[3]++));
  for (j = i, #Cpp, my(l = Cpp[j][1], t = d*l);
    if (t > CY, break);
    for (f = 1, Cpp[j][2], if (t > CY, break); crec(j + 1, t, s*Cpp[j][3]); t *= l));
}
census(b, B, drop3) = {
  my(y = floor((b*log(2))^B), P = List());
  CY = 2^b; Csq = sqrt(CY); Cacc = [0, 0, 0, 0., 0.];
  forprime (l = 2, y, if (drop3 && l == 3, next); my(e = 0, v = 1); while (v*l <= y, v *= l; e++); listput(P, [l, e, if (l > 2, (l-1)/(l-2), 1)]));
  Cpp = Vec(P);
  crec(1, 1, 1.);
  [y, Cacc[1], Cacc[2], Cacc[3], Cacc[4], Cacc[5]];
}
{
  \\ expected values: census-sieve/small.log and mid.log, and census-divisors/run1.log
  \\ bits B z Dall Deven N M M0
  expect = [[16, 1.5, 36, 2419, 1654, 493, 516.6, 367.9], [16, 2, 122, 13044, 8027, 1999, 2013.2, 1676.6],
            [16, 2.5, 409, 27652, 15847, 3574, 3610.0, 3243.9], [16, 3, 1364, 39751, 21907, 4769, 4783.6, 4449.1],
            [20, 1.5, 51, 15883, 10985, 2654, 2709.9, 1892.6], [20, 2, 192, 117225, 73505, 14630, 14663.5, 11977.9],
            [20, 2.5, 715, 295600, 173472, 31414, 31444.2, 27765.9], [20, 3, 2664, 488476, 271454, 46736, 46768.1, 43093.0],
            [24, 1.5, 67, 90425, 64678, 13050, 13161.6, 9074.5], [24, 2, 276, 984545, 627252, 103685, 104134.6, 83613.0],
            [24, 2.5, 1128, 3090879, 1823318, 274755, 275036.7, 239262.6], [24, 3, 4603, 5808855, 3269234, 465109, 465524.7, 425588.3]];
  nagree = 0; ndis = 0;
  for (i = 1, #expect, my(E = expect[i], r = census(E[1], E[2], 0), agree);
    agree = (r[1] == E[3] && r[2] == E[4] && r[3] == E[5] && r[4] == E[6] && abs(r[5] - E[7]) <= 0.06 && abs(r[6] - E[8]) <= 0.06);
    printf("   2^%d B=%.1f y=%d Dall=%d Deven=%d N=%d M=%.1f M0=%.1f N/M=%.4f N/M0=%.4f logN/logY=%.4f  %s\n", E[1], E[2], r[1], r[2], r[3], r[4], r[5], r[6],
           r[4]/r[5], r[4]/r[6], log(r[4])/(E[1]*log(2)), if(agree, "agrees with the logs", "DIFFERS"));
    if (agree, nagree++, ndis++));
  ok(Str("F1 PARI/GP recount agrees with the committed logs in all ", #expect, " rows (z, Dall, Deven, N exactly; M, M0 to 0.06)"), ndis == 0);
  \\ control: drop the prime 3 from L_y; the counts must change
  my(nchg = 0, nctl = 0);
  foreach([[16, 2], [16, 3], [20, 2], [20, 3]], v, my(r = census(v[1], v[2], 1), E = select(e -> e[1] == v[1] && e[2] == v[2], expect)[1]);
    nctl++; if (r[4] != E[6], nchg++); printf("   control 2^%d B=%.1f without the prime 3: N=%d (true %d)\n", v[1], v[2], r[4], E[6]));
  ctl("F-c1 the recount without the prime 3 still agrees with the logs", nchg == 0);
  \\ model control: M0 must be off by more than 5% in every row
  ok("F2 model M0 (no local factors) is off by more than 5% in every recounted row", prod(i = 1, #expect, abs(expect[i][6]/expect[i][8] - 1) > 0.05));
}

print("== G. Table 1: derived columns and summary claims (counts from the committed logs) ==");
{
  \\ bits B y Deven N M M0 (logs: census-divisors/run1.log, run2.log; census-sieve/small.log, mid.log, big.log); quoted N/M, N/M0, logN/logY
  T = [[20, 1.5, 51, 10985, 2654, 2709.9, 1892.6, 0.9794, 1.4023, 0.5687], [20, 2, 192, 73505, 14630, 14663.5, 11977.9, 0.9977, 1.2214, 0.6918],
       [20, 2.5, 715, 173472, 31414, 31444.2, 27765.9, 0.9990, 1.1314, 0.7470], [20, 3, 2664, 271454, 46736, 46768.1, 43093.0, 0.9993, 1.0845, 0.7756],
       [28, 1.5, 85, 362359, 63634, 63785.1, 42764.7, 0.9976, 1.4880, 0.5699], [28, 2, 376, 5227751, 743093, 743463.7, 588883.9, 0.9995, 1.2619, 0.6965],
       [28, 2.5, 1659, 18547552, 2385087, 2385827.1, 2060113.4, 0.9997, 1.1577, 0.7566], [28, 3, 7310, 37709951, 4607126, 4608344.6, 4162077.9, 0.9997, 1.1069, 0.7906],
       [32, 1.5, 104, 1820297, 279609, 279977.4, 185343.7, 0.9987, 1.5086, 0.5654], [32, 2, 491, 42341461, 5242618, 5245242.7, 4127010.2, 0.9995, 1.2703, 0.6976],
       [32, 2.5, 2317, 185698027, 20847442, 20851972.2, 17877200.4, 0.9998, 1.1661, 0.7598],
       [36, 1.5, 124, 8687661, 1196573, 1197494.0, 777542.8, 0.9992, 1.5389, 0.5608], [36, 2, 622, 334285753, 36749661, 36754337.1, 28713163.7, 0.9999, 1.2799, 0.6981],
       [36, 2.5, 3110, 1809543520, 180621691, 180625091.9, 153736381.2, 1.0000, 1.1749, 0.7619]];
  bad = 0; umax = 0; umin = 10^9; m0min = 10^9; m0max = 0;
  for (i = 1, #T, my(r = T[i], lY = r[1]*log(2), y = floor(lY^r[2]), u = lY/log(y));
    if (y != r[3], bad++; print("   y mismatch row ", i));
    if (abs(r[5]/r[6] - r[8]) > 0.00005 || abs(r[5]/r[7] - r[9]) > 0.00005 || abs(log(r[5])/lY - r[10]) > 0.00005, bad++; print("   ratio mismatch row ", i));
    umax = max(umax, u); umin = min(umin, u); m0min = min(m0min, r[5]/r[7]); m0max = max(m0max, r[5]/r[7]));
  ok("G1 floor((log Y)^B) and the quoted ratios N/M, N/M0, log N/log Y of Table 1 (14 rows)", bad == 0);
  printf("   u = log Y/log y ranges over [%.3f, %.3f]\n", umin, umax);
  ok("G2 u <= 5.2 in every row", umax <= 5.2);
  my(late = select(r -> r[1] >= 28, T), late2 = select(r -> r[1] >= 28 && r[2] >= 2, T));
  ok("G3 N/M within 0.25% of 1 from Y = 2^28 on", prod(i = 1, #late, abs(late[i][5]/late[i][6] - 1) <= 0.0025));
  ok("G4 N/M within 0.1% of 1 from Y = 2^28 on for B >= 2", prod(i = 1, #late2, abs(late2[i][5]/late2[i][6] - 1) <= 0.001));
  g5v = [T[5], T[9], T[12]];
  ok("G5 B = 1.5: N/M = 0.9976, 0.9987, 0.9992 at 2^28, 2^32, 2^36", prod(i = 1, 3, abs(g5v[i][5]/g5v[i][6] - [0.9976, 0.9987, 0.9992][i]) < 0.00005));
  printf("   N/M0 ranges over [%.4f, %.4f]\n", m0min, m0max);
  ok("G6 M0 off by 8 to 54 per cent", round(100*(m0min - 1)) == 8 && round(100*(m0max - 1)) == 54);
  ok("G7 log N/log Y > 1 - 1/B in every row", prod(i = 1, #T, log(T[i][5])/(T[i][1]*log(2)) > 1 - 1/T[i][2]));
  ctl("G-c1 N/M within 0.1% of 1 from 2^28 on for every B (B = 1.5 included)", prod(i = 1, #late, abs(late[i][5]/late[i][6] - 1) <= 0.001));
  ctl("G-c2 N/M within 0.25% of 1 already at Y = 2^20", prod(i = 1, 4, abs(T[i][5]/T[i][6] - 1) <= 0.0025));
}

print("== H. Version 2: the exponents and constants of Sections 2, 8, 9 and 10 ==");
\\ H1 Lemma 2.7: the two probabilities and the constant 61
{
  my(pb = (3/2)/(18*0.2999), pf = 1/(61*0.2999), pf60 = 1/(60*0.2999));
  printf("   bad tuples <= %.6f, forbidden set <= %.6f, sum %.6f (1/3 = %.6f); with 60: %.6f\n", pb, pf, pb + pf, 1/3., pb + pf60);
  ok("H1 Lemma 2.7: (3/2)/(18*0.2999) = 0.2778..., 1/(61*0.2999) = 0.0546..., sum 0.3325... < 1/3",
     abs(pb - 0.2778) < 0.0001 && abs(pf - 0.0546) < 0.0001 && abs(pb + pf - 0.3325) < 0.0001 && pb + pf < 1/3);
  ctl("H-c1 Lemma 2.7 with 60 in place of 61 (the sum stays below 1/3)", pb + pf60 < 1/3);
}
\\ H2 Theorem 1.3: the fixed parameters delta = 0.2844, gamma = 1/100
{
  my(d = 0.2844, g = 1/100);
  ok("H2 delta = 0.2844 > 15/(32 sqrt e) = 0.28431...; delta < 1/2 - 2 gamma; 2/(1-4 gamma) = 2.083... < 1/delta = 3.516...",
     d > 15/(32*sqrt(exp(1))) && abs(15/(32*sqrt(exp(1))) - 0.28431) < 0.00001 && d < 1/2 - 2*g
     && abs(2/(1-4*g) - 2.0833) < 0.0001 && abs(1/d - 3.5162) < 0.0001 && 2/(1-4*g) < 1/d);
  ctl("H-c2 the interval for c2 is non-empty with delta = 1/2 (the level-1/2 controller)", 2/(1-4*g) < 1/(1/2));
}
\\ H3 Theorem 1.3: grid over the constraints (8.1) (with theta = 0.4999); sup of theta(1 - (1-nu)/mu)
thm3grid(nu) = {
  my(d = 0.2844, g = 1/100, th = 0.4999, best = -1);
  forstep (mu = 0.001, 0.999, 0.001,
    if (!(1 - nu < mu && mu < nu), next);
    \\ nu' just above max(mu, 1 - nu); c2 in (2 nu'/(1-4g), nu'/d) is non-empty iff 2/(1-4g) < 1/d (true)
    my(nup = max(mu, 1 - nu) + 0.0005);
    if (!(nup < nu), next);
    my(c2lo = 2*nup/(1 - 4*g), c2hi = nup/d);
    if (!(c2lo < c2hi), next);
    my(c2 = (c2lo + c2hi)/2);
    \\ the derived requirements used in the proof: c2*d < nu', c2 > 2 mu, nu' < c2 (1/2 - 2 g)
    if (!(c2*d < nup && c2 > 2*mu && nup < c2*(1/2 - 2*g)), next);
    best = max(best, th*(1 - (1 - nu)/mu)));
  best;
}
{
  my(bad = 0, out = List());
  foreach([0.55, 0.6, 0.7, 0.8, 0.9, 0.95], nu, my(v = thm3grid(nu), f = 1 - 1/(2*nu));
    listput(out, [nu, v, f]); if (v > f + 1e-12 || v < f - 0.01, bad++));
  for (i = 1, #out, printf("   Thm 1.3: nu = %.2f  grid best %.5f  1 - 1/(2nu) = %.5f\n", out[i][1], out[i][2], out[i][3]));
  ok("H3 Theorem 1.3: the grid over (8.1) approaches 1 - 1/(2 nu) from below (six values of nu)", bad == 0);
  ctl("H-c3 Theorem 1.3's constraints admit parameters at nu = 0.45", thm3grid(0.45) > -1);
}
\\ H4 Theorem 1.6: closed forms, and a grid over the constraints (8.2)
cth(th, nu) = if (nu >= 1/(2*th), th*nu, th - (1 - nu)/(2*nu));
thm6grid(th, nu) = {
  my(best = -1);
  foreach([2*th/(2*th - 1) + 0.002, 2*th/(2*th - 1) + 0.02], B2,
    forstep (mu = 0.002, 0.999, 0.002,
      if (!(1 - nu < mu && mu < min(1, 2*th*nu) && mu/B2 < 1 - nu), next);
      my(nup = mu*(1 - 1/B2) + 0.0005);
      if (!(nup < nu && nup + mu/B2 < 1), next);
      my(B1 = mu/(1 - nu) - 0.0005);
      if (!(B1 > 1), next);
      best = max(best, th*(1 - 1/B1))));
  best;
}
{
  my(bad = 0, cont = 0, out = List());
  foreach([0.6, 0.75, 0.9], th,
    if (abs(cth(th, 1/(2*th)) - 1/2) > 1e-30 || abs(th - (1 - 1/(2*th))/(2/(2*th)) - 1/2) > 1e-30, cont++);
    if (abs(cth(th, 1/(1 + 2*th))) > 1e-30, cont++);
    my(lo = 1/(1 + 2*th), hi = 1/(2*th));
    foreach([lo + (hi - lo)/4, lo + (hi - lo)/2, lo + 3*(hi - lo)/4, hi], nu,
      my(v = thm6grid(th, nu), f = cth(th, nu)); listput(out, [th, nu, v, f]);
      if (v > f + 1e-12 || v < f - 0.012, bad++)));
  for (i = 1, #out, printf("   Thm 1.6 (two scales): theta = %.2f nu = %.4f grid best %.5f c_theta = %.5f\n", out[i][1], out[i][2], out[i][3], out[i][4]));
  ok("H4a c_theta is continuous at 1/(2 theta) (value 1/2) and vanishes at 1/(1 + 2 theta)", cont == 0);
  ok("H4b Theorem 1.6 (two scales): the grid over (8.2) approaches c_theta from below (12 cases)", bad == 0);
  ctl("H-c4 the constraints (8.2) admit parameters at nu = 1/(1 + 2 theta) - 0.01 (theta = 0.75)", thm6grid(0.75, 1/(1 + 2*0.75) - 0.01) > -1);
}
\\ H5 Lemma 8.4 / branch 1: theta(1 - 1/B) > 1/2 with B < A = 1/(1 - nu) is possible iff nu > 1/(2 theta); sup = theta nu
{
  my(bad = 0);
  foreach([0.6, 0.75, 0.9], th, forstep (nu = 0.51, 0.99, 0.01,
    my(A = 1/(1 - nu), feas = th*(1 - 1/A) > 1/2);
    if (feas != (nu > 1/(2*th)), bad++);
    if (feas && A <= 2*th/(2*th - 1), bad++);
    \\ the B used is in (2 theta/(2 theta - 1), A), and every such B exceeds 2 theta (Lemma 5.6 applies)
    if (feas && !(2*th/(2*th - 1) > 2*th), bad++)));
  ok("H5 branch 1 of Theorem 1.6: feasible iff nu > 1/(2 theta); its B exceed 2 theta/(2 theta - 1) > 2 theta", bad == 0);
}
\\ H6 the range of Lemma 5.6: branch-2 passengers can have B1 < 2 theta (Lemma 5.6, as stated, does not apply there)
{
  my(th = 0.9, nu = 0.45, mu = min(1, 2*th*nu) - 0.001, B1 = mu/(1 - nu));
  printf("   theta = %.2f nu = %.2f: passengers' B1 < %.4f, 2 theta = %.2f\n", th, nu, B1, 2*th);
  ctl("H-c5 the passengers of branch 2 always have B1 > 2 theta (so that Lemma 5.6, as stated, would apply to them)", B1 > 2*th);
}
\\ H7 Theorem 1.8: grid over (8.3)
thm8grid(nu) = {
  my(best = -1);
  foreach([2.002, 2.02], B2,
    forstep (mu = 0.002, 0.999, 0.002,
      if (!(1 - nu < mu && mu < 2*nu && mu/B2 < 1 - nu), next);
      my(nup = mu*(1 - 1/B2) + 0.0005);
      if (!(nup < nu && nup + mu/B2 < 1), next);
      my(B1 = mu/(1 - nu) - 0.0005);
      if (!(B1 > 1), next);
      best = max(best, 1 - 1/B1)));
  best;
}
{
  my(bad = 0, out = List());
  foreach([0.35, 0.4, 0.45, 0.5], nu, my(v = thm8grid(nu), f = (3*nu - 1)/(2*nu));
    listput(out, [nu, v, f]); if (v > f + 1e-12 || v < f - 0.012, bad++));
  for (i = 1, #out, printf("   Thm 1.8: nu = %.2f grid best %.5f (3nu-1)/(2nu) = %.5f\n", out[i][1], out[i][2], out[i][3]));
  ok("H7 Theorem 1.8: the grid over (8.3) approaches (3 nu - 1)/(2 nu) from below (four values)", bad == 0);
  ctl("H-c6 the constraints (8.3) admit parameters at nu = 0.33 < 1/3", thm8grid(0.33) > -1);
}
\\ H8 Theorem 1.9: the balance; grid min over (s, t) of the largest exponent equals 2/(3 - nu)
{
  my(bad = 0, badg = 0, out = List());
  foreach([1/100, 1/4, 1/2, 3/4, 95/100], nu,
    my(s = (1 - nu)/(3 - nu), t = (1 + nu)/(3 - nu), e = 2/(3 - nu));
    if (1 - s != e || t + s != e || 1 - t + nu*(t + s) != e || !(t < e), bad++);
    my(best = 10);
    for (i = 1, 400, for (j = 1, 400, my(ss = i/400., tt = j/400.);
      if (ss + tt >= 1, next);
      best = min(best, vecmax([tt, 1 - ss, tt + ss, 1 - tt + nu*(tt + ss)]))));
    listput(out, [nu, best, e]); if (best < e - 1e-9 || best > e + 0.005, badg++));
  for (i = 1, #out, printf("   Thm 1.9: nu = %.2f grid min %.5f 2/(3-nu) = %.5f\n", out[i][1], out[i][2], out[i][3]));
  ok("H8a Theorem 1.9: 1 - s = t + s = 1 - t + nu(t + s) = 2/(3 - nu) exactly (five rational nu)", bad == 0);
  ok("H8b Theorem 1.9: no grid choice of (s, t) beats 2/(3 - nu)", badg == 0);
  \\ control: with the trivial bound sum 1/lambda(m) <= X' (sigma = 1) there is no saving
  my(best1 = 10); for (i = 1, 400, for (j = 1, 400, my(ss = i/400., tt = j/400.); if (ss + tt >= 1, next);
    best1 = min(best1, vecmax([tt, 1 - ss, tt + ss, 1 - tt + (tt + ss)]))));
  ctl("H-c7 the same balance with sigma = 1 (no Rankin bound) gives an exponent below 1", best1 < 0.999);
  ok("H8c values: 2/(3 - 1/2) = 0.8; 1 - 1/1.4 = 0.286; 1 - 1/1.8 = 0.444", 2/(3 - 1/2) == 4/5
     && abs(1 - 1/1.4 - 0.286) < 0.0005 && abs(1 - 1/1.8 - 0.444) < 0.0005);
}
\\ H9 Remark 10.6: the Rankin threshold equals the exponent of Theorem 1.8; and 3/4 * 1/4 = 3/16
{
  my(bad = 0);
  forstep (nu = 0.34, 0.5, 0.01, my(sig = (3*nu - 1)/(2*nu));
    if (abs(nu + 2*nu*(1 - sig) - 1) > 1e-30, bad++));
  ok("H9 Remark 10.6: nu + 2 nu (1 - sigma) = 1 exactly at sigma = (3 nu - 1)/(2 nu); (3/4)(1/4) = 3/16", bad == 0 && 3/4*1/4 == 3/16);
}
\\ H10 Lemma 5.6: 1 - theta/B > 1/2 for B > 2 theta; 5/16 >= 1/5 (the constants of its proof)
{
  my(bad = 0);
  forstep (th = 0.51, 0.99, 0.01, forstep (B = 2*th + 0.001, 2*th + 5, 0.05, if (1 - th/B <= 1/2, bad++)));
  ok("H10 Lemma 5.6: 1 - theta/B > 1/2 for B > 2 theta (grid); (3/8)(5/6) = 5/16 >= 1/5", bad == 0 && 3/8*5/6 == 5/16 && 5/16 >= 1/5);
}

\\ sentinel: an error inside a group makes GP skip the rest of that group; the counts below would then be short
ok("Z every check of groups A-H ran (60 checks, 24 controls before this line)", npass + nfail == 60 && ncontrol == 24);
print("== summary ==");
print("checks: ", npass, " pass, ", nfail, " fail; controls: ", ncontrol - ncontrolbad, " of ", ncontrol, " fail as required");
print("total failures: ", nfail + ncontrolbad);
