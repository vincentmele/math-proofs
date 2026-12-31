\\ Numerical checks for the correction note to Granville--Koukoulopoulos (GK),
\\ Ramanujan J. 49 (2019) 287-319, Theorem 9 and Corollary 8.
\\ Run (PARI/GP 2.19.1):  gp -q checks.gp < /dev/null > checks.log
\\ Every identity checked here also has a written proof in manuscript.tex; the checks are one tool, run once.
default(realprecision, 60);
print("PARI/GP version ", version(), ", realprecision ", default(realprecision));

\\ 1/Gamma as an entire function (reflection formula on the left half-plane).
rgam(z) = if(real(z) > 1/2, 1/gamma(z), sin(Pi*z)*gamma(1-z)/Pi);

\\ ---------------------------------------------------------------------------------------------
\\ A. The finite-part Beta identity (Lemma 4.2 of the note):
\\    (1/Gamma(al)) * [ FP int_0^{1/2} (1-u)^(al-1) u^(-a-1) du + FP int_0^{1/2} (1-u)^(-a-1) u^(al-1) du ]
\\      = Gamma(-a)/Gamma(al-a),        for a not an integer (Re a = A > 0), al not in Z_{<=0}.
\\ Method Q: quadrature after subtracting Taylor terms (J+1 terms in the first integral, L in the second),
\\           exactly as in the proofs of Lemmas 4.3 and 4.4.
\\ Method S: termwise series (all Taylor terms; geometric convergence since u <= 1/2).
\\ ---------------------------------------------------------------------------------------------
\\ The Taylor remainder r(u) is evaluated directly for u >= 1/8 and by its power series (120 terms, error
\\ < 8^(-120)) for u < 1/8, to avoid cancellation at the quadrature nodes very close to 0.
Q1(al, a) = {
  my(J = floor(real(a)), r, f);
  r = (u -> if(u < 1/8, sum(i = J+1, J+120, binomial(al-1, i)*(-u)^i),
                        (1-u)^(al-1) - sum(i = 0, J, binomial(al-1, i)*(-u)^i)));
  f = (u -> r(u) * u^(-a-1));
  intnum(u = 0, 1/2, f(u)) + sum(i = 0, J, binomial(al-1, i)*(-1)^i*(1/2)^(i-a)/(i-a));
}
Q2(al, a) = {
  my(L = max(0, ceil(1 - real(al))), r, f);
  r = (u -> if(u < 1/8, sum(l = L, L+119, binomial(a+l, l)*u^l),
                        (1-u)^(-a-1) - sum(l = 0, L-1, binomial(a+l, l)*u^l)));
  f = (u -> r(u) * u^(al-1));
  intnum(u = 0, 1/2, f(u)) + sum(l = 0, L-1, binomial(a+l, l)*(1/2)^(al+l)/(al+l));
}
S1(al, a) = sum(i = 0, 400, binomial(al-1, i)*(-1)^i*(1/2)^(i-a)/(i-a));
S2(al, a) = sum(l = 0, 400, binomial(a+l, l)*(1/2)^(al+l)/(al+l));
target(al, a) = gamma(-a)*rgam(al-a);

\\ test pairs [al, a]: a = A or A - i*tau (Re a = A not an integer); range A > |al| - Re al checked below
pairs = [[1/2, 1/2], [3/2, 3/2], [1/2, 3/2], [-1/2, 3/2], [3/2, 5/2], [5/2, 5/2], \
         [3/4, 1/2], [1, 13/10], [2, 7/10], [-3/10, 8/5], [1/2 + 3/10*I, 6/5], [I, 3/2], \
         [1/2, 1/2 - I], [3/2, 3/2 - I], [1/2, 3/2 + 2*I], [-1/2, 3/2 - I/2]];
print("\nA. finite-part Beta identity: rgam(al)*(Q1+Q2) and rgam(al)*(S1+S2) against Gamma(-a)/Gamma(al-a)");
maxQ = 0; maxS = 0; maxQS = 0;
{
for (k = 1, #pairs,
  my(al = pairs[k][1], a = pairs[k][2], q, s, t, inr);
  inr = (real(a) > abs(al) - real(al));
  q = rgam(al)*(Q1(al, a) + Q2(al, a));
  s = rgam(al)*(S1(al, a) + S2(al, a));
  t = target(al, a);
  maxQ = max(maxQ, abs(q - t)); maxS = max(maxS, abs(s - t)); maxQS = max(maxQS, abs(q - s));
  printf("  al=%-14s a=%-14s in-range=%d  target=%-28s |Q-target|=%.2e |S-target|=%.2e\n",
         Str(al), Str(a), inr, Str(precision(t, 12)), abs(q - t), abs(s - t));
);
}
printf("  max |Q-target| = %.2e, max |S-target| = %.2e, max |Q-S| = %.2e over %d pairs\n", maxQ, maxS, maxQS, #pairs);

\\ ---------------------------------------------------------------------------------------------
\\ B. Corner points: Gamma(-A)/Gamma(al-A) vanishes iff al - A in Z_{<=0} (A not an integer).
\\    The oscillating constants C_{+-} = Gamma(-A +- i tau)/Gamma(al - A +- i tau) do not vanish (tau != 0).
\\ ---------------------------------------------------------------------------------------------
print("\nB. corner values (A not an integer, al = A - n) and the oscillating constants, tau = 1");
{
forstep (A2 = 1, 9, 2,
  my(A = A2/2);
  for (n = 0, 4,
    my(al = A - n, inr = (A > abs(al) - al), c0, cp);
    if (!inr, next);
    c0 = gamma(-A)*rgam(al - A);
    cp = gamma(-A + I)*rgam(al - A + I);
    printf("  (al, A) = (%5s, %4s): Gamma(-A)/Gamma(al-A) = %.3e   |C_+| = |Gamma(-A+i)/Gamma(-n+i)| = %.6f\n",
           Str(al), Str(A), abs(c0), abs(cp));
  )
);
}
print("  control (not a corner): (3/4, 1/2): |Gamma(-A)/Gamma(al-A)| = ", precision(abs(target(3/4, 1/2)), 15));

\\ ---------------------------------------------------------------------------------------------
\\ C. Must-fail controls for the value of gamma/lambda_0.
\\  (i) GK's printed bracket (p. 317), with lambda_0 factored out of both terms and the hyperbola parameter th:
\\      (1/Gamma(al)) [ sum_l binom(A+l,l) th^(al+l)/(al+l) - sum_{i<=J} Gamma(-al+i+1)/(Gamma(-al+1) i!) 2^(A-i)/(A-i) ]\n\\      (computed with Gamma(-al+i+1)/(Gamma(-al+1) i!) = (-1)^i binom(al-1, i), which is the same number and has no poles)
\\  (ii) the constant Gamma(-A) without the factor 1/Gamma(al-A).
\\  Both must differ from Gamma(-A)/Gamma(al-A); (i) must also be nonzero at the corner points.
\\ ---------------------------------------------------------------------------------------------
printed(al, A, th) = {
  my(J = floor(A));
  rgam(al)*( sum(l = 0, 400, binomial(A+l, l)*th^(al+l)/(al+l))
           - sum(i = 0, J, (-1)^i*binomial(al-1, i)*2^(A-i)/(A-i)) );
}
print("\nC. must-fail controls (real pairs of A only)");
{
for (k = 1, #pairs,
  my(al = pairs[k][1], a = pairs[k][2], t, p5, p4, ng);
  if (imag(a) != 0 || imag(al) != 0 || al == 1, next);
  t = target(al, a); p5 = printed(al, a, 1/2); p4 = printed(al, a, 2/5); ng = gamma(-a);
  printf("  (al, A) = (%5s, %4s): target %+.6f  printed(th=1/2) %+.6f  printed(th=2/5) %+.6f  Gamma(-A) %+.6f\n",
         Str(al), Str(a), real(t), real(p5), real(p4), real(ng));
);
}
print("  (al = 1 is left out: there the binomial series in the second sum terminates and the printed bracket at th = 1/2 is correct.)");

\\ ---------------------------------------------------------------------------------------------
\\ D. The kernel phi_n(t) = n! (-t)^(-n) (e^(-t) - sum_{k<n} (-t)^k/k!) = sum_{m>=0} n! (-t)^m/(m+n)!
\\    of the proof of Theorem 1.1: |phi_n(t) - 1| <= c t on (0,1] and |phi_n(t)| <= c/t on [1, oo).
\\ ---------------------------------------------------------------------------------------------
phi(n, t) = if(t < 1, suminf(m = 0, n!*(-t)^m/(m+n)!), n!*(-t)^(-n)*(if(t < 10^4, exp(-t), 0) - sum(k = 0, n-1, (-t)^k/k!)));
\\ (for t >= 10^4 the term e^(-t) < 10^(-4000) is dropped)
print("\nD. kernel phi_n: sup over a grid of |phi_n(t)-1|/t (0<t<=1) and of t|phi_n(t)| (t>=1)");
{
for (n = 0, 4,
  my(s1 = 0, s2 = 0, e = 0);
  for (j = 1, 400, my(t = j/400.); s1 = max(s1, abs(phi(n, t) - 1)/t));
  for (j = 0, 400, my(t = 10^(j/40.)); s2 = max(s2, t*abs(phi(n, t))));
  for (j = 1, 20, my(t = j/20.); e = max(e, abs(suminf(m = 0, n!*(-t)^m/(m+n)!) - n!*(-t)^(-n)*(exp(-t) - sum(k = 0, n-1, (-t)^k/k!)))));
  printf("  n=%d: sup|phi-1|/t = %.4f  sup t|phi| (1<=t<=1e10) = %.4f  |series - closed form| on (0,1] = %.1e\n", n, s1, s2, e);
);
}

\\ ---------------------------------------------------------------------------------------------
\\ E. The mechanism of Theorem 1.1(a): H(w) = int_1^oo h(u) phi_n(w u) du/u.
\\    h = 1 (a remainder (gamma+o(1)) x (log x)^(al-1-A) with gamma = 1): H(w) - log(1/w) stays bounded, so H is unbounded.
\\    h = cos(tau log u) (the oscillating construction): H(w) stays bounded.
\\ ---------------------------------------------------------------------------------------------
Hw(n, w, h) = intnum(v = 0, log(1/w) + 60, h(v)*phi(n, w*exp(v)));    \\ u = e^v; the tail v > log(1/w)+60 is < e^(-59)
print("\nE. H(w) for h = 1 and for h = cos(log u), n = 0, 1, 2");
{
for (n = 0, 2,
  for (j = 1, 5,
    my(w = 10.^(-2*j), H1, Hc);
    H1 = Hw(n, w, v -> 1);
    Hc = Hw(n, w, v -> cos(v));
    printf("  n=%d w=1e-%02d: H(h=1) = %9.4f  H(h=1) - log(1/w) = %+.4f   H(h=cos) = %+.4f\n", n, 2*j, H1, H1 - log(1/w), Hc);
  )
);
}
print("\ndone");
