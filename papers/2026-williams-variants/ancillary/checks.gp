\\ Checks of every explicit number and local claim of the paper (tex/manuscript.tex).
\\ Run: gp -q checks.gp < /dev/null > checks.log      (PARI/GP 2.19.1)
\\ No search for Williams numbers or for numbers of any other kind is made: only given numbers are verified,
\\ and local (residue-class) statements are checked on residues or on small primes.
\\ Each group ends with a control that must FAIL; its outcome is printed as "control fails: 1".

print("PARI/GP version: ", version());
ok(name, b) = print(if(b, "PASS  ", "FAIL  "), name);
ctrl(name, b) = print("control (must fail) ", name, ": control fails: ", if(b, 0, 1));

\\ ---------- definitions ----------
pf(n) = factor(n)[,1]~;
issqf(n) = issquarefree(n);
iscomp(n) = n > 1 && !isprime(n);
isS(n)   = issqf(n) && iscomp(n) && vecmin(apply(p -> (n - p) % (p^2-1) == 0, pf(n)));
isRig(w) = issqf(w) && iscomp(w) && vecmin(apply(p -> (w - 1) % (p^2-1) == 0, pf(w)));
issC(N)  = issqf(N) && iscomp(N) && vecmin(apply(p -> (N-1) % (p-1) == 0 && (N-1) % (p+1) == 0, pf(N)));
isQ2(n)  = issqf(n) && iscomp(n) && vecmin(apply(p -> (n^2 - 1) % (p^2-1) == 0, pf(n)));
isW(n)   = n % 2 == 1 && issqf(n) && iscomp(n) && vecmin(apply(p -> (n-1) % (p-1) == 0 && (n+1) % (p+1) == 0, pf(n)));
\\ Korselt: squarefree composite with p-1 | n-1
isCar(n) = issqf(n) && iscomp(n) && vecmin(apply(p -> (n-1) % (p-1) == 0, pf(n)));
\\ Howe order 2 (Theorem 1 at m = 2): squarefree composite, n = p^i mod p^r - 1 for r = 1, 2
howe2(n) = issqf(n) && iscomp(n) && vecmin(apply(p -> (n % (p-1) == 1 % (p-1)) && (n % (p^2-1) == 1 || n % (p^2-1) == p), pf(n)));

print("\n== Group 1: the three separating examples (Proposition 2.8) ==");
n1 = 8569; ok("8569 = 11*19*41", factor(n1) == [11,1;19,1;41,1]);
ok("8569 is a Q2-number", isQ2(n1));
ok("10 does not divide 8568", 8568 % 10 != 0);
ok("2^8569 = 6 mod 11 (so 11 does not divide 2^8569 - 2)", Mod(2,11)^8569 == Mod(6,11));
ok("8569 is not Carmichael (2^n != 2 mod n)", Mod(2,n1)^n1 != Mod(2,n1));
print("   2^8569 mod 8569 = ", lift(Mod(2,n1)^n1));
ok("8569^2-1 = 73427760 (the number printed in the proof of Proposition 2.8(a)) is divisible by 120, 360 and 1680", 8569^2-1 == 73427760 && 73427760 % 120 == 0 && 73427760 % 360 == 0 && 73427760 % 1680 == 0 && 11^2-1 == 120 && 19^2-1 == 360 && 41^2-1 == 1680);
ok("8569 is not a Williams number", !isW(n1));
ok("8569 is not of order two", !howe2(n1));
N2 = 582920080863121; ok("582920080863121 = 41*53*79*103*239*271*509", factor(N2)[,1]~ == [41,53,79,103,239,271,509] && vecmax(factor(N2)[,2]) == 1);
ok("582920080863121 is super-Carmichael", issC(N2));
ok("582920080863121 is not rigid", !isRig(N2));
print("   primes p | N2 with p^2-1 not dividing N2-1: ", select(p -> (N2-1) % (p^2-1) != 0, pf(N2)));
ok("(N2 - 1) mod 6240 = 3120", (N2-1) % 6240 == 3120 && 79^2-1 == 6240);
ok("582920080863121 is Carmichael", isCar(N2));
ok("582920080863121 is not Carmichael of order two", !howe2(N2));
w3 = 443372888629441; ok("443372888629441 = 17*31*41*43*89*97*167*331", factor(w3)[,1]~ == [17,31,41,43,89,97,167,331] && vecmax(factor(w3)[,2]) == 1);
ok("443372888629441 is rigid of order two", isRig(w3));
ok("443372888629441 is super-Carmichael, Carmichael, order two, Q2", issC(w3) && isCar(w3) && howe2(w3) && isQ2(w3));
ok("w3 = 1 mod 12 and N2 = 1 mod 12", w3 % 12 == 1 && N2 % 12 == 1);
\\ control: a wrong factorisation must be caught
ctrl("8569 = 11*19*43", factor(8569) == [11,1;19,1;43,1]);
ctrl("582920080863121 rigid", isRig(N2));
ctrl("8569^2-1 = 73428760 (misprint) and 120 | 73428760", 8569^2-1 == 73428760 || 73428760 % 120 == 0);

print("\n== Group 2: the two residues (Lemma 2.5) and Howe's condition at p (Theorem 3.3(a)) ==");
\\ (n, p) pairs of the statement sheet: (65,5) type T, (125,5) and (679,7) type S
tr(n,p) = [ (n-1)%(p-1)==0 && (n+1)%(p+1)==0, n % (p^2-1)];
ok("(65,5): Williams at 5, residue 17 = 5 + 12 (type T)", tr(65,5) == [1, 17]);
ok("(125,5): Williams at 5, residue 5 (type S)", tr(125,5) == [1, 5]);
ok("(679,7): Williams at 7, residue 7 (type S)", 679 % 7 == 0 && tr(679,7) == [1, 7]);
\\ every residue r mod p^2-1 with r = 1 mod p-1, r = -1 mod p+1 is p or p + (p^2-1)/2; Howe holds only at p
bad = 0; cnt = 0;
forprime(p = 3, 1000, D = p^2-1; for(r = 0, D-1, if(r % (p-1) == 1 % (p-1) && (r+1) % (p+1) == 0, cnt++; \
  if(r != p && r != p + D/2, bad++); if((r == 1 || r == p) != (r == p), bad++))));
ok(Str("Williams residues are exactly {p, p+(p^2-1)/2}, Howe only at p; primes 3..1000, residues found ", cnt), bad == 0 && cnt == 2*(primepi(1000)-1));
bad2 = 0; forprime(p = 3, 1000, D = p^2-1; if(!(p < D/2 + p && p + D/2 < D), bad2++)); ok("p + (p^2-1)/2 < p^2 - 1 for 3 <= p < 1000", bad2 == 0);
ctrl("second residue is p^2-1-p at (65,5)", 65 % 24 == 24 - 5);

print("\n== Group 3: residues mod 8, 12, 24, 48 used in the proofs ==");
ok("p = 11 mod 24 => v2(p^2-1) = 3 and 24 | p^2-1 (all such p < 10^5)", \
  vecmin(apply(p -> valuation(p^2-1,2) == 3 && (p^2-1) % 24 == 0, select(p -> p % 24 == 11, primes(primepi(10^5))))));
ok("p = 23 mod 24 => v2(p^2-1) >= 4 and 48 | p^2-1 (all such p < 10^5)", \
  vecmin(apply(p -> valuation(p^2-1,2) >= 4 && (p^2-1) % 48 == 0, select(p -> p % 24 == 23, primes(primepi(10^5))))));
ok("11^k = 1 mod 24 iff k even (k = 0..20)", vecmin(vector(21, k, (Mod(11,24)^(k-1) == 1) == ((k-1) % 2 == 0))));
ok("23*11^k = 23 mod 24 iff k even (k = 0..20)", vecmin(vector(21, k, (Mod(23,24)*Mod(11,24)^(k-1) == 23) == ((k-1) % 2 == 0))));
ok("x = 7 mod 8 and p = 3 mod 8: x != p mod 8 (type T at p)", 7 % 8 != 3);
ok("every unit u mod 12 with u != 1 has u^2 = 1 and u^k = u iff k odd", vecmin(apply(u -> vecmin(vector(10, k, (Mod(u,12)^k == u) == (k % 2 == 1))), [5,7,11])));
ok("units mod 4: (-1)^k = -1 iff k odd; units mod 3: 2^k = 2 iff k odd", vecmin(vector(10,k,(Mod(-1,4)^k==-1)==(k%2==1) && (Mod(2,3)^k==2)==(k%2==1))));
ok("35 mod 48 is 3 mod 8, 2 mod 3, 11 mod 24", 35 % 8 == 3 && 35 % 3 == 2 && 35 % 24 == 11);
ok("83 mod 240: 35 mod 48 and 3 mod 5, and 3^2 = -1 mod 5", 83 % 48 == 35 && 83 % 5 == 3 && (9+1) % 5 == 0);
ctrl("p = 11 mod 24 => 16 | p^2-1", vecmin(apply(p -> (p^2-1) % 16 == 0, select(p -> p % 24 == 11, primes(200)))));

print("\n== Group 4: sign patterns (Proposition 2.9) on residue classes mod 48 ==");
\\ multisets of k unit classes c mod 48; n = prod c mod 48; condition at each c: n = e1 mod gcd(c-1,48), n = e2 mod gcd(c+1,48)
units48 = select(c -> gcd(c,48) == 1, vector(48, i, i-1));
surv(e1, e2, k) = {my(L = List()); forvec(v = vector(k, i, [1, #units48]), my(cs = vector(k, i, units48[v[i]]), n = prod(i = 1, k, cs[i]) % 48);
  if(vecmin(apply(c -> (n - e1) % gcd(c-1,48) == 0 && (n - e2) % gcd(c+1,48) == 0, cs)), listput(L, [cs, n])), 1); Vec(L)};
r1 = 1; r2 = 1; r3 = 1; r4 = 1; tot = vector(4);
{for(k = 2, 5,
  S = surv(-1, 1, k); tot[1] += #S; foreach(S, s, if(!(k % 2 == 0 && s[2] % 12 == 1 && vecmin(apply(c -> c % 12 == 11, s[1]))), r1 = 0));
  S = surv(-1, -1, k); tot[2] += #S; foreach(S, s, if(s[2] % 12 != 11, r2 = 0));
  S = surv(1, -1, k); tot[3] += #S; foreach(S, s, if(!vecmin(apply(c -> c % 12 == s[2] % 12, s[1])), r3 = 0); if(s[2] % 12 != 1 && k % 2 == 0, r3 = 0));
  S = surv(1, 1, k); tot[4] += #S; foreach(S, s, if(s[2] % 12 != 1, r4 = 0)));}
print("   surviving multisets k = 2..5: (-1,1) ", tot[1], ", (-1,-1) ", tot[2], ", (1,-1) ", tot[3], ", (1,1) ", tot[4]);
ok("(-1,1): k even, n = 1 mod 12, every c = 11 mod 12", r1 && tot[1] > 0);
ok("(-1,-1): n = 11 mod 12", r2 && tot[2] > 0);
ok("(1,-1): every c = n mod 12; k even only if n = 1 mod 12", r3 && tot[3] > 0);
ok("(1,1): n = 1 mod 12", r4 && tot[4] > 0);
odd2 = 0; ev2 = 0; for(k = 2, 5, foreach(surv(-1,-1,k), s, if(k % 2, odd2++, ev2++)));
print("   (-1,-1) survivors with k odd / even: ", odd2, " / ", ev2);
ctrl("(-1,-1) forces k odd", ev2 == 0);

print("\n== Group 5: 2-adic types (Proposition 3.1, Theorems 3.2, 3.3) on 2-adic residues ==");
\\ tuples of odd residues x_i mod 2^7 with x_i = s mod 4; n = prod x_i mod 2^9; 2-part of Williams at x:
\\ 2^(e_x) | n - x where e_x = v2(x - s) (= v2((x^2-1)/2)); type S iff 2^(e_x+1) | n - x. Levels capped at 5, f at most 6.
A = 2^7;
tw(s, k) = {my(R = List(), xs = select(x -> x % 4 == (s % 4 + 4) % 4 && valuation(x - s, 2) <= 5, vector(A/2, i, 2*i-1)));
  forvec(v = vector(k, i, [1, #xs]), my(x = vector(k, i, xs[v[i]]), n = prod(i = 1, k, x[i]) % A, f = valuation(n - s, 2), e = vector(k, i, valuation(x[i] - s, 2)));
    if(n != s % A && f <= 6 && vecmin(vector(k, i, (n - x[i]) % 2^e[i] == 0)), listput(R, [x, n, f, e])), 1); Vec(R)};
bad = 0; nt = 0; mixedS = 0;
{for(si = 1, 2, s = [1,-1][si]; for(k = 2, 4, foreach(tw(s, k), t, nt++; my(x = t[1], n = t[2], f = t[3], e = t[4], S = vector(k, i, (n - x[i]) % 2^(e[i]+1) == 0));
  \\ Prop 3.1: type S iff e = f; Thm 3.2(a): e <= f
  for(i = 1, k, if(S[i] != (e[i] == f) || e[i] > f || e[i] < 2, bad++));
  \\ Thm 3.2(c): equal levels => (all S iff k odd), (all T iff k even)
  if(#Set(e) == 1, if(vecmin(S) != (k % 2), bad++); if((vecmax(S) == 0) != (k % 2 == 0), bad++));
  \\ Thm 3.2(d): least level occupied an even number of times when levels differ
  if(#Set(e) > 1, my(e0 = vecmin(e)); if(#select(y -> y == e0, e) % 2, bad++); if(vecmax(S), mixedS++));
  \\ Thm 3.2(e) (2-adic half): s = -1 => k odd
  if(s == -1 && k % 2 == 0, bad++);
  \\ Thm 3.3(c): n = 3, 5 mod 8 => all S
  if((n % 8 == 3 || n % 8 == 5) && !vecmin(S), bad++))));}
print("   locally Williams 2-adic tuples checked (k = 2..4, s = +-1): ", nt, "; mixed-level tuples with a type-S prime: ", mixedS);
ok("type rule, levels, equal-level parity, least level even, s = -1 => k odd, n = 3,5 mod 8 => S-number", bad == 0 && nt > 0);
\\ control: "type S iff e_p = f - 1" must fail
cbad = 0; for(k = 2, 3, foreach(tw(1, k), t, my(x = t[1], n = t[2], f = t[3], e = t[4]); for(i = 1, k, if(((n - x[i]) % 2^(e[i]+1) == 0) != (e[i] == f - 1), cbad++))));
ctrl("type S iff e_p = f - 1", cbad == 0);

print("\n== Group 6: matrix form and trace form (Theorems 4.1, 4.2), all A in M_2(Z/n), 2 <= n <= 21 ==");
cpok(n) = {my(g = 1, t = 1); forvec(v = vector(4, i, [0, n-1]), my(Am = Mod([v[1], v[2]; v[3], v[4]], n), B = Am^n);
   if(trace(B) != trace(Am), t = 0; g = 0; break); if(matdet(B) != matdet(Am), g = 0; break)); [g, t]};
bad = 0; res = List();
for(n = 2, 21, my(c = cpok(n), h = isprime(n) || howe2(n)); listput(res, [n, c[1], c[2], h]); if(c[1] != h || c[2] != h, bad++));
print("   [n, charpoly, trace, prime-or-order-two]: ", Vec(res));
ok("charpoly form = trace form = (n prime or Carmichael of order two), 2 <= n <= 21", bad == 0);
\\ Pinch's number (order two) and 561 (Carmichael, not order two): random matrices
setrand(215); pinchok = 1; for(j = 1, 300, my(Am = Mod(matrix(2,2,i,k, random(w3)), w3), B = Am^w3); if(trace(B) != trace(Am) || matdet(B) != matdet(Am), pinchok = 0));
ok("443372888629441: 300 random A satisfy tr, det of A^n = those of A", pinchok);
c561 = 0; for(j = 1, 300, my(Am = Mod(matrix(2,2,i,k, random(561)), 561), B = Am^561); if(trace(B) != trace(Am), c561++));
print("   561: random A failing the trace test: ", c561, " of 300");
ctrl("A^n = A for every A mod 5 (nilpotent A)", Mod([0,1;0,0],5)^5 == Mod([0,1;0,0],5));
ctrl("561 passes the trace test", c561 == 0);

print("\n== Group 7: quadratic rings and the Frobenius congruence (Theorems 5.1, 5.3) ==");
\\ Theorem 5.1 on n = 8569 (Q2) and on the control 561 (not Q2), several (P, Q) with P^2 - 4Q prime to n
qcheck(n, P, Q) = {my(f = Mod(1,n)*(x^2 - P*x + Q)); vecmin([Mod(x + a, f)^(n^2) == Mod(x + a, f) | a <- [0..5]]) && Mod(x, f)^(n^2) == Mod(x,f)};
good = 1; npq = 0; forstep(P = -6, 6, 1, for(Q = -6, 6, if(gcd(P^2 - 4*Q, 8569) == 1, npq++; if(!qcheck(8569, P, Q), good = 0))));
ok(Str("8569: alpha^(n^2) = alpha in (Z/n)[x]/(x^2-Px+Q), |P|,|Q| <= 6, ", npq, " pairs, alpha in {x, x+1..x+5}"), good);
fail561 = 0; forstep(P = -6, 6, 1, for(Q = -6, 6, if(gcd(P^2 - 4*Q, 561) == 1, if(!qcheck(561, P, Q), fail561++))));
print("   561 (Carmichael, not Q2): pairs (P,Q) where the identity fails: ", fail561);
ctrl("561 satisfies the quadratic identity for all these (P,Q)", fail561 == 0);
\\ Theorem 5.3, local form: for a prime p, an n' = p mod p^2-1 and (D/p) = -1: x^n' = P - x mod (p, f)
{bad = 0; tl = 0; forprime(p = 3, 200, forstep(P = -5, 5, 1, for(Q = -5, 5, my(D = P^2 - 4*Q); if(kronecker(D, p) == -1, tl++;
   my(np = p + 7*(p^2-1), f = Mod(1,p)*(x^2 - P*x + Q)); if(Mod(x, f)^np != Mod(P - x, f), bad++)))));}
ok(Str("local Frobenius congruence, primes 3..200, |P|,|Q| <= 5 inert: ", tl, " cases"), bad == 0 && tl > 0);
\\ control from COMPARE-208 B1: n = 27 (not squarefree), P = 1, Q = -1: 8 | 24, (5/3) = -1, but the congruence fails
f27 = Mod(1,27)*(x^2 - x - 1); r27 = lift(Mod(x, f27)^27);
print("   x^27 mod (27, x^2-x-1) = ", r27);
ctrl("x^27 = 1 - x mod (27, x^2 - x - 1)", Mod(x, f27)^27 == Mod(1 - x, f27));
\\ Grantham's polynomial x^2 + 5x + 5 = x^2 - (-5)x + 5 has discriminant 5
ok("x^2 + 5x + 5: (P,Q) = (-5,5), discriminant 5", (-5)^2 - 4*5 == 5);

print("\n== Group 8: Jacobi symbols on the class 35 mod 48 (Lemma 5.5) ==");
L35 = select(p -> p % 48 == 35, primes(primepi(2*10^5)));
ok(Str("(-4/p) = (8/p) = (-3/p) = (24/p) = -1 for all ", #L35, " primes p = 35 mod 48 below 2*10^5"), \
  vecmin(apply(p -> kronecker(-4,p) == -1 && kronecker(8,p) == -1 && kronecker(-3,p) == -1 && kronecker(24,p) == -1, L35)));
ok("(3/p) = +1 and (-2/p) = (-6/p) = +1 on the same primes", vecmin(apply(p -> kronecker(3,p) == 1 && kronecker(-2,p) == 1 && kronecker(-6,p) == 1, L35)));
bad = 0; nb = 0; forprime(r = 5, 400, if(r % 8 == 5, for(t = 0, r-1, if((t^2+1) % r == 0, foreach(L35, p, if(p % r == t, nb++; if(kronecker(r, p) != -1, bad++)))))));
ok(Str("(r/p) = -1 for r = 5 mod 8 prime < 400, t^2 = -1 mod r, p = 35 mod 48, p = t mod r: ", nb, " cases"), bad == 0 && nb > 0);
ok("(t/r) = (-1)^((r-1)/4) = -1 for r = 5 mod 8 and t^2 = -1 mod r", vecmin(apply(r -> vecmin(apply(t -> kronecker(t, r) == -1, select(t -> (t^2+1) % r == 0, vector(r, i, i-1)))), select(r -> r % 8 == 5, primes(80)))));
\\ control: D = -7 is not inert on all of 35 mod 48
ctrl("(-7/p) = -1 for every p = 35 mod 48", vecmin(apply(p -> kronecker(-7,p) == -1, L35)));
\\ control: for r = 13 = 5 mod 8 but t with t^2 != -1, the symbol is not constantly -1
ctrl("(13/p) = -1 for p = 35 mod 48, p = 4 mod 13 (4 is a square mod 13)", vecmin(apply(p -> kronecker(13,p) == -1, select(p -> p % 13 == 4, L35))));

print("\n== Group 9: the root conclusion (Lemma 7.10) on residues, and the count arithmetic (Lemma 7.6) ==");
\\ Lemma 7.10, local form: n = p0 mod p0^2-1 with p0 = 23 mod 24; at p = 11 mod 24 with n = p mod (p^2-1)/2:
\\ Williams at p, never type S, n = 23 mod 24. Checked over p0 = 23 mod 24 < 3000 and p = 11 mod 24 < 3000,
\\ with n the CRT solution mod lcm(p0^2-1, (p^2-1)/2) when it exists.
bad = 0; nc = 0;
{foreach(select(q -> q % 24 == 23, primes(primepi(3000))), p0, foreach(select(q -> q % 24 == 11, primes(primepi(3000))), p,
  my(M = p0^2-1, Lp = (p^2-1)/2, s = iferr(chinese(Mod(p0, M), Mod(p, Lp)), E, 0));
  if(s != 0, nc++; my(n = lift(s)); if(!((n-1) % (p-1) == 0 && (n+1) % (p+1) == 0 && (n - p) % (p^2-1) != 0 && n % 24 == 23 && (n - p0) % M == 0 && (n-1) % (p0-1) == 0 && (n+1) % (p0+1) == 0), bad++))));}
ok(Str("root conclusion, local: ", nc, " compatible pairs (p0, p): Williams at both, S at p0, T at p, n = 23 mod 24"), bad == 0 && nc > 0);
\\ control: with the paper's class p0 = 11 mod 24 the same construction gives type S at p
{cb = 0; foreach(select(q -> q % 24 == 11, primes(primepi(1500))), p0, foreach(select(q -> q % 24 == 11 && q != p0, primes(primepi(1500))), p,
  my(M = p0^2-1, Lp = (p^2-1)/2, s = iferr(chinese(Mod(p0, M), Mod(p, Lp)), E, 0)); if(s != 0, if((lift(s) - p) % (p^2-1) != 0, cb++))));}
ctrl("root 11 mod 24 also gives type T at some p", cb > 0);
\\ Lemma 7.6 arithmetic: for X >= 4, h log(N/h) - log(X^0.6 + 1) - X^0.6 log N >= 2 X^3 log X with N = floor(X^6), h = floor(X^3)
bad = 0; forstep(X = 4, 200, 0.25, my(N = floor(X^6), h = floor(X^3), k = floor(X^0.6)); if(h*log(N/h) - log(k+1) - k*log(N) < 2*X^3*log(X), bad++));
ok("count inequality holds for X in [4, 200] (step 1/4)", bad == 0);
ok("binomial(N, h) >= (N/h)^h for 1 <= h <= N <= 60", vecmin(vector(60, N, vecmin(vector(N, h, binomial(N,h) >= (N/h)^h)))));
ok("X^(2.4) >= 20 for X >= 4", 4^(2.4) >= 20);
ctrl("count inequality with 3 X^3 log X on the right", vecmin(vector(20, i, my(X = 3+i, N = floor(X^6), h = floor(X^3), k = floor(X^0.6)); h*log(N/h) - log(k+1) - k*log(N) >= 3*X^3*log(X))));

print("\n== Group 10: small arithmetic in the text ==");
ok("v2(n - s) = 2 when n = 3 mod 8 (s=-1) or n = 5 mod 8 (s=1)", valuation(3+1,2) == 2 && valuation(5-1,2) == 2 && valuation(11+1,2) == 2 && valuation(13-1,2) == 2);
ok("a = 0, -1, 1 mod 4: D = 0,1 mod 4 discriminants (0,-D/4) and (1,(1-D)/4) are integral", vecmin(apply(D -> if(D % 4 == 0, 0^2 - 4*(-D/4) == D, 1 - 4*((1-D)/4) == D), [-4, 8, -3, 24, 5, 13, 29])));
ok("(5/n) = -1 iff n = 2, 3 mod 5, for odd n prime to 5 below 1000", vecmin(apply(n -> (kronecker(5,n) == -1) == (n % 5 == 2 || n % 5 == 3), select(n -> n % 2 && n % 5, vector(1000, i, i)))));
ctrl("(5/n) = -1 iff n = 1, 4 mod 5", vecmin(apply(n -> (kronecker(5,n) == -1) == (n % 5 == 1 || n % 5 == 4), select(n -> n % 2 && n % 5, vector(100, i, i)))));
print("\ndone");
