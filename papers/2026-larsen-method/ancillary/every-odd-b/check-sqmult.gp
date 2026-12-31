\\ Independent checker (PARI/GP) for the square-target multipliers of Proposition 9.16 of the paper.
\\ Run as:  gp -q check-sqmult.gp < /dev/null   from the directory holding construct.out, corrupt.out,
\\ least.out and the paper's multipliers.txt (copied as table1.txt).
\\ Shares no code with sqmult/main.go. Every condition is re-checked from the definition:
\\   P > 0 odd squarefree; every prime r | P: r does not divide b, r = a + 2 (mod 4);
\\   M = lcm{(r - a)/2}; gcd(M, bP) = 1; bP not in E;
\\   square-admissible:     b/P is a square in (Z/M)^*   (issquare, and per prime by kronecker)
\\   odd-order admissible:  b/P has odd order in (Z/M)^* (znorder)
\\ Primality of every prime factor of P is proved with isprime.

default(parisize, 10^8);
nok = 0; nfail = 0;
ok(name, c) = if (c, nok++; print("PASS  ", name), nfail++; print("FAIL  ", name));
ctl(name, c) = if (c, nfail++; print("FAIL  (control did not fail) ", name), nok++; print("PASS  (control failed as it must) ", name));

inE(t) = t < 0 && (issquare(-t) || (-t % 3 == 0 && issquare(-t / 3)));
lamA(P, a) = if (P == 1, 1, lcm(apply(r -> (r - a) / 2, factor(P)[, 1]~)));

base(a, b, P) = {
  if (P <= 0 || P % 2 == 0 || !issquarefree(P), return(0));
  my(f = if (P == 1, [], factor(P)[, 1]));
  for (i = 1, #f, if (!isprime(f[i]) || b % f[i] == 0 || (f[i] - a) % 4 != 2, return(0)));
  my(M = lamA(P, a));
  if (gcd(M, b * P) != 1, return(0));
  !inE(b * P);
}
sqadm(a, b, P) = {
  if (!base(a, b, P), return(0));
  my(M = lamA(P, a));
  if (M == 1, return(1));
  my(u = Mod(b, M) / Mod(P, M), byp = 1, fm = factor(M)[, 1]);
  for (i = 1, #fm, if (kronecker(lift(u), fm[i]) != 1, byp = 0));
  if (byp != issquare(u), error("issquare and kronecker disagree at ", [a, b, P]));
  byp;
}
oddadm(a, b, P) = {
  if (!base(a, b, P), return(0));
  my(M = lamA(P, a));
  if (M == 1, return(1));
  znorder(Mod(b, M) / Mod(P, M)) % 2 == 1;
}

readrows(fname) = {
  my(L = readstr(fname), R = List());
  for (i = 1, #L, my(w = strsplit(L[i], " ")); if (#w >= 3, listput(R, w)));
  Vec(R);
}
num(s) = eval(s);

print("== 1. the constructed multipliers (construct.out) ==");
{
  rows = readrows("construct.out");
  nsq = 0; nodd = 0; nagree = 0; ncase = Map();
  sqnotodd = List();
  for (i = 1, #rows, my(w = rows[i], a = num(w[1]), b = num(w[2]), P = num(w[3]), k = w[4]);
    my(s1 = sqadm(a, b, P), o1 = oddadm(a, b, P));
    nsq += s1; nodd += o1; nagree += (o1 == num(w[9]));
    if (s1 && !o1, listput(sqnotodd, [a, b, P, k]));
    \\ the shape of P claimed by the construction: cases A, B, C one prime, case D two primes
    my(om = omega(P));
    if ((k == "D" && om != 2) || (k != "D" && om != 1), error("wrong shape ", w)));
  print("   rows: ", #rows, ";  square-admissible: ", nsq, ";  odd-order admissible: ", nodd,
        ";  odd-order flag agrees with the Go program: ", nagree);
  ok("1a every constructed multiplier is square-admissible", nsq == #rows);
  ok("1b the Go odd-order flag agrees with znorder on every row", nagree == #rows);
  print("   square-admissible but not odd-order: ", #sqnotodd, " (these need the square relaxation)");
  print("   first examples: ", vector(min(6, #sqnotodd), j, sqnotodd[j]));
}

print("== 2. must-fail: corrupted multipliers (corrupt.out), last prime replaced by a prime of the same class failing the split condition ==");
{
  rows = readrows("corrupt.out");
  nacc = 0; for (i = 1, #rows, my(w = rows[i]); nacc += sqadm(num(w[1]), num(w[2]), num(w[3])));
  print("   rows: ", #rows, ";  accepted: ", nacc);
  ctl("2a some corrupted multiplier is square-admissible", nacc > 0);
}

print("== 3. positive control: the paper's table (odd-order multipliers) ==");
{
  rows = readrows("table1.txt");
  n1 = 0; n2 = 0;
  for (i = 1, #rows, my(w = rows[i], a = num(w[1]), b = num(w[2]), P = num(w[3]));
    n1 += oddadm(a, b, P); n2 += sqadm(a, b, P));
  print("   rows: ", #rows, ";  odd-order admissible: ", n1, ";  square-admissible: ", n2);
  ok("3a every table entry is odd-order admissible", n1 == #rows);
  ok("3b every table entry is square-admissible (odd order implies square)", n2 == #rows);
}

print("== 4. least multipliers (least.out) against an independent search, products of <= 2 primes < 400 ==");
{
  rows = readrows("least.out"); tab = readrows("table1.txt");
  nm = 0; ntab = 0;
  for (i = 1, #rows, my(w = rows[i], a = num(w[1]), b = num(w[2]), Ps = num(w[3]), Po = num(w[5]));
    my(pr = select(r -> (r - a) % 4 == 2 && b % r, primes([3, 400])), C = List());
    for (j = 1, #pr, listput(C, pr[j]); for (k = j + 1, #pr, listput(C, pr[j] * pr[k])));
    C = vecsort(Vec(C));
    my(ls = 0, lo = 0);
    for (j = 1, #C, if (!ls && sqadm(a, b, C[j]), ls = C[j]); if (!lo && oddadm(a, b, C[j]), lo = C[j]); if (ls && lo, break));
    nm += (ls == Ps && lo == Po);
    for (j = 1, #tab, if (num(tab[j][1]) == a && num(tab[j][2]) == b, ntab += (num(tab[j][3]) == Po))));
  print("   rows: ", #rows, ";  least square and least odd-order multipliers agree with this search: ", nm,
        ";  least odd-order equals the paper's table: ", ntab);
  ok("4a least multipliers reproduced", nm == #rows);
  ok("4b least odd-order multipliers equal Table 1 of the paper", ntab == #rows);
}

print("== 5. the parity obstruction: (1, -3s^2) has no single-prime square multiplier ==");
{
  bad = [-3, -27, -75, -147, -243, -363, -675];
  cnt = 0; forprime (r = 3, 10^6, if (r % 4 == 3, for (j = 1, #bad, cnt += sqadm(1, bad[j], r))));
  print("   primes r < 10^6, r = 3 mod 4, square-admissible for some b in ", bad, ": ", cnt);
  ok("5a no single prime below 10^6 is a square multiplier for (1, -3s^2), s = 1..15", cnt == 0);
  good = [-1, -9, -25, -49];
  cnt2 = 0; forprime (r = 3, 10^6, if (r % 4 == 3, for (j = 1, #good, cnt2 += sqadm(1, good[j], r))));
  print("   the same search for b in ", good, ": ", cnt2);
  ctl("5b the same search finds nothing for (1, -s^2) either", cnt2 == 0);
  \\ the class-level statement: for v = -3 every class c mod 24 allowed by Lemma 9.5 has jacobi(-3, (c-1)/2) = -1
  cls = select(c -> gcd(c, 24) == 1 && c % 4 == 3 && c % 3 != 1, [1 .. 23]);
  ok("5c every class c mod 24 with c = 3 (4), c = 2 (3) has kronecker(-3, (c-1)/2) = -1",
     #select(c -> kronecker(-3, (c - 1) / 2) == -1, cls) == #cls);
  print("   classes: ", cls);
  \\ while for v = -3 p1 (two primes) the class exists: the construction's own classes (case D) are checked in part 1
}

print("== 6. the elementary half of Theorem 9.15: a0, l0, and r - a | n - b for r | P, with omega(Pi) = 2 ==");
\\ a0: a square root of u = b/P modulo each prime power of M, sign chosen so that a0 != a (mod l); a0 = a+2 (mod 4)
mka0(a, b, P) = {
  my(M = lamA(P, a), u = Mod(b, M) / Mod(P, M), F = factor(M), x = Mod(a + 2, 4));
  \\ (PARI 2.19.1's sqrt of an intmod refuses a prime-power modulus; use the l-adic square root)
  for (i = 1, #F~, my(l = F[i, 1], e = F[i, 2], q = l^e, s = Mod(truncate(sqrt(lift(u) + O(l^e))), q));
    if (s^2 != Mod(lift(u), q), error("no root"));
    if (lift(s) % l == a % l, s = -s);
    x = chinese(x, s));
  lift(x);
}
{
  rows = readrows("construct.out");
  n4 = 0; nsqno = 0; nsqno4 = 0; nodd4 = 0; nall = 0; npass = 0; nctlpass = 0; nctl = 0;
  for (i = 1, #rows, my(w = rows[i], a = num(w[1]), b = num(w[2]), P = num(w[3]), M = lamA(P, a));
    if (M > 10^12, next);
    nall++;
    my(a0 = mka0(a, b, P), q0 = 4 * M);
    if (Mod(a0, M)^2 != Mod(b, M) / Mod(P, M) || (a0 - a) % 4 != 2 || gcd(a0 - a, q0) != 2 || gcd(a0, q0) != 1,
      error("a0 fails at ", w));
    my(l0 = lcm(2, znorder(Mod(a0, q0))), od = oddadm(a, b, P));
    n4 += (l0 % 4 == 0);
    if (!od, nsqno++; nsqno4 += (l0 % 4 == 0), nodd4 += (l0 % 4 == 0));
    \\ two distinct primes = a0 mod q0, and a third
    my(pp = List(), t = a0 % q0);
    while (#pp < 3, if (t > 1 && isprime(t), listput(pp, t)); t += q0);
    my(Pi2 = pp[1] * pp[2], Pi3 = pp[1] * pp[2] * pp[3], n2 = P * Pi2, n3 = P * Pi3, fr = factor(P)[, 1]);
    my(g2 = 1, g3 = 1);
    for (j = 1, #fr, if ((n2 - b) % (fr[j] - a), g2 = 0); if ((n3 - b) % (fr[j] - a), g3 = 0));
    npass += g2;
    if (Mod(a0, M) != 1, nctl++; nctlpass += g3));
  print("   multipliers with M <= 10^12: ", nall, ";  4 | l0: ", n4, ";  square-not-odd-order: ", nsqno,
        " (of which 4 | l0: ", nsqno4, ");  odd-order with 4 | l0: ", nodd4);
  ok("6a for every multiplier, two primes = a0 (mod 4M) give r - a | P Pi - b for every r | P", npass == nall);
  ok("6b every square-not-odd-order multiplier has 4 | l0 (so Prop. 4.1 for every l0 is needed)", nsqno4 == nsqno);
  ok("6c no odd-order multiplier gets 4 | l0 from this choice of a0", nodd4 == 0);
  print("   control: omega(Pi) = 3 (not = 2 mod l0) for the ", nctl, " multipliers with a0 != 1 mod M: passes ", nctlpass);
  ctl("6d omega(Pi) = 3 also gives r - a | P Pi - b for every such multiplier", nctlpass == nctl);
}

print("== summary: ", nok, " passed, ", nfail, " failed ==");
