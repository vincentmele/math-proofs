\\ census-check.gp: independent PARI/GP re-check of the Go census of compat/main.go for m <= MC (default 100).
\\ Needs (in the current directory): wcheck.gp, lists.gp (LISTS = [[a,b,[n...]],...]), w100data.gp (W, the Go
\\ witnesses: [a,b,r,m,g,isodd,[extra primes]]), go100.gp (GO = [[a,b,incC1,incC2,incC3,compat,compat_number],...]).
\\ Checks:
\\  (1) per pair, the counts of classes failing C1 / C2 / C3, of compatible classes, and of compatible classes holding a
\\      listed number, recomputed with compat2 (C3 in monoid form), against the Go counts;
\\  (2) necessity: every listed n, 2 <= m <= MC: n mod m compatible;
\\  (3) every Go witness: its class is compatible, and it is a witness of its stated type, from the definition;
\\  (4) control that must fail: each witness transplanted to a class r2 mod m with (r2, m) = g that fails C2 or C3
\\      must be rejected.
read("wcheck.gp");
read("lists.gp"); read("w100data.gp"); read("go100.gp");
if(type(MC) == "t_POL", MC = 100);
{
  my(fails = 0, cat, key, LM = Map(), t0 = getwalltime());
  for(ip = 1, #GO,
    my(a = GO[ip][1], b = GO[ip][2], ns, cnt = vector(5), C = vector(MC), nn = 0);
    ns = 0; for(i = 1, #LISTS, if(LISTS[i][1] == a && LISTS[i][2] == b, ns = LISTS[i][3]));
    for(m = 1, MC,
      my(has = vector(m), v = vector(m));
      for(i = 1, #ns, has[ns[i] % m + 1] = 1);
      for(r = 0, m - 1,
        cat = compat2(a, b, r, m); v[r + 1] = cat;
        if(cat > 0, cnt[cat]++, cnt[4]++; if(has[r + 1], cnt[5]++)));
      C[m] = v);
    mapput(LM, [a, b], C);
    \\ (2) necessity
    for(i = 1, #ns, for(m = 2, MC, nn++; if(C[m][ns[i] % m + 1] != 0, fails++; print("NEC-EXC ", [a, b, ns[i], m]))));
    if(cnt != GO[ip][3..7], fails++; print("COUNT-DIFF ", [a, b], " pari ", cnt, " go ", GO[ip][3..7]));
    print([a, b], " counts ", cnt, " necessity pairs ", nn));
  \\ (3), (4)
  my(nw = 0, nbad = 0, nctl = 0, nctlrej = 0);
  for(i = 1, #W,
    my(w = W[i], a = w[1], b = w[2], r = w[3], m = w[4], g = w[5], typ = w[6], pl, res, C, r2 = -1);
    if(gcd(r, m) != g, nbad++; print("G ", w); next);
    C = mapget(LM, [a, b]);
    if(C[m][r + 1] != 0, nbad++; print("INCOMPAT ", w); next);
    pl = concat(if(g == 1, [], factor(g)[, 1]~), w[7]);
    res = wit(a, b, r, m, pl);
    nw++;
    if(!res[1] || (typ && !res[3]) || (!typ && !res[2]), nbad++; print("BADWIT ", w, " ", res));
    for(s = 0, m - 1, if(gcd(s, m) == g && C[m][s + 1] >= 2, r2 = s; break));
    if(r2 >= 0,
      nctl++;
      res = wit(a, b, r2, m, pl);
      if(!(res[1] && (res[2] || res[3])), nctlrej++, print("CTL-ACCEPTED ", w, " r2=", r2))));
  print("witnesses checked ", nw, ", bad ", nbad, "; control: transplanted ", nctl, ", rejected ", nctlrej);
  print("count/necessity failures ", fails, "; wall ", (getwalltime() - t0) / 1000., " s");
}
