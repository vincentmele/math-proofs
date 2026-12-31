\\ check_constr.gp: re-check every witness written by construct.gp, with wcheck.gp only (no code
\\ shared with the construction). Set INF (one output file) and WCHECK (path of wcheck.gp) first.
\\ Each line: [a, b, r, m, primes of M, k, #P0, j] or [a, b, r, m, tag]. Checks: the class is compatible by compat2
\\ (C3 in monoid form), and M is a square witness for it (wit, square test only). A witness whose check exceeds TLIM
\\ seconds (default 60) is reported as TIMEOUT, not as verified. Tallies [k, #P0, #primes of P0*P].
read(WCHECK);
if(type(TLIM) == "t_POL", TLIM = 60);
{
  my(tot = 0, ok = 0, bad = 0, nonok = 0, tmo = 0, stat = Map(), key, L = readvec(INF), t0 = getwalltime());
  for(i = 1, #L,
    my(w = L[i], res);
    tot++;
    if(type(w[5]) == "t_STR", nonok++; print("NONOK ", w); next);
    if(compat2(w[1], w[2], w[3], w[4]) != 0, bad++; print("INCOMPAT ", w); next);
    res = iferr(alarm(TLIM, wit(w[1], w[2], w[3], w[4], w[5], 1)), E, "TIMEOUT");
    if(type(res) == "t_ERROR", res = "TIMEOUT");
    if(res == "TIMEOUT", tmo++; print("TIMEOUT ", w[1..4]); next);
    if(res[1] && res[2], ok++, bad++; print("BAD ", w, " ", res));
    key = [w[6], w[7], #w[5] - #(if(gcd(w[3], w[4]) == 1, [], factor(gcd(w[3], w[4]))[, 1]~))];
    if(mapisdefined(stat, key), mapput(stat, key, mapget(stat, key) + 1), mapput(stat, key, 1)));
  print(INF, ": lines ", tot, ", square witnesses verified ", ok, ", failed ", bad, ", timeouts ", tmo,
        ", not constructed ", nonok, "; wall ", (getwalltime() - t0) / 1000., " s");
  print("[k, #P0, #primes of P0*P] -> count: ", Mat(stat));
}
