\\ verify_big.gp: check (a,b)-Carmichael numbers given as lines "n p1 ... pk", from the definition, with
\\ PARI integers (no size limit). Shares no code with erdos/main.go. Set INF, A, B, and the stated class CR mod CM
\\ (a number outside its stated class counts as a failure); prints n mod 12, n mod 36
\\ and the number of failures. Usage: gp -q file < /dev/null with INF, A, B, CR, CM prepended.
{
  my(L = readstr(INF), fails = 0, cnt = 0);
  for(i = 1, #L,
    my(v = apply(eval, strsplit(L[i], " ")), n = v[1], ps = v[2..#v], ok = 1);
    cnt++;
    if(prod(j = 1, #ps, ps[j]) != n || #Set(ps) != #ps || #ps < 2, ok = 0);
    for(j = 1, #ps, if(!isprime(ps[j]), ok = 0));
    if(n == B || gcd(n, B) != 1, ok = 0);
    for(j = 1, #ps, if((n - B) % (ps[j] - A) != 0, ok = 0));
    if(n % CM != CR, ok = 0);
    if(!ok, fails++);
    print("  ", if(ok, "ok  ", "FAIL"), " n mod 12 = ", n % 12, ", n mod 36 = ", n % 36, ", omega = ", #ps,
          ", digits = ", #Str(n), ", primes mod 12: ", Set(apply(x -> x % 12, ps))));
  print("checked ", cnt, " (stated class ", CR, " mod ", CM, "), failures ", fails);
}
