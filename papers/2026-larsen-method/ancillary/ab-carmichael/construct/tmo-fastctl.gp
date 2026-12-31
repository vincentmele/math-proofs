read("../compat/wcheck.gp");
read("witfast.gp");
L = readvec("wl.gp");
\\ control: the same primes tested against the pairs (a, b + 2j), j = 1..10 (a witness for one b is a witness for
\\ another only by chance); witfast must reject most of them.
{ my(rej = 0, tot = 0);
  for(i = 1, #L, my(w = eval(Str(L[i])), r1);
    for(j = 1, 10, tot++; r1 = witfast(w[1], w[2] + 2 * j, w[3], w[4], w[5]); if(!(r1[1] && r1[2]), rej++)));
  print("control: b replaced by b + 2j (j = 1..10): rejected ", rej, " of ", tot); }
