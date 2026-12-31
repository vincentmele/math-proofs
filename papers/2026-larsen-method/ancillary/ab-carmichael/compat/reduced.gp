read("wcheck.gp");
\\ Corollary 1.18 check: the reduced classes r mod m (g = 1) that fail C1-C3, m <= 144, per pair; predicted to be
\\ none iff b = +-1 (mod 12) for a = 1, iff b = -1 (mod 12) for a = -1.
B = [1,-1,3,-3,5,-5,7,-7,9,-9,11,-11,13,-13,15,-15,17,-17,19,-19,21,-21,25,-25,27,-27,35,-35,45,-45];
{ my(bad = 0);
  for(ia = 1, 2, my(a = [1, -1][ia]);
    for(ib = 1, #B, my(b = B[ib], cnt = 0, first = 0, pred);
      for(m = 2, 144, for(r = 1, m - 1, if(gcd(r, m) != 1, next);
        if(compat2(a, b, r, m) != 0, cnt++; if(!first, first = [r, m]))));
      pred = if(a == 1, (b % 12 == 1 || b % 12 == 11), b % 12 == 11);
      if((cnt == 0) != pred, bad++);
      print("a=", a, " b=", b, " b mod 12=", b % 12, ": incompatible reduced classes (m<=144) ", cnt,
            if(first, Str(", first ", first[1], " mod ", first[2]), ""), "; predicted none: ", pred)));
  print("disagreements with the prediction: ", bad); }
