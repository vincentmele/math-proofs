read("compat/wcheck.gp");
\\ V2 (flipped C3, a = 1: r/g = 5 or 7 mod 12 when N4, N3 and 3 | m/g) against the Erdős numbers, m in {12, 36}
flip(a, b, r, m) = { my(g = gcd(r, m), N4, N3); N4 = (m % 4 == 0) && ((r - b) % 4 != 0);
  N3 = (b % 3 == 0) || ((m % 3 == 0) && ((r - b) % 3 != 0));
  if(a == 1 && N4 && N3 && (m / g) % 3 == 0 && (r / g) % 12 != 5 && (r / g) % 12 != 7, 1, 0); }
T = [["carm11",1,1],["carm3mod36",1,1],["lc1",-1,-1],["a208728_1",1,-1],["p1_3_1",1,3],["p1_m3_11",1,-3],["pm1_3_1",-1,3],["p1_5_3",1,5],["p1_9_11",1,9],["p1_m9_1",1,-9],["p1_15_1",1,15],["pm1_m9_1",-1,-9],["pm1_45_1",-1,45],["p1_35_11",1,35],["p1_35_1",1,35]];
{ my(nc = 0, nv = 0, tot = 0);
  for(i = 1, #T, my(L = readstr(Str(T[i][1], ".txt")), a = T[i][2], b = T[i][3]);
    for(j = 1, #L, my(n = eval(strsplit(L[j], " ")[1]));
      for(k = 1, 2, my(m = [12, 36][k], r = n % m); tot++;
        if(compat2(a, b, r, m) != 0, nc++; print("VIOLATED ", T[i][1], " m=", m));
        if(a == 1 && flip(a, b, r, m), nv++))));
  print("Erdős numbers x m in {12,36}: ", tot, " pairs; C1-C3 violated ", nc, "; V2 (a = 1) violated ", nv); }
