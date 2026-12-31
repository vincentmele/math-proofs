read("compat/wcheck.gp");
T = [["carm11",1,1],["carm3mod36",1,1],["lc1",-1,-1],["a208728_1",1,-1],["p1_3_1",1,3],["p1_m3_11",1,-3],["pm1_3_1",-1,3],["p1_5_3",1,5],["p1_9_11",1,9],["p1_m9_1",1,-9],["p1_15_1",1,15],["pm1_m9_1",-1,-9],["pm1_45_1",-1,45],["p1_35_11",1,35],["p1_35_1",1,35]];
{ my(nc = 0, tot = 0);
  for(i = 1, #T, my(L = readstr(Str(T[i][1], ".txt")), a = T[i][2], b = T[i][3]);
    for(j = 1, #L, my(n = eval(strsplit(L[j], " ")[1]));
      for(m = 2, 2000, tot++; if(compat2(a, b, n % m, m) != 0, nc++; print("EXC ", T[i][1], " m=", m)))));
  print("Erdős numbers: necessity on ", tot, " pairs (n, m), 2 <= m <= 2000: exceptions ", nc); }
