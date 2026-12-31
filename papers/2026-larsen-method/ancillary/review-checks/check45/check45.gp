\\ check45.gp: independent check of the 45 explicit numbers of Section 11, item (S). Own table of (file, a, b, class r mod M),
\\ typed in here, not taken from targets.sh. DIR is prepended. Prints per file and totals.
{ T = [["carm11",1,1,11,12],["carm3mod36",1,1,3,36],["lc1",-1,-1,1,12],["a208728_1",1,-1,1,12],["p1_3_1",1,3,1,12],
 ["p1_m3_11",1,-3,11,12],["pm1_3_1",-1,3,1,12],["p1_5_3",1,5,3,36],["p1_9_11",1,9,11,12],["p1_m9_1",1,-9,1,12],
 ["p1_15_1",1,15,1,12],["pm1_m9_1",-1,-9,1,12],["pm1_45_1",-1,45,1,12],["p1_35_11",1,35,11,12],["p1_35_1",1,35,1,12]]; }
{ my(tot=0, bad=0, dmin=99, dmax=0, wmin=99, wmax=0, perclass=List(), seen=Set());
  for(i=1,#T, my(nm=T[i][1], a=T[i][2], b=T[i][3], r=T[i][4], M=T[i][5], L, c=0, badf=0);
    L = readstr(Str(DIR, "/", nm, ".txt"));
    for(j=1,#L, my(v=apply(eval, strsplit(L[j]," ")), n=v[1], f=factor(n), ok=1, P=f[,1]~, w=#P);
      tot++; c++;
      if(f[,2]~ != vector(w,k,1), ok=0);                      \\ squarefree
      if(w < 2, ok=0);
      for(k=1,w, if((n-b) % (P[k]-a) != 0, ok=0));             \\ p-a | n-b
      if(gcd(n,b)!=1, ok=0);
      if(n % M != r, ok=0);                                    \\ stated class
      if(n % 2 == 0, ok=0);
      dd = #Str(n); dmin=min(dmin,dd); dmax=max(dmax,dd); wmin=min(wmin,w); wmax=max(wmax,w);
      if(!ok, badf++; bad++; print("BAD ", nm, " ", n % M));
      seen = setunion(seen, Set([n])));
    listput(perclass, [nm, c, badf]));
  print("files ", #T, ", numbers ", tot, ", distinct ", #seen, ", bad ", bad, ", digits ", dmin, "-", dmax, ", omega ", wmin, "-", wmax);
  print("per class (name, count, bad): ", Vec(perclass)); }
