\\ primes12.gp: prime residues of the 45 numbers, grouped as in Section 11, item (S)
{ my(A=Map(), c1=0, cm=0, c3=0, other=0);
  forstep(d=0,0,1,0);
  my(T=[["carm11",1],["carm3mod36",1],["lc1",-1],["a208728_1",1],["p1_3_1",1],["p1_m3_11",1],["pm1_3_1",-1],["p1_5_3",1],["p1_9_11",1],["p1_m9_1",1],["p1_15_1",1],["pm1_m9_1",-1],["pm1_45_1",-1],["p1_35_11",1],["p1_35_1",1]]);
  for(i=1,#T, my(L=readstr(Str(DIR,"/",T[i][1],".txt")));
    for(j=1,#L, my(v=apply(eval,strsplit(L[j]," ")), n=v[1], P=factor(n)[,1]~, S=Set(apply(x->x%12,P)));
      if(S==Set([11]), c1++, if(S==Set([1]), cm++, if(S==Set([3,11]) && vecsort(P)[1]==3, c3++, other++)))));
  print("all primes 11 mod 12: ", c1, "; all 1 mod 12: ", cm, "; 3 and 11 mod 12: ", c3, "; other: ", other); }
