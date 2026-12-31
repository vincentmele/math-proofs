read("../compat/wcheck.gp");
INFS=["nor40/w1.gp","nor40/w2.gp","nor40/w3.gp","nor40/w4.gp"];
\\ NOR control check: the classes where construct.gp fails without the reduction must be exactly the
\\ compatible classes whose class A mod q violates (star) (a = -1: A = 1 mod 3 if 3 | q, A = 1 mod 4 if 4 | q;
\\ a = 1: A = +-1 mod 12 if 12 | q). A mod q is recomputed here.
star(a, b, r, m) = { my(g = gcd(r, m), pl, L, x, q, A);
  pl = if(g == 1, [], factor(g)[, 1]~); L = lamA(a, pl);
  x = chinese(Mod(r / g, m / g), Mod(b, L) / Mod(g, L)); q = x.mod; A = lift(x);
  if(a == -1, !((q % 3 == 0 && A % 3 != 1) || (q % 4 == 0 && A % 4 != 1)),
              !(q % 12 == 0 && A % 12 != 1 && A % 12 != 11)); }
{ my(tot = 0, fail = 0, viol = 0, agree = 0, dis = 0);
  for(f = 1, #INFS, my(L = readvec(INFS[f]));
    for(i = 1, #L, my(w = L[i], isfail = (type(w[5]) == "t_STR"), s);
      tot++; if(compat2(w[1], w[2], w[3], w[4]) != 0, print("INCOMPAT ", w); next);
      s = star(w[1], w[2], w[3], w[4]);
      fail += isfail; viol += !s;
      if(isfail == !s, agree++, dis++; if(dis < 10, print("DIS ", w[1..4], " fail=", isfail, " star=", s)))));
  print("NOR, m <= 40: classes ", tot, ", construction failed ", fail, ", (star) violated ", viol,
        ", agree ", agree, ", disagree ", dis); }
