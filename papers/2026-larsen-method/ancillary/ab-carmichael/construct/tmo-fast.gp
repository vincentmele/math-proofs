read("../compat/wcheck.gp");
read("witfast.gp");
L = readvec("wl.gp");
{ for(i = 1, #L, my(w = eval(Str(L[i])), t0 = getwalltime(), res);
    res = witfast(w[1], w[2], w[3], w[4], w[5]);
    print(w[1..4], ": witfast ", res, ", ", getwalltime() - t0, " ms")); }
