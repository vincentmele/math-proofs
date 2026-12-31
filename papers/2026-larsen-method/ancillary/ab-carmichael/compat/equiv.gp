read("wcheck.gp");
\\ (1) C1-C3 at (1,1) against Larsen's compatibility as printed (p. 5): incompatible iff (g, 2 phi(g)) > 1, or
\\     (lambda(g), m) does not divide r - 1, or (36 | m, r = 3 mod 12, r/g = 5 or 7 mod 12);
\\ (2) C1-C3 at (-1,-1) against Definition 1.13 of the paper (C1: (g, 2 psi(g)) = 1, C2: (lambda_{-1}(g), m) | r + 1,
\\     C3: 3 | g and 9 | m imply r = 3 mod 9); m <= 300, every r.
\\ (3) the number of compatible classes with 8 | m or 9 | m, m <= 300, over the 60 pairs.
larsen(r, m) = { my(g = gcd(r, m), L); if(g % 2 == 0 || !issquarefree(g), return(0));
  if(gcd(g, 2 * eulerphi(g)) != 1, return(0));
  L = if(g == 1, 1, lcm(apply(p -> p - 1, factor(g)[, 1]~)));
  if((r - 1) % gcd(L, m) != 0, return(0));
  if(m % 36 == 0 && r % 12 == 3 && ((r / g) % 12 == 5 || (r / g) % 12 == 7), return(0)); 1; }
lcdef(r, m) = { my(g = gcd(r, m), L, psi); if(!issquarefree(g), return(0));
  psi = if(g == 1, 1, prod(i = 1, #factor(g)[, 1], factor(g)[i, 1] + 1));
  if(gcd(g, 2 * psi) != 1, return(0));
  L = if(g == 1, 1, lcm(apply(p -> p + 1, factor(g)[, 1]~)));
  if((r + 1) % gcd(L, m) != 0, return(0));
  if(g % 3 == 0 && m % 9 == 0 && r % 9 != 3, return(0)); 1; }
{ my(d1 = 0, d2 = 0, n = 0);
  for(m = 1, 300, for(r = 0, m - 1, n++;
    if((compat2(1, 1, r, m) == 0) != larsen(r, m), d1++; if(d1 < 5, print("DIFF (1,1) ", r, " mod ", m)));
    if((compat2(-1, -1, r, m) == 0) != lcdef(r, m), d2++; if(d2 < 5, print("DIFF (-1,-1) ", r, " mod ", m)))));
  print("classes m <= 300: ", n, "; disagreements with Larsen's compatibility: ", d1, "; with LC-compatibility: ", d2); }
B = [1,-1,3,-3,5,-5,7,-7,9,-9,11,-11,13,-13,15,-15,17,-17,19,-19,21,-21,25,-25,27,-27,35,-35,45,-45];
{ my(c = 0);
  for(ia = 1, 2, for(ib = 1, #B, for(m = 1, 300, if(m % 8 && m % 9, next);
    for(r = 0, m - 1, if(compat2([1,-1][ia], B[ib], r, m) == 0, c++)))));
  print("compatible classes with 8 | m or 9 | m, m <= 300, 60 pairs: ", c); }
