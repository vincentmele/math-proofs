\\ Independent residue check of Theorem 1.3 of the paper ("Proposition C" below: its four classes).
\\ Written by the red team, without reading even/main.go or even/census.gp.
\\ Run: gp -q propC.gp < /dev/null      (PARI/GP 2.19.1)

\\ largest divisor of n coprime to b
cop(n,b) = {my(d); while((d=gcd(n,b))>1, n/=d); n};
\\ PW's conditions as printed (BASS 2021 (1.1) p.54 and p.55; arXiv v1 p.2, Lemma 2 p.12)
pwcond(a,r,m) = {
  my(g=gcd(r,m), ga=cop(g,a), la=if(ga==1,1,znorder(Mod(a,ga))), h=gcd(la,m), c1, c2, c3=1, w=0);
  c1 = ((r-1)%h==0); c2 = (a%(g/ga)==0);
  if(g%2==0, c3=0; for(j=0,4095, my(k=r+j*m); if(k>0 && kronecker(a,cop(k,2*a))==1, c3=1; w=k; break)));
  [g,ga,la,h,c1,c2,c3,w]
};
print("== (A) PW conditions as printed: [g, g_a, l_a(g_a), h, h|r-1, g/g_a|a, Jacobi witness exists, witness k]");
cls = [[3,26,104],[5,8,20],[5,12,20],[13,8,52]];
ctl = [[3,26,52],[5,4,20],[13,4,52],[5,16,20]];
extra = [[3,26,208],[3,130,208]];  \\ further classes the note lists as obstructed (not controls)
for(i=1,#cls, my(c=cls[i]); print("a=",c[1]," r=",c[2]," m=",c[3],": ",pwcond(c[1],c[2],c[3])));
for(i=1,#ctl, my(c=ctl[i]); print("control a=",c[1]," r=",c[2]," m=",c[3],": ",pwcond(c[1],c[2],c[3])));

print("== (B) primes p<10^6, p !| 2a: ord_p(a) odd => (a/p)=1; must-fail control: ord odd => p == 1 mod 4a");
{
foreach([3,5,13], a,
  my(tot=0, odd=0, bad=0, ctlbad=0);
  forprime(p=3, 10^6, if(a%p==0, next);
    tot++;
    my(o=znorder(Mod(a,p)));
    if(o%2==1, odd++; if(kronecker(a,p)!=1, bad++); if(p%(4*a)!=1, ctlbad++)));
  print("a=",a,": primes=",tot," with odd order=",odd," violations=",bad," (must be 0); control violations=",ctlbad," (must be >0)"));
}

print("== (C) 2-adic: ord_8(a), ord_4(a), and ord_13(3)");
foreach([5,13], a, print("a=",a,": ord_4=",znorder(Mod(a,4))," ord_8=",znorder(Mod(a,8))));
print("ord_13(3)=",znorder(Mod(3,13)), "  ord_26(3)=", znorder(Mod(3,26)));

\\ (D) Local model of a base-a pseudoprime n in an even class: n = D*M with D | (2a)^inf (the 2a-smooth part)
\\ and M coprime to 2a, every prime of M having odd order, so M in ker chi_a (chi_a(M) = kronecker(a,M) for M odd>0,
\\ which depends on M mod 4a).  D runs over 2a-smooth numbers up to a bound with v_p(D) <= v_p(a) for p | a
\\ (PW Lemma 2 (ii)), and additionally the necessary condition l_a(D_a) | n - 1.  For each D we test every residue
\\ M mod L = lcm(4a, m, l_a(D_a)) with gcd(M, 2a)=1, kronecker(a, M')=1 (M' a positive representative), and
\\ D*M == r (mod m) and D*M == 1 (mod l_a(D_a)) and, the constraint coming from primes of M dividing m: none needed.
\\ Plus: primes q | g with q !| 2a force l_a(q) | n-1; they are inside M; we add them explicitly by requiring
\\ D*M == 1 mod l_a(g_{2a}) as well.
reach(a,r,m) = {
  my(g=gcd(r,m), godd=cop(g,2*a), lg=if(godd==1,1,znorder(Mod(a,godd))), hits=List());
  my(P=factor(2*a)[,1]);
  \\ D = prod p^e over p | 2a, with e <= v_p(a) for p | a, and e <= 6 for p = 2 when 2 !| a
  my(E=vector(#P,i, if(a%P[i]==0, valuation(a,P[i]), 6)));
  forvec(e=vector(#P,i,[0,E[i]]),
    my(D=prod(i=1,#P,P[i]^e[i]));
    my(Da=cop(D,a), lD=if(Da==1,1,znorder(Mod(a,Da))), L=lcm([4*a, m, lD, lg]));
    for(M=1, L, if(gcd(M,2*a)!=1, next);
      if(kronecker(a,M)!=1, next);
      my(n=D*M);
      if((n-r)%m!=0, next);
      if((n-1)%lD!=0, next);
      if((n-1)%lg!=0, next);
      listput(hits,[D,M%L,L]); break));
  hits
};
print("== (D) reachable (D, M mod L) in the local model; Proposition C classes must give [], controls must not");
for(i=1,#cls, my(c=cls[i]); print("a=",c[1]," r=",c[2]," m=",c[3],": ",reach(c[1],c[2],c[3])));
for(i=1,#ctl, my(c=ctl[i]); print("control a=",c[1]," r=",c[2]," m=",c[3],": ",reach(c[1],c[2],c[3])));
for(i=1,#extra, my(c=extra[i]); print("note-listed a=",c[1]," r=",c[2]," m=",c[3],": ",pwcond(c[1],c[2],c[3])," reach=",reach(c[1],c[2],c[3])));
\\ must-fail control of the model itself: drop the character condition (kronecker) -> the classes become reachable
reachnochi(a,r,m) = {
  my(g=gcd(r,m), godd=cop(g,2*a), lg=if(godd==1,1,znorder(Mod(a,godd))), P=factor(2*a)[,1]);
  my(E=vector(#P,i, if(a%P[i]==0, valuation(a,P[i]), 6)), out=0);
  forvec(e=vector(#P,i,[0,E[i]]),
    my(D=prod(i=1,#P,P[i]^e[i]), Da=cop(D,a), lD=if(Da==1,1,znorder(Mod(a,Da))), L=lcm([4*a,m,lD,lg]));
    for(M=1,L, if(gcd(M,2*a)!=1,next); my(n=D*M);
      if((n-r)%m==0 && (n-1)%lD==0 && (n-1)%lg==0, out++; break)));
  out
};
print("== (D') must-fail control: same model without the character condition (must be > 0 for every class)");
for(i=1,#cls, my(c=cls[i]); print("a=",c[1]," r=",c[2]," m=",c[3],": D-values reachable without chi = ",reachnochi(c[1],c[2],c[3])));

print("== (E) named pseudoprimes in neighbouring classes (positive controls)");
{
foreach([[3,286],[5,4],[5,124],[5,5662],[13,4],[3,6]], t,
  my(a=t[1], n=t[2]);
  print("a=",a," n=",n," factor=",factor(n)~," a^n==a mod n: ",Mod(a,n)^n==a, "  n mod 104,52,20: ",[n%104,n%52,n%20]));
}
\\ must-fail: 130 = 26 mod 104 is not a base-3 pseudoprime
print("130: 3^130 mod 130 = ", lift(Mod(3,130)^130));
