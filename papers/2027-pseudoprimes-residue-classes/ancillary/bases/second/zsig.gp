\\ Prime factors of Phi_p(a) (the primitive prime divisors of a^p - 1, plus p when p | a - 1)
default(parisize, 2*10^9);
f(a,p) = { my(F = factor(polcyclo(p, a))); for(i=1, #F~, my(q=F[i,1]); print(a, " p=", p, " q=", q, " ord=", znorder(Mod(a,q)), " isprime=", isprime(q))); };
f(19,19);
f(31,31);
f(26,13);
f(11,11);
