\\ Read the OEIS lists of even base-3 (A130433) and base-5 (A090082) pseudoprimes below 10^12
\\ (existing tables, read only) and check them against Proposition C. Run: gp -q tables.gp < /dev/null
chk(file, a, cls) = {
  my(v = readvec(file), bad=0, inc=vector(#cls), cnt=Map(), M=cls[1][2]);
  for(i=1,#v, my(n=v[i]);
    if(n%2 || isprime(n) || Mod(a,n)^n != a, bad++);
    for(j=1,#cls, if(n % cls[j][2] == cls[j][1], inc[j]++)));
  print("base ",a,": ",#v," entries; failing (even, composite, a^n==a): ",bad," (must be 0)");
  for(j=1,#cls, print("  entries in ",cls[j][1]," mod ",cls[j][2],": ",inc[j]));
  v
};
\\ obstructed classes (Theorem 1.3 and the census of the paper) first, then admissible neighbours (positive controls)
v3 = chk("a3even.txt", 3, [[26,104],[26,208],[130,208],[26,52],[78,104],[0,4]]);
v5 = chk("a5even.txt", 5, [[8,20],[12,20],[22,44],[4,20],[16,20],[2,20],[6,20],[14,20],[18,20],[10,20],[0,8]]);
\\ distribution of the base-5 even entries mod 20 and of base-3 entries mod 104 (only classes that occur)
d5 = vector(20); for(i=1,#v5, d5[v5[i]%20+1]++); print("base 5 entries by class mod 20 (class:count): ", select(t->t[2]>0, vector(20,i,[i-1,d5[i]])));
d3 = vector(104); for(i=1,#v3, d3[v3[i]%104+1]++); print("base 3 entries by class mod 104: ", select(t->t[2]>0, vector(104,i,[i-1,d3[i]])));
\\ must-fail control of the detector: plant fake entries in the excluded classes; they must be counted and must fail
fake = [130, 26+104*5, 8+20*7, 12+20*11];
print("planted fakes: ", vector(#fake,i,[fake[i], fake[i]%104, fake[i]%20, Mod(if(fake[i]%104==26,3,5),fake[i])^fake[i] == if(fake[i]%104==26,3,5)]));
print("== must-fail control: the same check on the lists with two planted fakes each in the excluded classes");
w3 = chk("a3fake.txt", 3, [[26,104],[26,208],[130,208]]);
w5 = chk("a5fake.txt", 5, [[8,20],[12,20]]);
