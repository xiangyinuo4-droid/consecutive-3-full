\\ PARI/GP 2.17.2. Test the cube-free coefficient product A*B, not the endpoints.
\\ Run with gp -q -f -s 128000000 verify-3full-10000.gp </dev/null
radical(n) = factorback(factor(n)[,1]);

\\ If p divides a, then b*y^3 is +/-1 mod p^3.
\\ At p = 3 this implies b = +/-1 mod 9. At p = 1 mod 3 it requires
\\ b to be a nonzero cube mod p. Negation preserves cubes.
cube_ok(a,b) = {
  my(primes = factor(a)[,1]);
  for(i=1,#primes,
    my(p = primes[i]);
    if(p==3 && b%9!=1 && b%9!=8, return(0));
    if(p%3==1 && Mod(b,p)^((p-1)/3)!=1, return(0));
  );
  return(1);
};

\\ Cubes mod 7 are 0, +1, -1. Negation interchanges the two signs.
seven_ok(a,b) = {
  for(x=-1,1,for(y=-1,1,if((a*x-b*y-1)%7==0, return(1))));
  return(0);
};

verify(limit) = {
  my(pairs=0, solved=0, roots=0, full=0);
  for(product=2,limit,
    if(vecmax(factor(product)[,2])>2, next);
    fordiv(product,a,
      my(b=product/a);
      if(a>b || gcd(a,b)!=1, next);
      pairs++;
      if(!seven_ok(a,b) || !cube_ok(a,b) || !cube_ok(b,a), next);
      my(tnf=thueinit('x^3-a^2*b,1));
      my(sol=thue(tnf,a^2));
      solved++;
      for(i=1,#sol,
        my(u=sol[i][1],v=sol[i][2]);
        if(u%a || u*v<=0, next);
        my(x=abs(u/a), y=abs(v));
        if(abs(a*x^3-b*y^3)!=1, error("bad solution"));
        roots++;
        if(x%radical(a)==0 && y%radical(b)==0,
          full++; print("candidate ",[a,b,x,y]));
      );
    );
    if(product%500==1 || product==1023, print("checkpoint ",[product,pairs,solved,roots,full]));
  );
  print("final [bound, coefficient pairs, Thue equations, positive solutions after sieve, 3-full pairs] = ",[limit,pairs,solved,roots,full]);
};
verify(10000)
