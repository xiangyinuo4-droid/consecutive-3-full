\\ PARI/GP 2.17.2. Complete Thue equations for 2 <= A*B <= limit.
\\ A positive solution of absolute difference 1 corresponds to one of the
\\ two same-sign quadrants of the signed equation with right hand side +1.
radical(n) = factorback(factor(n)[,1]);
verify(limit) = {
  my(pairs = 0, positive_pairs = 0, full = 0);
  for(product = 2, limit,
    if(vecmax(factor(product)[,2]) > 2, next);
    fordiv(product, a,
      my(b = product/a);
      if(a>b || gcd(a,b)!=1, next);
      pairs++;
      my(tnf = thueinit('x^3-a^2*b, 1));
      my(sol = thue(tnf, a^2));
      for(i = 1, #sol,
        my(u = sol[i][1], v = sol[i][2]);
        if(u%a || u*v<=0, next);
        positive_pairs++;
        if((u/a)%radical(a)==0 && v%radical(b)==0,
          full++; print("candidate ", [a,b,abs(u/a),abs(v)]));
      );
    );
  );
  print([limit,pairs,positive_pairs,full]);
};
verify(1024)
