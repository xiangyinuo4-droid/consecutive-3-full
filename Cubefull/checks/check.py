"""Exact rational checks of the constants and symbolic identities.
Run with Python 3 and SymPy. No numerical integration or floating-point comparisons.
The cited spectral theorem and local pivot estimates are external inputs.
"""
from fractions import Fraction as Q
import sympy as sp

def require(test):
    if not test:
        raise ArithmeticError("certificate failed")

def logbox(t):
    t = Q(t)
    require(t >= 1)
    k = 0
    while t >= 2:
        t /= 2
        k += 1
    def small(x):
        z = (x-1)/(x+1)
        s = 2*sum(z**(2*j+1)/(2*j+1) for j in range(16))
        return (s, s+2*z**33/(33*(1-z*z)))
    return tuple(k*a+b for a,b in zip(small(Q(2)),small(t)))

def lo(t): return logbox(t)[0]
def hi(t): return logbox(t)[1]

x,y,t,a,b=sp.symbols("x y t a b")
N=(x-1)*(x+3)**3
D=(x+1)*(x-3)**3
F=N/D
def same(u,v): require(sp.cancel(u-v)==0)
same(N-D,16*x**3)
same(F.subs(x,-x),1/F)
same(sp.diff(F,x),-16*x**2*(x**2-9)**2/D**2)
same((b*N-a*D)/(b-a),x**4-8*(a+b)*x**3/(a-b)+18*x**2-27)
same(N.subs(x,1+4/t)-16*a*(1+4/t)**3,
     -16*a/t**4*(t*(t+4)**3-16/a*(1+t)**3))
same(sp.diff(t*(t+4)**3-16/a*(1+t)**3,t),
     4*(t+1)*(t+4)**2-48/a*(t+1)**2)
same(F.subs(x,1+4*y),16*y*(y+1)**3/((2*y+1)*(2*y-1)**3))
same(F.subs(x,3*y-3),(3*y-4)*y**3/((3*y-2)*(y-2)**3))
same(y*sp.diff(F.subs(x,3*y-3),y)/F.subs(x,3*y-3),
     3+3*y/(3*y-4)-3*y/(3*y-2)-3*y/(y-2))
# The reciprocal used at p=3; W denotes the signed parameter here.
W=sp.Symbol("W")
quartic=x**4-W*x**3+18*x**2-27
same((t**4-6*t**2+W*t-3).subs(t,3/x),-3*quartic/x**4)
same((x-(t**3-6*t+W)).subs(t,3/x),quartic/x**3)
# For p=2 and m>4 the substitution Y=-1+tau*z gives a simple cubic mod 2.
z=sp.Symbol("z")
P=y*(y+1)**3-t**3*(2*y+1)*(2*y-1)**3
Pscaled=sp.cancel(P.subs(y,-1+t*z)/t**3)
require(sp.Poly(Pscaled.subs(t,0)-z**3+1,z,modulus=2).is_zero)
require(sp.gcd(sp.Poly(z**3-1,z,modulus=2),sp.Poly(3*z**2,z,modulus=2)).degree()==0)
# One signed identity and its integral-error elimination, used at 2 and p >= 5.
X,Z=4*y+1,y+1
same(N.subs(x,X),256*y*Z**3)
same((N-16*(a-b)*a*x**3).subs(x,X),256*(y*Z**3-(a-b)*a*X**3/16))
same(X*Z+3*X*y-12*y*Z,(2*y-1)**2)
ly,lz,lx,lq=sp.symbols("ly lz lx lq")
same(X*Z*(ly+3*lz-lq-3*lx)-3*X*(Z*lz-y*ly)+3*Z*(X*lx-4*y*ly),
     (2*y-1)**2*ly-X*Z*lq)
same(2*((x-1)/4)-1,(x-3)/2)
same((x**4-W*x**3+18*x**2-27).subs({x:1,W:16*a-8}),-16*a)
# For the second orientation the signed quantity (A-B)*A replaces a.
print("PASS: scaled signed identity and logarithmic elimination")
def mass(l,h): return Q(1,l)-Q(1,h)
require(2*mass(1,4)==Q(3,2))
require(4*mass(2,4)==1 and 4*mass(3,4)==Q(1,3))
require((1-Q(3,4))==Q(1,4) and Q(3,4)-Q(1,3)==Q(5,12))
print("PASS: reciprocal at 3, scaled cubic at 2, spectral normalization")
print("PASS: map, derivative, sign reversal, local substitutions")

# Rational integration of the lower envelope of three affine functions.
S=[hi(2)/2-lo(3)/4, hi(2)/2+hi(3)/4]
require(S[0]<Q(".072") and S[1]<Q(".6213"))
R=[Q(".0682"),Q(".0318")]
require(sum(R)==Q(1,10))
def gain(c,d,w,j):
    c,d,w=map(Q,(c,d,w))
    lines=[(w,0),(0,d),(-w,2*c)]
    cuts=sorted({Q(1),Q(4)}|{u for u in (d/w,c/w,(2*c-d)/w) if 1<u<4})
    val=-w*S[j]
    for l,h in zip(cuts,cuts[1:]):
        m,k=min(lines,key=lambda pair: pair[0]*(l+h)/2+pair[1])
        val+=m*(lo(h/l) if m>=0 else hi(h/l))+k*(1/l-1/h)
    return val*Q(2,3)
for j in [0,1]:
    base=gain(3,2,["1.36","1.04"][j],j)
    inc=gain(1,1,[".48",".37"][j],j)
    even=gain("1.75",".5",[".5",".27"][j],j)
    require(base>12*R[j] and inc>4*R[j] and even>3*R[j])
    require(base>Q([".8190",".3821"][j]))
    require(inc>Q([".3097",".1552"][j]))
    require(even>Q([".226",".0955"][j]))
    print("PASS: type",j,"base > 12 rate, increment > 4 rate, even order 3 > 3 rate")
require(gain("1.5",".5",".5",0)>Q(".226"))
def loss3(ell): return 5*ell/18+max(0,(2*ell-1)/9)
# [B, Lemma 4.2(ii)] at p=3. Check the pivot arithmetic at each
# breakpoint, inside each affine piece, and at both losses used in §5.
lower,upper,isolated=mass(1,Q(4,3)),mass(3,4),mass(Q(4,3),3)
total=2*mass(1,4)
require((lower,upper,isolated)==(Q(1,4),Q(1,12),Q(5,12)))
def paired3(r):
    first=min(Q(1),3*r)
    weak_second=min(Q(0),first-r)
    second=Q(0) if 3*r<=1 else min(3*r-1,1-r)
    def score(v):
        return (-lower*r+upper*(first+v)-isolated*r)/total
    return score(weak_second),score(second)
for r in (Q(0),Q(1,6),Q(1,3),Q(2,5),Q(1,2),Q(3,4),Q(1),Q(7,6)):
    weak,strong=paired3(r)
    require(strong==-loss3(r))
    require(strong-weak==max(Q(0),min(3*r-1,1-r))/18)
weak,strong=paired3(Q(1,2))
require((weak,strong,strong-weak)==(-Q(1,6),-Q(5,36),Q(1,36)))
print("PASS: p=3 paired pivots at loss 1/2, -1/6 + 1/36 = -5/36")
require(loss3(Q(1))==Q(7,18) and loss3(Q(7,6))==Q(17,36))
require(3*R[0]-(Q(".226")+Q(1,2))/4+Q(17,48)<Q(7,18))
print("PASS: total loss at 3 <= 7/18")

# Recheck the constant in [B] (4.4) from its formula in section 4.2.
# Euler: H_n - log n - 1/(2n) < gamma by strict convexity of 1/x.
# Machin: pi=16 arctan(1/5)-4 arctan(1/239).
def atan_sum(q,k):
    return sum(Q((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(k))
pi_lower=16*atan_sum(5,8)-4*atan_sum(239,3)
n=1000
gamma_lower=sum(Q(1,i) for i in range(1,n+1))-hi(n)-Q(1,2*n)
phi_upper=(69*hi(2)-7*lo(3)-15*lo(5)-9*(gamma_lower+lo(2*pi_lower)))/18
require(phi_upper<Q("-.31891"))
print("PASS: Phi < -0.31891")

M=2**54
r=Q(1,2**15)
require(27/r**3 + 18/r < 2**50)
require(16*M-8 > 2**57 and 2**57 > 2**51+2*r)
require(16*M-8-3*r>2**54 and 3*r<8)
require(Q(3,8)*Q(1,2**10)+Q(1,8)*Q(1,2**36)<Q(".0004"))
rhs=hi(2)/3+hi(3)/4+Q(".0004")-Q(".31891")+Q(7,18)*hi(3)+Q(1,10*(M-1))
require(rhs<Q(".615")<Q(".623")<54*lo(2)/60)
print("PASS: log(M)/60 < 0.615 < 0.623 < 54 log(2)/60 for a hypothetical M >= 2^54")
