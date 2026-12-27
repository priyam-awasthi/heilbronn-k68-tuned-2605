"""Independent finite tests for the normalized 68-position source.

Run in the project root using Python 3.10+ and no external packages.
Both auxiliary primes are certified inline. The sampled auxiliary points
come from one admissible translated slab. Finite field arithmetic uses
the irreducible cubic T^3 + T^2 + 1 in characteristics five and seven.
"""
from pathlib import Path
from itertools import product, combinations
from random import Random
from math import gcd, isqrt, comb
import re


def certify_b(b,g,primes):
    # For every prime l dividing b, the multiplicative order of g mod l
    # is exactly b-1. Thus b-1 divides l-1 and l must equal b.
    remaining=b-1
    assert pow(g,b-1,b)==1
    for v in primes:
        assert v>=2 and all(v%d for d in range(2,isqrt(v)+1))
        assert remaining%v==0
        while remaining%v==0:
            remaining//=v
        assert gcd(pow(g,(b-1)//v,b)-1,b)==1
    assert remaining==1


def certify_q(a,n,z):
    # Proth certificate. The displayed power being -1 forces the
    # order of z modulo each prime divisor of q to be divisible by 2^n.
    # Therefore every prime divisor is greater than sqrt(q).
    assert 0<a<2**n and a%2==1
    q=a*2**n+1
    assert pow(z,(q-1)//2,q)==q-1
    return q


def check_floor(r,b,q):
    # At twice-gamma in {0,1,2} all scale comparisons are integral.
    # Gamma=1 tests the algebraic endpoint, not asymptotic decay there.
    k=68
    h=r*(r*b)**(k-1)
    tau=(r*b)**(k-1)//2
    N=h*q
    C=600*4800*k**4
    M=4800*k*k*r**3
    for twice_gamma in (0,1,2):
        numerator=r**twice_gamma*N**3
        m=isqrt(numerator//tau)
        assert tau*m**2<=numerator<tau*(m+1)**2<=4*tau*m**2
        assert C**536*r**(2613+twice_gamma)<=4*m**2
        assert m**2<=24*(2*C)**536*r**(2613+twice_gamma)
        # Compare area, normalized pair deletion squared, and triple
        # deletion after cancelling the same log-square term on both sides.
        assert 16*N**3*r**twice_gamma<=64*m**2*tau
        assert (comb(2*m,2)*16000*r)**2<=(32000*m*q**2*M**(k-1))**2*3*r**twice_gamma
        assert comb(2*m,3)*h*r**2<=m*4*r**twice_gamma*N**3*r**3


def table(s,letter):
    def arr(name):
        return re.search('def '+name+letter+r'.*?:=\s*!\[(.*?)\]',s,re.S).group(1)
    words=[tuple(map(int,t)) for t in re.findall(r'\((\d),\s*(\d),\s*(\d)\)',arr('word'))]
    offsets=list(map(int,arr('off').split(',')))
    weights=list(map(int,arr('wt').split(',')))
    assert len(words)==len(offsets)==len(weights)
    return list(zip(words,offsets,weights))


def check(p):
    s=Path("Submission/GiraudinRows.lean").read_text(encoding="utf-8")
    k=68
    block=s.split("def sourcePositionPolynomialMatrix",1)[1].split("theorem",1)[0]
    assert "Polynomial.C (sourceScale p (x j)) *" in block
    assert "if x = 0 then 1 else (Algebra.norm (ZMod p) x ^ 2)⁻¹" in s
    assert re.findall(r'poly p pos([ABC]) \(term([ABC]) p',block)==[(a,a) for a in "ABC"]
    data=[table(s,a) for a in "ABC"]
    basis=Path("Submission/OrbitContraction.lean").read_text(encoding="utf-8")
    assert "galoisField3Basis p (2 : Fin 3)" in basis
    assert "repr (mono p x a * twist p)" in basis
    assert "shiftedBase p x (wordA z.1)" in s and "base p x (wordB z.1)" in s
    assert "mono p x (wordC z.1) * (twist p)⁻¹" in s
    assert "def posA (z : IA) := 5 * offA z.1 + z.2.val - 2" in s.splitlines()
    assert "def posB (z : IB) := 5 * offB z.1 + z.2.val" in s.splitlines()
    assert "def posC (z : IC) := 5 * offC z.1 + (4 - z.2.val)" in s
    assert all((t**3+t*t+1)%p for t in range(p))

    def mul(x,y):
        c=[0]*5
        for i,j in product(range(3),repeat=2):
            c[i+j]+=x[i]*y[j]
        for j in (4,3):
            c[j-1]-=c[j]
            c[j-3]-=c[j]
        return tuple(v%p for v in c[:3])

    def sub(x,y):
        return tuple((u-v)%p for u,v in zip(x,y))

    def power(x,n):
        z=(1,0,0)
        while n:
            if n&1:
                z=mul(z,x)
            x=mul(x,x)
            n>>=1
        return z

    def trace(x):
        parts=[power(x,p**j) for j in range(3)]
        t=tuple(sum(row)%p for row in zip(*parts))
        assert not t[1] and not t[2]
        return t[0]

    def norm(x):
        z=power(x,1+p+p*p)
        assert not z[1] and not z[2]
        return z[0]

    theta=[power((0,1,0),j) for j in range(5)]
    # Rotate the first row by beta squared and undo this multiplier
    # inside the trace of the third row. Remove two zero coefficients.
    beta2=theta[2]
    invbeta2=power(beta2,p**3-2)
    assert mul(beta2,invbeta2)==(1,0,0)
    def scale(x):
        return pow(norm(x),-2,p) if any(x) else 1

    def encode(x):
        rows=[[0]*k for _ in range(3)]
        for i,blocks in enumerate(data):
            for (a,b,c),d,w in blocks:
                z=power(x,a+b*p+c*p*p)
                if i==0:
                    z=mul(beta2,z)
                    for j in range(3):
                        pos=5*d+j-2
                        if pos<0:
                            assert z[j]==0
                        else:
                            rows[i][pos]+=w*z[j]
                elif i==1:
                    for j in range(3):
                        rows[i][5*d+j]+=w*z[j]
                else:
                    z=mul(invbeta2,z)
                    for j,t in enumerate(theta):
                        rows[i][5*d+4-j]+=w*trace(mul(t,z))
        factor=scale(x)
        rows=[[a*factor%p for a in row] for row in rows]
        if any(x):
            assert rows[0][:3]==[1,0,0]
            assert tuple(rows[1][:3])==power(power(x,p*p),p**3-2)
        return [[a or p for a in row] for row in rows]

    rng=Random(p)
    M=4800*k**2*p**3
    lo=600*k**2*p*p*M
    if p==5:
        b=216090000000024697
        certify_b(b,5,[2,3,7,13,17,83,421,1709])
        eta=3
        q=certify_q(1076879785,7506,eta)
    else:
        assert p==7
        b=1162183881632812501
        certify_b(b,6,[2,3,5,7,11,241,677,3947])
        eta=3
        q=certify_q(1260333319,7798,eta)
    assert p*M<b and lo<b<=2*lo
    B=p*b
    window=B**(k-1)
    h=p*window
    w=q//4000
    shift=q//7
    assert q*q<=8000*w*q and 8000<=q
    assert all(min(i*shift%q,-i*shift%q)>6*w for i in range(1,7))
    invq=pow(q,-1,h)
    Q=(600*4800*k**4)**134*p**602
    assert h<Q<q<=2*Q<=2*h**2 and gcd(h,q)==1
    assert h**2<=q*M**67*p**3
    check_floor(p,b,q)
    N=h*q
    top=b**(k-1)
    invtop=pow(top,-1,p)
    steps=[(*rng.sample(range(3),2),rng.randrange(-b,b)) for _ in range(6)]
    def act(y,reverse=False):
        z=list(y)
        for i,j,w in (reversed(steps) if reverse else steps):
            z[i]=(z[i]+(-w if reverse else w)*z[j])%h
        return z
    seen={}
    columns={}
    tested=0
    for x in product(range(p),repeat=3):
        if not any(x):
            continue
        rows=encode(x)
        fingerprint=tuple(rows[1][:3])
        assert seen.setdefault(fingerprint,x)==x
        for u in (0,M-1,rng.randrange(M)):
            digits=[u]+[rng.randrange(M) for _ in range(k-1)]
            evaluated=[]
            for j,row in enumerate(rows):
                t=0
                for d in reversed(range(k)):
                    t=(t*B+row[d]+(p*digits[d] if j==2 else 0))%h
                evaluated.append(t)
            assert gcd(evaluated[0],h)==1
            mixed=act(evaluated)
            # The input translation is (shift,0,0), the linear map is
            # identity, and eta is nonsquare by the Proth certificate.
            t=tested%w
            v=(shift+t,u,(t*t-eta*u*u)%q)
            y=[v[j]+q*((mixed[j]-v[j])*invq%h) for j in range(3)]
            y[2]+=N
            assert all(y[j]%h==mixed[j] and y[j]%q==v[j] for j in range(3))
            assert 0<=y[0]<N and 0<=y[1]<N and N<=y[2]<2*N
            g=gcd(*y)
            z=act([a//g%h for a in y],True)
            f=(z[2]*pow(z[0],-1,top)*evaluated[0])%top
            assert f==evaluated[2]%top
            for j in range(k-1):
                value=f%b
                assert (value-rows[2][j])%p==0
                assert (value-rows[2][j])//p==digits[j]
                quotient=f//b
                f=(quotient+((-quotient*invtop)%p)*top)//p
            tested+=1
        columns[x]=(fingerprint,evaluated)

    # Repeated labels. With A*s + (A'-A)*t = E*s + (E'-E)*t = 0
    # modulo h and A a unit, the determinant restricts t to multiples
    # of h/g. Verify that every such t kills the first-row difference.
    counts=[0,0,0]
    # Since B^3 divides h and h divides B^68, seeing the exact gcd
    # B^j with j<3 at precision B^3 proves the same gcd at precision h.
    assert h%B**3==0 and B**68%h==0
    low=[(f,A%B**3,E%B**3) for f,(A,E,_) in columns.values()]
    for (f,A,E),(f1,A1,E1) in combinations(low,2):
        j=next(i for i in range(3) if f[i]!=f1[i])
        g=gcd(A*E1-A1*E,B**3)
        assert g==B**j
        # The exceptional coordinate is divisible by J = h / B².
        assert (h//g)%(h//B**2)==0
        assert A1==A and (A1-A)%g==0
        counts[j]+=1
    assert all(counts)

    # Distinct labels. The nearest integer after division by B^67,
    # reduced modulo p, must be the normalized Vandermonde coefficient.
    labels=list(columns)
    zero=(0,0,0)
    # Check the zero-label exception in the determinant lemma too.
    # It never occurs in the sampling law.
    column_zero=[]
    for row in encode(zero):
        t=0
        for d in reversed(row):
            t=(t*B+d)%h
        column_zero.append(t)
    columns[zero]=((),column_zero)
    triples=600
    for case in range(triples):
        x,y,z=rng.sample(labels,3)
        if case>=500:
            x=zero
        (a,d,g),(c,f,i),(e,t,u)=(columns[w][1] for w in (x,y,z))
        det=a*(f*u-i*t)-c*(d*u-g*t)+e*(d*i-g*f)
        v=mul(mul(sub(y,x),sub(z,x)),sub(z,y))
        target=9*norm(v)*scale(x)*scale(y)*scale(z)%p
        assert (det+window//2)//window%p==target!=0
        assert 2*min(det%h,-det%h)>window
    print(f"p={p}, b={b}, q certified ({q.bit_length()} bits): "
          f"{len(seen)} normalized labels, {tested} primitive rays, "
          f"{tested*(k-1)} effective digits, {sum(counts)} minors split as {counts}, "
          f"{triples} distinct triples.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    for p in (5,7):
        check(p)
