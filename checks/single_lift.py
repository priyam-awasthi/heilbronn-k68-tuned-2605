"""Exact integer checks for the extra pair factor when L=1.

Run at the repository root with Python 3.10+. Small tests use M=r^3 and
h=r^2 b to allow complete enumeration of all first digits and cap points.
Another test exhausts all strings in several short models. The final tests
use the actual row width and main modulus and recover all effective digits.
For these checks only coprimality is needed for the auxiliary CRT modulus.
"""
from collections import Counter
from fractions import Fraction
from itertools import product, combinations
from math import gcd
from pathlib import Path
from random import Random
import re


def cap(q):
    d = min(set(range(1, q)) - {n*n % q for n in range(q)})
    V = {(a,b,(1+a*a-d*b*b)%q) for a,b in product(range(q),repeat=2)}
    assert len(V) == q*q and (0,0,0) not in V
    for v,w in combinations(V,2):
        for t in range(2,q):
            assert tuple((x+t*(y-x))%q for x,y in zip(v,w)) not in V
    return V


def shear(column,h,steps,reverse=False):
    """Use elementary row operations, so the common matrix has determinant one."""
    out=list(column)
    for i,j,c in (reversed(steps) if reverse else steps):
        assert i!=j
        out[i]=(out[i]+(-c if reverse else c)*out[j])%h
    return tuple(out)


def crt(a,v,h,q):
    N=h*q
    inv=pow(h,-1,q)
    z=tuple(x+h*(((y-x)*inv)%q) for x,y in zip(a,v))
    assert tuple(x%h for x in z)==a and tuple(x%q for x in z)==v
    return z[0],z[1],z[2]+N


def plane_key(y):
    g=gcd(*y)
    return tuple(t//g for t in y)


def check_small():
    ncases=total=height_q=height_b=tight=0
    for r,b,q in [(2,17,3),(2,19,5),(3,83,5),(3,89,7),(5,631,7)]:
        M=r**3
        B=r*b
        h=r*B
        assert r*M<b and gcd(h,q)==1
        V=cap(q)
        if q==5:
            # Put the two roots t²+1=0 on the z axis.
            V={(z,y,x) for x,y,z in V}
        for A,D,C in [(1,1,1),(r,1,r),(r,r,1),(1,r,r)]:
            # Positive representatives in [1,r]. Higher coefficients need
            # not satisfy any trace identity for this conditional statement.
            stepsets=[[],[(2,0,-1)],[(0,2,7),(1,0,3),(2,1,-2)],
                      [(2,1,-1),(0,1,-1),(1,0,77),(0,2,1299)]]
            if q==5 and A==1:
                # Carry the u=0 residue to the same axis. Both cap
                # points then project to (0,0), attaining the bound.
                inv=pow(A+B*D,-1,h)
                stepsets.append([(1,0,-(D+B*C)*inv),(2,0,-(C+B*A)*inv),
                                 (2,0,1),(0,2,-1)])
            for steps in stepsets:
                ncases+=1
                first={}
                masses=Counter()
                for u in range(M):
                    # Top random digit is invisible modulo h at k=2.
                    source=((A+B*D)%h,(D+B*C)%h,(C+r*u+B*A)%h)
                    transformed=shear(source,h,steps)
                    for v in V:
                        y=crt(transformed,v,h,q)
                        total+=1
                        height_q+=y[2]%q==0
                        height_b+=y[2]%b==0
                        ray=plane_key(y)
                        assert first.setdefault(ray,u)==u
                        masses[ray]+=1
                        # Recover u even from the primitive ray: the omitted
                        # gcd is a unit modulo b, by the nonzero pivot.
                        recovered=shear(ray,b,steps,reverse=True)
                        ratio=recovered[2]*pow(recovered[0],-1,b)%b
                        assert ((A*ratio-C)*pow(r,-1,b))%b==u
                z=len(V)*M
                assert sum(masses.values())==z
                assert max(masses.values())<=2
                tight+=max(masses.values())==2
                assert Fraction(sum(v*v for v in masses.values()),z*z)<=Fraction(2,z)
    assert height_b and height_q and tight
    print(f"{ncases} small conditional laws, {total} lifted columns, "
          f"{height_b} heights zero modulo b and {height_q} zero modulo q. "
          f"The two-column bound was sharp in {tight} laws.")


def evaluate(coeffs,B,h):
    z=0
    for a in reversed(coeffs):
        z=(z*B+a)%h
    return z


def recover_prefix(ray,steps,r,b,k,A,C):
    # The gcd divided out in plane_key is a unit modulo b^j, as
    # the pivot A is a unit and the elementary row operations invert.
    j=k-1
    modulus=b**j
    t=shear(ray,modulus,steps,reverse=True)
    third=A*t[2]*pow(t[0],-1,modulus)%modulus
    z=(third-C)*pow(r,-1,modulus)%modulus
    ds=[]
    # Remove the current digit. Divide by b as an integer, and undo
    # the factor r modulo the remaining power of b.
    for _ in range(j):
        ds.append(z%b)
        z//=b
        modulus//=b
        if modulus>1:
            z=z*pow(r,-1,modulus)%modulus
    return tuple(ds)


def check_full_strings():
    total=rays=distinct=0
    for r,b,q,k,M in [(2,11,3,5,4),(3,17,5,4,5),(5,23,7,5,3),(7,37,5,4,4)]:
        assert r*M<b
        B=r*b
        h=r*B**(k-1)
        V=sorted(cap(q))
        # Truncate deterministic digits to the same width.
        A=evaluate(([r,1]*k)[:k],B,h)
        C=evaluate(([1,r]*k)[:k],B,h)
        steps=[(1,0,-4),(0,2,b+1),(2,1,-2*r)]
        states={}
        frequencies=Counter()
        for ds in product(range(M),repeat=k):
            total+=1
            Y=(C+r*evaluate(ds,B,h))%h
            key=(Y%(b**(k-1)),ds[-1])
            assert key not in states
            states[key]=ds
            for v in V:
                y=crt(shear((A,1,Y),h,steps),v,h,q)
                ray=plane_key(y)
                assert recover_prefix(ray,steps,r,b,k,A,C)==ds[:-1]
                frequencies[ray]+=1
                rays+=1
        assert max(frequencies.values())<=2*M
        assert all(w%M==0 for w in frequencies.values())
        denom=M**(k-1)*len(V)
        assert Fraction(sum(f*f for f in frequencies.values()),(M*denom)**2)<=Fraction(2,denom)
        distinct+=len(frequencies)
    print(f"{total} strings, {rays} CRT lifts, {distinct} projected fibres. All effective digits recovered.")


def check_large(k):
    rng=Random(149)
    total=0
    for r,q in [(5,7),(7,11),(11,5)]:
        M=4800*k*k*r**3
        # The numerical test modulus below lies in the same interval as
        # the proof's b. It is coprime to r*q and to every allowed pivot.
        lo=600*k*k*r*r*M
        b=lo+1
        while gcd(b,q)!=1 or any(gcd(b,n)!=1 for n in range(1,r+1)):
            b+=1
        assert r*M<b and lo<b<=2*lo
        B=r*b
        h=r*B**(k-1)
        V=sorted(cap(q))
        for _ in range(4):
            rows=[[rng.randint(1,r) for i in range(k)] for j in range(3)]
            steps=[(*rng.sample(range(3),2),rng.randrange(-b,b)) for _ in range(8)]
            for u in [0,M-1]+[rng.randrange(M) for _ in range(5)]:
                digits=[u]+[rng.randrange(M) for _ in range(k-1)]
                src=[]
                for j,coeffs in enumerate(rows):
                    x=0
                    for i in reversed(range(k)):
                        x=(x*B+coeffs[i]+(r*digits[i] if j==2 else 0))%h
                    src.append(x)
                y=crt(shear(src,h,steps),rng.choice(V),h,q)
                ray=plane_key(y)
                A=evaluate(rows[0],B,h)
                C=evaluate(rows[2],B,h)
                assert recover_prefix(ray,steps,r,b,k,A,C)==tuple(digits[:-1])
                total+=1
    print(f"k={k}: first {k-1} digits recovered on all {total} full-width tests.")


def check_power(k):
    target=Path("Submission.lean").read_text(encoding="utf-8")
    n,d=map(int,re.search(r'\.Bound \(\((\d+) : ℚ\) / (\d+)\)',target).groups())
    eta=Fraction(n,d)
    D=39*(k-1)-10
    assert Fraction(4,39*(k-1)+2)<eta<Fraction(4,D+2)
    gamma=D*eta/(4-2*eta)
    assert 0<gamma<1 and 2*gamma==eta*(gamma+Fraction(D,2))
    for j in set((2,3,8,k-1)):
        for r in (5,7,11):
            C=600*k*k*4800*k*k
            for b in (C*r**5+1,2*C*r**5):
                B=r*b
                h=r*B**j
                tau=B**j//2
                M=4800*k*k*r**3
                Q=C**(2*j)*r**(9*j-1)
                for q in (Q+1,2*Q):
                    assert h<q and h*h<=q*M**j*r**3
                    N=h*q
                    U=r**3*B**(2*j)*Q**3
                    assert U*tau<=N**3<=24*U*tau
                    assert C**(8*j)*r**(39*j)<=U<=4**j*C**(8*j)*r**(39*j)
                    # Compare squared pair budgets without floating-point powers.
                    assert N**3==h**3*q**3
                    assert N**3*r**2<=3*tau*q**4*M**(2*j)
    print(f"Sample scale and strict exponent checked exactly for k={k}.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    source=Path("Submission/GiraudinPrimeParameters.lean").read_text(encoding="utf-8")
    k=int(re.search(r'def giraudinRowWidth .*?4800 \* (\d+)\^2',source).group(1))
    check_small()
    check_full_strings()
    check_large(k)
    check_power(k)
