"""Independent finite tests for NormalScore.lean, with no Lean dependencies.

Run with Python 3.10+ and no optimization.  The default test enumerates
normalBox(2), evaluating the line definition directly and checking selected divisibility filters up to N = 3.  Add --full to
also test every primitive normal in normalBox(2*N) for N = 1, 2, 3,
using NumPy.  Repeated normals across nested boxes count separately.
"""
from argparse import ArgumentParser
from itertools import product
from math import gcd, log

MODULI=(1,2,3,4,5,7,9,13,16,19,29,53,79)
INDICES=[(i,j,k) for i,j,k in product(range(3),repeat=3) if k!=i and k!=j]


def on_line(x,i,j,q):
    # Coefficient in a*(e_i - e_j) must equal x_i if i != j.
    # For i == j this line consists just of the zero vector.
    return all((x[t] - x[i]*((t==i)-(t==j)))%q==0 for t in range(3))


def direct():
    groups={}
    count=0
    for x in product(range(-8,9),repeat=3):
        if 0 in x or gcd(*x)!=1:
            continue
        count+=1
        ns=sum(t*t for t in x)
        R=1<<((ns.bit_length()-1)//2)
        assert R*R<=ns<4*R*R
        for q in MODULI:
            lines=sum(on_line(x,i,j,q) for i,j,k in INDICES)
            flags=sum(v%q==0 for v in x) if sum(x)%q==0 else 0
            assert lines==(12 if q==1 else 2*flags)
            numerator=1+q*q*lines
            # Lower shell bounds without floating point operations.
            assert ns**3<=(125*R**3*numerator)**2
            if lines:
                assert q**4*ns**3<=(512*R**3*numerator)**2
            key=q,R
            groups[key]=groups.get(key,0)+numerator
    assert count==3512
    for (_,R),num in groups.items():
        assert num<=(125+27*512)*R**3
    print(f'Direct line counts and shell bounds passed for {count} primitive normals and {len(MODULI)} moduli.')


def sparse():
    # By symmetry the coordinate carrying the divisor can be fixed at zero.
    # Check every position of the coordinate outside the exceptional pair.
    groups=active=overlap=separate=0
    for N,d in ((1,1),(1,3),(1,8),(2,8),(2,27),(3,64)):
        K=8*N*N
        ys=[n for n in range(-K,K+1) if n!=0]
        xs=[n for n in ys if n%d==0]
        shells={}
        for x in product(xs,ys,ys):
            if gcd(*x)!=1:
                continue
            ns=sum(t*t for t in x)
            R=1<<((ns.bit_length()-1)//2)
            assert R*R<=ns<4*R*R
            shells.setdefault(R,[]).append((x,sum(x),ns))
        for q in MODULI:
            if gcd(d,q)!=1:
                continue
            total=0.
            for R,T in sorted(shells.items()):
                groups+=1
                assert len(T)*d<=512*R**3
                events=[[] for _ in range(3)]
                shell=0
                for x,s,ns in T:
                    hits=0
                    if s%q==0:
                        for l in range(3):
                            if x[l]%q==0:
                                hits+=1
                                events[l].append((x,s))
                    assert hits==3 if q==1 else hits<=1
                    num=1+q*q*(12 if q==1 else 2*hits)
                    shell+=d*num
                    total+=d*num/(ns**1.5)
                assert shell<=(512+27*512)*R**3
                for l,E in enumerate(events):
                    if not E:
                        continue
                    active+=1
                    if l==0:
                        a,b,j=d*q,1,1
                        if q>1:
                            overlap+=len(E)
                    else:
                        a,b,j=d,q,l
                        if q>1:
                            separate+=len(E)
                    assert max(a,b,q)<=2*R
                    assert a*b==d*q
                    image=set()
                    for x,s in E:
                        assert x[0]%a==x[j]%b==s%q==0
                        u,v,w=x[0]//a,x[j]//b,s//q
                        assert abs(u)<=2*R//a and abs(v)<=2*R//b and abs(w)<=6*R//q
                        image.add((u,v,w))
                    assert len(image)==len(E)
                    # Use exact integer cardinalities of the three quotient intervals.
                    cap=(2*(2*R//a)+1)*(2*(2*R//b)+1)*(2*(6*R//q)+1)
                    assert len(E)<=cap and cap*d*q*q<=504*R**3
            assert total<=4*(512+27*512)*log(4*N)/log(2)
    assert overlap and separate
    print(f'Divisibility counts: {groups} shells, {active} active line cases, '
          f'{overlap} coincident and {separate} distinct constrained coordinates.')


def full():
    import numpy as np
    rng=np.random.default_rng(413)
    boxes=shells=lines=preds=0
    for N in (1,2,3):
        K=8*N*N
        xs=np.arange(-K,K+1,dtype=np.int32)
        xs=xs[xs!=0]
        X=np.stack(np.meshgrid(xs,xs,xs),axis=-1).reshape(-1,3)
        X=X[np.gcd.reduce(X,axis=1)==1]
        boxes+=len(X)
        sigma=X.sum(axis=1)
        ns=(X*X).sum(axis=1)
        R=2**np.floor(np.log2(ns)*.5).astype(np.int32)
        assert np.all(R*R<=ns) and np.all(4*R*R>ns)
        assert np.all(np.abs(X)<=2*R[:,None])
        for q in MODULI:
            mask=X%q==0
            event=sigma%q==0
            E=[mask[:,k]&event for k in range(3)]
            assert q==1 or np.max(np.sum(E,axis=0))<=1
            num=1+q*q*(12 if q==1 else 2*np.sum(E,axis=0))
            score=num/(ns**1.5)
            bound=4*(125+27*512)*log(4*N)/log(2)
            assert np.all(score>=0) and score.sum()<=bound
            for ri in np.unique(R):
                sh=R==ri
                shells+=1
                assert int(sh.sum())<=125*int(ri)**3
                assert score[sh].sum()<=125+27*512
                for k in range(3):
                    lines+=1
                    assert int((E[k]&sh).sum())*q*q<=512*int(ri)**3
            for h in (2,25,113):
                c=rng.integers(low=0,high=h,size=3)
                P=(X@c)%h==0
                Z=score[P].sum()
                for r in np.unique(R[P]):
                    preds+=1
                    T=P&(R==r)
                    assert int(T.sum())<=125*int(r)**3*Z
                    for k in range(3):
                        assert int((E[k]&T).sum())*q*q<=512*int(r)**3*Z
    print(f'{boxes*len(MODULI)} normal-modulus pairs, {shells} shells, {lines} exceptional counts and {preds} nonempty restricted shells passed.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions are active.')
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true',help='also run the large NumPy enumeration')
    args=parser.parse_args()
    direct()
    sparse()
    if args.full:
        full()
