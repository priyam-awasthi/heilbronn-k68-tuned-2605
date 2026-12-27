"""Independent exact tests for block selection and integer determinants."""
from collections import Counter
from itertools import product, permutations
from functools import lru_cache
from random import Random
from pathlib import Path
import re
from orbits import parse_table

if not __debug__:
    raise SystemExit("Run without -O so assertions are active.")

src = Path("Submission/GiraudinRows.lean").read_text(encoding="utf-8")
def layout(which):
    words=re.search(r'def word'+which+r'.*?:=\s*!\[(.*?)\]',src,re.S).group(1)
    ws=[int(''.join(i)) for i in re.findall(r'\((\d),\s*(\d),\s*(\d)\)',words)]
    def nums(name):
        vals=re.search(r'def '+name+which+r'.*?:=\s*!\[(.*?)\]',src,re.S).group(1)
        return list(map(int,vals.split(',')))
    hs,wt=nums('off'),nums('wt')
    assert len(ws)==len(set(ws))==len(hs)==len(set(hs))==len(wt)
    return list(zip(ws,hs,wt))

LA,LB,LC = map(layout,'ABC')
edges = parse_table(Path('Submission/TraceExpansion.lean'))
K=68
target=K-1
assert LA[0]==(222,0,1) and LB[0]==(221,0,1)
picks = [tuple(map(int,v)) for v in re.findall(r'\((\d+),\s*(\d+),\s*(\d+)\)',
                  src.split("def pick :")[1].split(']')[0])]
assert len(picks)==14 and len(set(picks))==14
count=selected=repeated=0
for (c,(z,v,l)),(b,(y,u,h)),(a,(x,t,g)) in product(enumerate(LC),enumerate(LB),enumerate(LA)):
    hit=t+u+v==13
    assert (hit and x!=y)==((c,b,a) in picks)
    if hit and x==y:
        assert (x,y,z)==(12,12,202)
        repeated+=1
    if hit and x!=y:
        assert (g*h*l)%3==0
        selected+=1
        assert edges[picks.index((c,b,a))]==(x,y,z,g*h*l//3)
    for i,j,s in product(range(3),range(3),range(5)):
        da,db,dc=max(5*t+i-2,0),5*u+j,5*v+4-s
        assert 0<=da<K and 0<=db<K and 0<=dc<K
        if t==0 and i<2:
            # The first word is 222, so these two coordinates of β²·Nm² are zero.
            assert x==222
        else:
            assert (da+db+dc==target)==(hit and i+j==s)
        count+=1
assert selected==14 and repeated==1
print(f"Verified {count} placement cases. {selected} nondegenerate blocks and {repeated} block with repeated rows.")

def check(p):
    # Polynomial basis 1, t, t^2 over F_p with t^3 + a*t + b = 0.
    a,b=next((a,b) for a,b in product(range(p),range(1,p))
             if all((t**3+a*t+b)%p for t in range(p)))
    one=(1,0,0)
    zero=(0,0,0)
    gen=(0,1,0)

    def mul(X,Y):
        x,y,z=X
        u,v,w=Y
        c3=y*w+z*v
        c4=z*w
        return ((x*u-b*c3)%p,(x*v+y*u-a*c3-b*c4)%p,(x*w+y*v+z*u-a*c4)%p)
    def sub(X,Y): return tuple((x-y)%p for x,y in zip(X,Y))
    def power(X,k):
        r=one
        while k:
            if k&1: r=mul(X,r)
            X=mul(X,X)
            k>>=1
        return r
    def trace(X):
        return (3*X[0]-2*a*X[2])%p
    def norm(X):
        v=power(X,1+p+p*p)
        assert v[1:]==(0,0)
        return v[0]
    def relabel(X): return power(power(X,p*p),p**3-2)

    elements=list(product(range(p),repeat=3))
    assert len(set(map(relabel,elements)))==p**3
    fibers=Counter(relabel(x)[0] for x in elements[1:])
    assert fibers[0]==p*p-1 and all(fibers[j]==p*p for j in range(1,p))
    for x in elements:
        assert power(x,2+2*p+p*p)[0]==norm(x)**2*relabel(x)[0]%p
    print(f"p={p}: all {p**3} labels and {p} fibers verified.")

    def scale(X):
        return pow(norm(X)**2,-1,p) if X!=zero else 1
    def mon(X,a):
        return power(X,a//100+(a//10%10)*p+(a%10)*(p*p))
    @lru_cache(None)
    def row(X,i):
        coeff=Counter()
        if i<2:
            for a,h,w in (LA if i==0 else LB):
                value=mon(X,a)
                if i==0: value=mul(power(gen,2),value)
                for j,q in enumerate(value):
                    if h==0 and i==0 and j<2:
                        assert q==0
                    coeff[max(5*h+j-(2 if i==0 else 0),0)]+=w*q
        else:
            for a,h,w in LC:
                for j in range(5):
                    pos=5*h+4-j
                    coeff[pos]+=w*trace(mul(power(gen,(j-2)%(p**3-1)),mon(X,a)))
        assert min(coeff)>=0 and max(coeff)<K
        vals={k:scale(X)*v%p for k,v in coeff.items() if v%p}
        expected=scale(X)*(norm(X)**2,relabel(X)[0]*norm(X)**2,-trace(mul(power(gen,2),mon(X,102))))[i]%p
        assert vals.get(0,0)==expected
        if X!=zero and i==0:assert [vals.get(j,0) for j in range(3)]==[1,0,0]
        if X!=zero and i==1:assert tuple(vals.get(j,0) for j in range(3))==relabel(X)
        return vals

    def det(X,Y,Z):
        result=0
        for perm in permutations(range(3)):
            i,j,k=perm
            r,s,t=tuple(row((X,Y,Z)[q],idx) for idx,q in enumerate(perm))
            sign=(j-i)*(k-i)*(k-j)//2
            result+=sign*sum(c*d*t.get(target-u-v,0) for u,c in r.items() for v,d in s.items())
        return result%p
    rng=Random(p)
    triples=[tuple(rng.sample(elements,3)) for _ in range(498)]+[(one,gen,zero),(one,gen,gen)]
    for X,Y,Z in triples:
        vandermonde=mul(mul(sub(Y,X),sub(Z,X)),sub(Z,Y))
        expected=9*norm(vandermonde)*scale(X)*scale(Y)*scale(Z)%p
        assert det(X,Y,Z)==expected, (p,X,Y,Z)
    print(f"p={p}: all {len(triples)} full determinant coefficient tests passed.")

    # Build actual integer columns from the positive residue representatives.
    # B is taken just above the deterministic size threshold. Primality of
    # B/p is not needed for this particular determinant-window statement.
    M=4800*K*K*p**3
    B=p*(600*K*K*p*p*M+1)
    period=p*B**target
    def column(X):
        rows=[]
        for i in range(3):
            values=row(X,i)
            v=0
            for j in reversed(range(K)):
                digit=values.get(j,p)
                if i==2: digit+=p*rng.randrange(M)
                v=(B*v+digit)%period
            rows.append(v)
        return rows
    for _ in range(100):
        X,Y,Z=rng.sample(elements[1:],3)
        (f,g,h),(i,j,k),(l,m,n)=map(column,(X,Y,Z))
        detval=(f*(j*n-k*m)-g*(i*n-k*l)+h*(i*m-j*l))%period
        assert 2*min(detval,period-detval)>B**target
    print(f"p={p}: 100 integer determinant-window tests passed.")

if __name__=="__main__":
    if not __debug__: raise SystemExit("Run without -O so assertions are active.")
    for p in (5,7,11,13,17,19): check(p)
