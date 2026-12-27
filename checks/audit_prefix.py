from itertools import product, permutations
from collections import Counter
from pathlib import Path
from random import Random
import re
def parse(src,c):
    def arr(name):
        return re.search(r'def '+name+c+r'.*?:=\s*!\[(.*?)\]',src,re.S).group(1)
    words=[tuple(map(int,t)) for t in re.findall(r'\((\d),\s*(\d),\s*(\d)\)',arr('word'))]
    offsets=list(map(int,arr('off').split(',')))
    weights=list(map(int,arr('wt').split(',')))
    return list(zip(words,offsets,weights,strict=True))
src=Path('Submission/GiraudinRows.lean').read_text()
A,B,C=map(lambda c:parse(src,c),'ABC')
assert 'if x = 0 then 1 else (Algebra.norm (ZMod p) x ^ 2)⁻¹' in src
assert 'Polynomial.C (sourceScale p (x j)) *' in src
for k,L in enumerate((A,B)):
    shift=2 if k==0 else 0
    pos=[5*d+i-shift for w,d,v in L for i in range(3)]
    assert [t for t in pos if t<5-shift]==list(range(-shift,3-shift))
    assert max(pos)<68
    assert L[0]==((2,2,2-k),0,1)
# Only the two identically zero coefficients yield negative degrees.
touch=[(5*x+i-2,5*y+j,5*z+4-s,i,j,s) for (_,x,_),(_,y,_),(_,z,_) in product(A,B,C)
       for i,j,s in product(range(3),range(3),range(5))]
assert all((a+b+c==67)==((a+2)//5+b//5+c//5==13 and i+j==s)
           for a,b,c,i,j,s in touch if a>=0)
assert all(a>=0 or (a<0 and i in (0,1)) for a,*_,i,j,s in touch)
def check(p,a,b,c,rng):
    # polynomial X^3+aX^2+bX+c is irreducible
    def mul(X,Y):
        x,y,z=X;u,v,w=Y
        t0=x*u;t1=x*v+y*u;t2=x*w+y*v+z*u;t3=y*w+z*v;t4=z*w
        t3-=a*t4
        return ((t0-c*t3)%p,(t1-c*t4-b*t3)%p,(t2-b*t4-a*t3)%p)
    def power(x,n):
        ans=(1,0,0)
        while n:
            if n&1:ans=mul(x,ans)
            x=mul(x,x);n>>=1
        return ans
    def emb(x):return (x,0,0)
    # Trace calculated independently, via multiplication matrix
    def trace(x):return sum(mul(x,m)[i]for i,m in enumerate(((1,0,0),(0,1,0),(0,0,1))))%p
    def norm(x):
        u,v,w=x
        v0,v1,v2=mul(x,(0,1,0))
        w0,w1,w2=mul(x,(0,0,1))
        return (u*(v1*w2-v2*w1)-v*(v0*w2-v2*w0)+w*(v0*w1-v1*w0))%p
    def sub(x,y):return tuple((a-b)%p for a,b in zip(x,y))
    twist=mul((0,1,0),(0,1,0))
    inverse=power(twist,p**3-2)
    assert mul(inverse,twist)==(1,0,0)
    def generate(x,full):
        n=norm(x)
        t=pow(n*n,-1,p) if x!=(0,0,0) else 1
        assert t
        rows=[[0]*68 for i in range(3)]
        for row,L in enumerate((A,B,C)):
            for (u,v,w),d,q in L:
                if not full and (d or row>1): continue
                m=power(x,u+v*p+w*p*p)
                if row==0:
                    for i,f in enumerate(mul(m,twist)):
                        if 5*d+i<2:
                            assert not f
                            continue
                        rows[row][5*d+i-2]+=q*f*t
                elif row==1:
                    for i,f in enumerate(m):rows[row][5*d+i]+=q*f*t
                else:
                    m=mul(m,inverse)
                    for s in range(5):rows[2][5*d+4-s]+=q*trace(mul(m,power((0,1,0),s)))*t
        out=[tuple(x%p for x in row) for row in rows]
        if n:
            assert out[0][:3]==(1,0,0)
            assert out[1][:3]==power(x,(p**3-2)*p*p)
        else:
            assert out[0][0]==out[1][0]==0
        return out,t
    el=list(product(range(p),repeat=3))
    prefix={x:generate(x,False)[0][1][:3] for x in el}
    assert len(set(prefix.values()))==p**3
    assert set(Counter(u[0]for u in prefix.values()).values())=={p**2}
    for it in range(6):
        xyz=rng.sample(el,3)
        if it<2:xyz[0]=el[0]
        if it==2:xyz[2]=xyz[1]
        rows,t=zip(*(generate(x,True)for x in xyz))
        val=0
        for perm in permutations(range(3)):
            i,j,k=perm
            sg=1 if (j-i)%3==1 else -1
            q0,q1,q2=rows[i][0],rows[j][1],rows[k][2]
            for ii,x in enumerate(q0):
                if not x:continue
                for jj,y in enumerate(q1[:68-ii]):
                    val+=sg*x*y*q2[67-ii-jj]
        x,y,z=xyz
        expected=9*t[0]*t[1]*t[2]*norm(sub(y,x))*norm(sub(z,x))*norm(sub(z,y))
        assert (expected-val)%p==0
rng=Random(1700)
for p in (2,3,5,7,11,13,17,19):
    coeffs=[(a,b,c)for a,b,c in product(range(p),repeat=3)
            if all((t**3+a*t*t+b*t+c)%p for t in range(p))]
    if p>7:coeffs=rng.sample(coeffs,3)
    for a,b,c in coeffs:check(p,a,b,c,rng)
    print(p,len(coeffs),'bases;',len(coeffs)*p**3,'labels;',len(coeffs)*6,'determinants checked')

