"""Binary DP route B. Character expansion, low-rank geometry and closed forms."""
from itertools import combinations
from math import comb


def check(ok):
    if not ok:
        raise ArithmeticError("DP B invariant")


def synthesize(n,k,pairs,clauses):
    count = 1<<n
    scale = 2**(k-pairs)
    check(all(mask.bit_count()==k and not target&~mask for mask,target in clauses.items()))
    coefs = [0]*count
    coefs[0]=-scale
    for mask,target in clauses.items():
        y=mask
        while True:
            if not pairs or y.bit_count()%2==0:
                coefs[y] += 1-2*((target&y).bit_count()&1)
            if y==0:
                break
            y=(y-1)&mask
    check(sum(coefs[i]**2 for i in range(count) if i.bit_count()==k)
          ==len(clauses)*(1-pairs*(k%2)))
    recovered = coefs.copy()
    for idx in range(n):
        jump=1<<idx
        for j in range(count):
            if j&jump:
                continue
            x,y=recovered[j],recovered[j+jump]
            recovered[j],recovered[j+jump]=x+y,x-y
    check(all(v>=0 and v%scale==0 for v in recovered))
    return coefs+[1+v//scale for v in recovered]


def array():
    # Mixed coefficients from V C V^t + W D W^t, by 3 by 3 columns.
    res = [0,1000,0,0,0,0]
    for signs in range(512):
        val = lambda i,j: 1-2*((signs>>(3*i+j))&1)
        total=0
        for a in range(3):
            for b in range(3):
                x=sum(val(i,j) for i in range(3) for j in range(3)
                      if i!=a and j!=b and i!=j)
                x+=sum(val(i,i) for i in range(3) if i!=a) if a==b else -val(3-a-b,3-a-b)
                total+=x*x
        check(total>0)
        res=[res[0]+1,min(res[1],total),max(res[2],total),
             res[3]+total,res[4]+total**2,res[5]+(signs+1)*total]
    return res


def enumerate_dual(n,q):
    # Weight enumerator by summation over the dual space of (u,Tu).
    N=n+q
    kernel=[[sum((-1)**i*comb(w,i)*comb(N-w,k-i) for i in range(k+1))
             for k in range(N+1)] for w in range(N+1)]
    bins={}
    for encoding in range(1<<(n*q)):
        cols=[(encoding>>(idx*q))&((1<<q)-1) for idx in range(n)]
        dual=[]
        for subset in range(1<<q):
            left=sum((col&subset).bit_count()%2 for col in cols)
            dual.append((left+subset.bit_count(),(-1)**left))
        z=sum(w==i.bit_count() for i,(w,s) in enumerate(dual))
        rank=q-(z.bit_length()-1)
        rows={i:frozenset(j for j,col in enumerate(cols) if col>>i&1) for i in range(q)}
        used=sum(bool(r) for r in rows.values())
        dense=sum(len(r)>1 for r in rows.values())
        for offset in range(1<<q):
            counts=[0]*(N+1)
            for subset,(w,sgn) in enumerate(dual):
                factor=sgn*(-1)**(subset&offset).bit_count()
                for j,y in enumerate(kernel[w]):
                    counts[j]+=factor*y
            check(all(c>=0 and c%(1<<q)==0 for c in counts))
            check(sum(counts)==1<<N)
            level=max(i for i,y in enumerate(counts) if y)
            h=level-n
            top=counts[level]>>q
            copies=sum(any(active=={i} and not (offset>>slot&1)
                           for slot,active in rows.items()) for i in range(n))
            check(h>=0 and dense<=2*(n-used)+8*h and used<=rank+2*h)
            check(copies>=3*used-2*n-10*h)
            key=(h,top,copies,used-rank)
            bins[key]=bins.get(key,0)+1
    vals=[]
    for index in range(9):
        vals.append(sum(c*(1,h,h**2,t,t**2,h*t,m*t,e*h,int(h==0))[index]
                        for (h,t,m,e),c in bins.items()))
    return vals


def map_counts(n,t):
    # With at most two holes the rank is read from the three dependencies.
    count=1<<(n*t)
    q=1<<t
    rows = []
    for x in range(1<<n):
        domain=[a for a in range(1,1<<n) if a!=x]
        for h in (1,2):
            for wrong in combinations(domain,h):
                code=sum(1<<z for z in wrong)
                good=count-h*(count//q)+(h-1)*(count//q**2)
                if x==0:
                    shared=good
                else:
                    final=n-2 if h==2 and x==wrong[0]^wrong[1] else n-3
                    shared=count//q-h*(count//q**2)+(h-1)*q**final
                check(shared*q**(1+int(bool(x))) >= count*(q-h))
                rows.append((1,good,shared,shared**2,(1+code+x)*shared))
    return list(map(sum,zip(*rows)))


def polynomials(k):
    rows=[]
    for m in range(k,k-k//4-1,-1):
        d=m-1-k//2
        b=m-1
        def poly(x):
            return sum(comb(d,2*r)*x**(d-2*r)*(x*x-b*b)**r for r in range(d//2+1))
        vector=[poly(m+1-2*j) for j in range(m+1)]
        check(max(map(abs,vector[1:]))==b**d)
        check(vector[0]*m>=b**d*(m+d*d))
        tmp=[v*(i+1)**(k//2) for i,v in enumerate(vector)]
        for _ in range(m):
            tmp=[v-u for u,v in zip(tmp,tmp[1:])]
        check(tmp==[0])
        rows.append([1,d,vector[0],sum(vector),sum(v*v for v in vector),
                     sum(i*v for i,v in enumerate(vector))])
    return list(map(sum,zip(*rows)))


def derive():
    return [
        synthesize(8,4,1,{195:2,198:4,197:1,71:0,135:7,
                          216:144,240:160,232:136,120:0,184:184}),
        synthesize(4,3,1,{14:0,13:4,11:3,7:2}),
        synthesize(5,2,0,{3:1,6:2,5:5,9:0,24:8,17:16}),
        array(),
        enumerate_dual(2,3),enumerate_dual(3,3),enumerate_dual(4,2),
        map_counts(3,3),map_counts(4,2),
        *[polynomials(k) for k in [16,17,23,32,47,64]]
    ]


def accept(data,answer):
    if len(data)!=len(answer):
        raise ValueError("DP B length")
    for x,y in zip(data,answer):
        if len(x)!=len(y) or any(a!=b for a,b in zip(x,y)):
            raise ValueError("DP B mismatch")



def broken():
    original={195:2,198:4,197:1,71:0,135:7,
              216:144,240:160,232:136,120:0,184:184}
    synthesize(8,4,1,original)
    count=0
    for mask in sorted(original):
        keys=mask
        while keys:
            flip=keys&-keys
            keys-=flip
            other=original.copy()
            other[mask]^=flip
            try:
                synthesize(8,4,1,other)
            except ArithmeticError:
                # Exact union of masked faces must have a hole.
                reached=0
                for support,word in other.items():
                    v=255-support
                    while True:
                        reached |= (1<<(v|word)) | (1<<(v|(word^support)))
                        if not v:
                            break
                        v=(v-1)&(255-support)
                check(reached.bit_count()<256)
                count+=1
            else:
                raise ValueError("missed bad DP cover")
    return count

