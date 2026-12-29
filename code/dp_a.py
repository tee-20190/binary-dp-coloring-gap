"""Binary DP route A. Pointwise violations, linear maps and polynomial recurrence."""
from itertools import product, combinations
from math import comb


def require(cond):
    if not cond:
        raise ArithmeticError("DP A invariant")


def fixtures():
    # Positions in j-th forbidden word are in the displayed order of its tuple.
    system = []
    for t in (0,1):
        i,j,k = 3*t,3*t+1,3*t+2
        for x,y in ((i,j),(j,k),(k,i)):
            system.append(((x,y,6,7),(0,1,0,t)))
        system.extend([((i,j,k,6),(0,0,0,0)),((i,j,k,7),(1,1,1,t))])
    cubic = [(tuple(j for j in range(4) if i!=j),
              tuple((value>>j)&1 for j in range(4) if j!=i))
             for i,value in enumerate((0,4,3,2))]
    unary = [((0,1),(1,0)),((1,2),(1,0)),((2,0),(1,1)),
             ((0,3),(0,0)),((3,4),(1,0)),((4,0),(1,0))]
    return [(8,4,True,system),(4,3,True,cubic),(5,2,False,unary)]


def fourier(n,k,antipodal,edges):
    require(len(set(frozenset(a) for a,b in edges))==len(edges))
    for a,b in edges:
        require(len(set(a))==len(a)==len(b)==k)
    scale = 1<<(k-int(antipodal))
    val = []
    for x in range(1<<n):
        hits = 0
        for pos,bits in edges:
            diff = sum(((x>>j)&1)^b for j,b in zip(pos,bits))
            hits += int(diff==0 or (antipodal and diff==k))
        val.append(hits)
    require(min(val)>=1)
    coeff = []
    for y in range(1<<n):
        total = scale*sum((v-1)*(-1)**(x&y).bit_count() for x,v in enumerate(val))
        require(total%(1<<n)==0)
        coeff.append(total>>n)
    require(coeff[0]==len(edges)-scale)
    require(all(not c or i.bit_count()<=k for i,c in enumerate(coeff)))
    top = sum(bool(c) for i,c in enumerate(coeff) if i.bit_count()==k)
    require(top==(0 if antipodal and k%2 else len(edges)))
    return [*coeff,*val]


def nine():
    # The locations of the opposed cells have already been normalized.
    ledger = []
    for bits in range(512):
        pairs = []
        for i,j in product(range(3),repeat=2):
            a,b = (i+1)%3,(i+2)%3
            c,d = 3+(j+1)%3,3+(j+2)%3
            mask = sum(1<<p for p in (a,b,c,d))
            word = ((1<<b)|(1<<d)) if i==j else 0
            if bits>>(3*i+j)&1:
                word ^= (1<<c)|(1<<d)
            pairs.append((mask,word))
        counts = [sum((x&mask) in (word,word^mask) for mask,word in pairs) for x in range(64)]
        require(min(counts)==0)
        # Parseval. Exclude the constant, six within-pair and nine top coefficients.
        energy = sum((v-1)**2 for v in counts)-16
        require(energy>0)
        ledger.append(energy)
    return [len(ledger),min(ledger),max(ledger),sum(ledger),
            sum(x*x for x in ledger),sum((i+1)*x for i,x in enumerate(ledger))]


def spaces(n,q):
    totals = [0]*9
    for rows in product(range(1<<n),repeat=q):
        image = [sum(((row&u).bit_count()%2)<<i for i,row in enumerate(rows)) for u in range(1<<n)]
        rank = len(set(image)).bit_length()-1
        r = sum(bool(x) for x in rows)
        heavy = sum(x.bit_count()>1 for x in rows)
        for b in range(1<<q):
            excess = [(v^b).bit_count()-u.bit_count() for u,v in enumerate(image)]
            d = max(excess)
            t = excess.count(d)
            m = len({x for i,x in enumerate(rows) if x.bit_count()==1 and not (b>>i&1)})
            require(d>=b.bit_count() and 2*r+heavy<=2*n+8*d and r-rank<=2*d)
            require(n-m<=3*(n-r)+10*d)
            for i,x in enumerate((1,d,d*d,t,t*t,d*t,m*t,(r-rank)*d,int(not d))):
                totals[i]+=x
    return totals


def compression(n,t):
    # Every nonempty set of at most 2 forbidden classes, with a=0.
    maps = []
    for rows in product(range(1<<n),repeat=t):
        maps.append(sum(1<<v for v in range(1<<n)
                        if all((v&row).bit_count()%2==0 for row in rows)))
    out = [0]*5
    for size in (1,2):
        for holes in combinations(range(1,1<<n),size):
            mask = sum(1<<v for v in holes)
            good = [x for x in maps if not x&mask]
            for point in range(1<<n):
                if point in holes:
                    continue
                joint = sum((x>>point)&1 for x in good)
                require(joint * (1<<t) >= (len(maps)>>(t if point else 0))*((1<<t)-size))
                for i,v in enumerate((1,len(good),joint,joint*joint,(1+point+mask)*joint)):
                    out[i]+=v
    return out


def cheb(k):
    out = [0]*6
    for m in range((3*k+3)//4,k+1):
        d = m-k//2-1
        base = m-1
        vals = []
        for j in range(m+1):
            x = m+1-2*j
            a,b = 1,x
            for _ in range(d-1):
                a,b=b,2*x*b-base**2*a
            vals.append(b)
        require(all(abs(v)<=base**d for v in vals[1:]))
        require(vals[0]*m >= base**d*(m+d*d))
        require(sum((-1)**j * comb(m,j) * vals[j] * (j+1)**(k//2)
                    for j in range(m+1)) == 0)
        for i,v in enumerate((1,d,vals[0],sum(vals),sum(x*x for x in vals),
                              sum(j*x for j,x in enumerate(vals)))):
            out[i]+=v
    return out


def derive():
    return [fourier(*case) for case in fixtures()]+[nine()]+[
        spaces(n,q) for n,q in [(2,3),(3,3),(4,2)]]+[
        compression(n,t) for n,t in [(3,3),(4,2)]]+[
        cheb(k) for k in (16,17,23,32,47,64)]


def accept(data, answer):
    if data!=answer:
        raise ValueError("DP A mismatch")



def broken():
    # Every single-position change keeps its support and antipodal partner.
    n,k,pairs,edges=fixtures()[0]
    fourier(n,k,pairs,edges)
    rejected=0
    for i,(pos,bits) in enumerate(edges):
        for j in range(4):
            change=edges[:]
            change[i]=(pos,tuple(v^(h==j) for h,v in enumerate(bits)))
            try:
                fourier(n,k,pairs,change)
            except ArithmeticError:
                # Locate a satisfying assignment as an extra check.
                if not any(all(0<sum(x[h]^b for h,b in zip(E,u))<4
                               for E,u in change) for x in product((0,1),repeat=n)):
                    raise
                rejected+=1
            else:
                raise ValueError("invalid witness survived")
    return rejected

