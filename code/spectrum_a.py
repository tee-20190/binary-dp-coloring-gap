"""Direct sum walks, sign strings and translates of ordinary sets."""
from itertools import product


def energy():
    rows=[[0]*8 for _ in range(8)]
    for mask in range(1,256):
        E={x for x in range(8) if mask>>x & 1}
        n=len(E)
        ways=[1]+[0]*7
        terms=[]
        for j in range(1,10):
            ways=[sum(ways[x^a] for a in E) for x in range(8)]
            if j in (2,3,5,7,9):
                terms.append(sum(ways[x] for x in E))
        bad=terms[0]*n>terms[1]
        if any(b>n*n*a for a,b in zip(terms[1:],terms[2:])):
            raise ArithmeticError("odd energy")
        row=rows[n-1]
        for i,value in enumerate((1,*terms,bad,mask*terms[-1])):
            row[i]+=value
    return rows


def moments():
    out=[]
    for l in range(1,9):
        sums=[sum(a) for a in product((-1,1),repeat=l)]
        row=[]
        for j in range(1,7):
            total=sum(z**(2*j) for z in sums)
            if total > (2*j*l)**j * 2**l:
                raise ArithmeticError("sign moment")
            row.append(total)
        out.append(row)
    return out


def add(A,B):
    return {x^y for x in A for y in B}


def powerset(A):
    arr=sorted(A)
    for i in range(1,1<<len(A)):
        yield {x for j,x in enumerate(arr) if i>>j & 1}


def packing():
    rows=[[0]*12 for _ in range(8)]
    for mask in range(1,256):
        Y={i for i in range(8) if mask>>i&1}
        n=len(Y)
        d=add(Y,Y)
        three=add(Y,d)
        four=add(d,d)
        X=Y
        a,b=10,1
        for subset in powerset(Y):
            w=len(add(subset,Y))
            if w*b<a*len(subset):
                X=subset
                a,b=w,len(X)
        acc=X
        for _ in range(4):
            new=add(acc,Y)
            if len(new)*b>len(acc)*a:
                raise ArithmeticError("minimal growth")
            acc=new
        if len(four)*n**3>len(d)**4:
            raise ArithmeticError("fourfold bound")
        span={0}
        for x in Y:
            span |= {t^x for t in span}
        valid=wrong=mass=0
        for Z in powerset(three):
            f=add(Y,Z)
            if len(f)!=len(Z)*n:
                continue
            cover=add(Z,d)
            if not Y-cover and three-cover and Z<=Y:
                wrong+=1
            if any(not (add({z},Y)&f) for z in three):
                continue
            if three-cover or len(Z)*n>len(four):
                raise ArithmeticError("maximal family")
            hull={0}
            for z in Z:
                hull|={t^z for t in hull}
            if add(hull,d)!=span:
                raise ArithmeticError("span")
            valid+=1
            mass+=len(Z)
        if not valid:
            raise ArithmeticError("no maximal family")
        row=rows[n-1]
        for j,v in enumerate((1,len(d),len(three),len(four),a,b,len(acc),
                              len(span),valid,mass,wrong,mask*valid)):
            row[j]+=v
    return rows


def derive():
    return energy()+moments()+packing()


def broken():
    return sum(r[6] for r in energy()),sum(r[10] for r in packing())


def accept(candidate,computed):
    if candidate!=computed:
        raise ValueError("direct spectrum disagreement")

