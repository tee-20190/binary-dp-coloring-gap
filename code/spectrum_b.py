"""Walsh powers, pair recurrence and Cayley packing via bit masks."""
from math import comb


def energy():
    result=[[0]*8 for _ in range(8)]
    for i in range(255,0,-1):
        n=i.bit_count()
        spectrum=[sum((-1)**(x&v).bit_count() for x in range(8) if i&(1<<x))
                  for v in range(8)]
        numbers=[]
        for exponent in (3,4,6,8,10):
            value,rem=divmod(sum(x**exponent for x in spectrum),8)
            if rem:
                raise ArithmeticError("nonintegral")
            numbers.append(value)
        for t in (2,3,4):
            if numbers[t]>n**(2*t-2)*numbers[1]:
                raise ArithmeticError("odd sum bound")
        row=[1]+numbers+[int(n*numbers[0]>numbers[1]),i*numbers[-1]]
        result[n-1]=[x+y for x,y in zip(result[n-1],row)]
    return result


def moments():
    table=[]
    old=[1]+[0]*6
    for size in range(1,9):
        new=[2*sum(comb(2*j,2*h)*old[h] for h in range(j+1)) for j in range(7)]
        for j in range(1,7):
            if new[j]>(2*j*size)**j<<size:
                raise ArithmeticError("recurrence moment")
        table.append(new[1:])
        old=new
    return table


def bits(a):
    while a:
        low=a&-a
        yield low.bit_length()-1
        a-=low


def shift(A,p):
    return sum(1<<(v^p) for v in bits(A))


def sumset(A,B):
    u=0
    for v in bits(B):
        u |= shift(A,v)
    return u


def maximal(Y,ground,adj):
    # Independent dominating sets, recursively branching on the least
    # undecided bit of the graph of intersecting translates.
    def visit(candidates,dominated,chosen):
        if not candidates:
            if not (ground&~dominated):
                yield chosen
            return
        p=next(bits(candidates))
        yield from visit(candidates&~(1<<p),dominated,chosen)
        yield from visit(candidates&~adj[p],dominated|adj[p],chosen|(1<<p))
    yield from visit(ground,0,0)


def packing():
    result=[[0]*12 for _ in range(8)]
    for Y in range(1,256):
        n=Y.bit_count()
        two=sumset(Y,Y)
        three=sumset(two,Y)
        four=sumset(three,Y)
        best=min((840*sumset(A,Y).bit_count()//A.bit_count(),A)
                 for A in range(1,256) if A&Y==A)[1]
        x=best.bit_count()
        y=sumset(best,Y).bit_count()
        prev=best
        for C in (Y,two,three,four):
            current=sumset(best,C)
            if current.bit_count()*x>y*prev.bit_count():
                raise ArithmeticError("growth step")
            prev=current
        if four.bit_count()*n**3>two.bit_count()**4:
            raise ArithmeticError("doubling")
        adj=[shift(two,p) for p in range(8)]
        count=total=0
        closure=1
        while sumset(closure,Y)|closure != closure:
            closure|=sumset(closure,Y)
        for chosen in maximal(Y,three,adj):
            count+=1
            total+=chosen.bit_count()
            large=two
            while large|sumset(large,chosen)!=large:
                large|=sumset(large,chosen)
            if large!=closure or chosen.bit_count()*n>four.bit_count():
                raise ArithmeticError("span bound")
        missed=sum(bool(three&~sumset(Z,two)) for Z in maximal(Y,Y,adj))
        row=[1,two.bit_count(),three.bit_count(),four.bit_count(),y,x,
             prev.bit_count(),closure.bit_count(),count,total,missed,Y*count]
        result[n-1]=[a+b for a,b in zip(result[n-1],row)]
    return result


def derive():
    return energy()+moments()+packing()


def broken():
    return sum(r[-2] for r in energy()),sum(r[-2] for r in packing())


def accept(given,model):
    for r,t in zip(given,model,strict=True):
        if any(x!=y for x,y in zip(r,t,strict=True)):
            raise ValueError("spectral identity")

