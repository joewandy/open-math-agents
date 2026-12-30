"""Check the finite identities underlying the paper proofs.
No use of a large-number asymptotic at these sizes.
"""
from itertools import product
from math import lcm,isqrt
from fractions import Fraction as F

def subsets(A):
    A=sorted(A)
    for w in range(1<<len(A)):
        yield {v for i,v in enumerate(A) if w>>i&1}

def odd(z):
    Z=sorted(z)
    return [(i,j) for i,j in zip(Z,Z[1:]) if (j-i)%2]

def skeleton(a,N,z,S):
    def alt(x):
        if x==a: return 0
        return 1-b[x-1]
    if not z: b={x:(x-a)%2 for x in range(a,N+1)}
    else:
        start=min(z)
        b={i:(start-i)%2 for i in range(a,start+1)}
        Z=sorted(z)
        for x,y in zip(Z,Z[1:]):
            for i in range(x+1,y+1):
                b[i]=alt(i)
                if S.get(x)==-1 and i==x+1: b[i]=0
                if S.get(x)==1 and i==y-1: b[i]=1
            assert b[y]==0
        for i in range(max(z)+1,N+1): b[i]=alt(i)
    b[N]=1
    assert all(b[x]==0 for x in z)
    for x,y in zip(sorted(z),sorted(z)[1:]):
        hits=[(i,b[i]) for i in range(x,y) if b[i]==b[i+1]]
        want=[] if x not in S else [(x,0)] if S[x]<0 else [(y-2,1)]
        assert hits==want
    assert sum(b[i]==b[i+1]==0 for i in range(a,N))==sum(s<0 for s in S.values())

def parity():
    tests=words=0
    a,N=5,16
    D=lcm(*range(a,N+1))
    w={x:a*D//x for x in range(a,N+1)}
    for z in subsets(range(a,N)):
        opts=[]
        for x,y in odd(z):
            opts.append([(x,-1)] if x+1==y else [(x,-1),(x,1)])
        solutions=[]
        for signs in product(*opts):
            S=dict(signs)
            skeleton(a,N,z,S)
            solutions.append((sum(t<0 for t in S.values())*D,sum(t*w[x] for x,t in signs)))
            words+=1
        extra=[w[x] for x,y in odd(z) if y>x+1]
        base=sum(w[x] if y>x+1 else -w[x] for x,y in odd(z))
        forced=len(opts)-len(extra)
        assert extra==sorted(extra,reverse=True)
        for shift in range(a-N,N-a+1):
            brute=min(n+max(0,shift*D+d) for n,d in solutions)
            best=min((k+forced)*D+max(0,shift*D+base-2*sum(extra[:k])) for k in range(len(extra)+1))
            assert best==brute
            tests+=1
    print("Odd interval skeletons",words,"signed minima",tests,"forced-zero sets",1<<(N-a))

def exact_words():
    # Every word through 18, with both ends present. Test the identity
    # and the two start/defect inequalities before any asymptotic step.
    words=units=0
    for N in range(3,19):
        D=lcm(*range(1,N+1))
        for A in subsets(range(2,N)):
            A.add(N); m=min(A)
            mass=sum(D//i for i in A)
            H=sum(D//i for i in range(m,N+1))
            U=[i for i in range(m,N) if i not in A and i+1 not in A]
            V=[i for i in range(m,N) if i in A and i+1 in A]
            E=D//m-sum(D//(i-1)-D//i for i in A if i>m)
            assert E>=D//N
            assert 2*mass==H+sum(D//i for i in V)-sum(D//i for i in U)+E
            assert sum(D//i for i in range(m+len(U),N+1))<=2*mass
            if mass==D:
                units+=1
                assert 13533*N<100000*(m+len(U))
                assert m<=(10*N+26)//27
            words+=1
    print("Harmonic identities",words,"exact words",units)

def high_digits():
    total=add=0
    for p in (2,3,5,7,11,13,17):
        for k in range(1,2*p+3):
            if k%p==0: continue
            if k<p:
                masks=[A|{k} for A in subsets(range(1,k))
                       if sum(pow(j,-1,p) for j in A|{k})%p==0]
                if not masks: continue
                A=max(masks,key=min)
            else:
                j=max(j for j in range(1,k) if (j+k)%p==0)
                assert 3*j>=k and (k<2*p or 2*j>=k)
                A={k,j}
            for e in range(1,7):
                t=p**e
                N=k*t
                B=isqrt(N)
                if t<=B:continue
                row={j*t for j in A}
                r=sum(F(1,v) for v in row)
                assert r.denominator%t
                d=t//p
                while d>B:
                    u=d*r
                    assert u.denominator%p
                    target=(-u.numerator*pow(u.denominator,-1,p))%p
                    if target:
                        c=N//d
                        h=c-p+pow(target,-1,p)
                        assert h%p and c-p<=h<c and 2*h*d>=N and h*d not in row
                        r+=F(1,h*d)
                        row.add(h*d)
                        add+=1
                    assert r.denominator%d
                    d//=p
                assert {i//t for i in row if i%t==0}==A
                assert 2*min(row)>=min(2*t*min(A),N)
                den=r.denominator
                assert lcm(*range(1,B+1))%den==0
                total+=1
    print("Top masks extended to the full grid",total,"individual digit repairs",add)

def paths():
    # For each endpoint through 16, use every subset of ordinary prime
    # rows above sqrt except that the endpoint row must be kept.
    nwords=npaths=nrows=0
    for N in range(3,17):
        B=isqrt(N)
        Q=lcm(*range(1,B+1))
        D=lcm(*range(1,N+1))
        weight={i:D//i for i in range(2,N+1)}
        def price(A):return sum(weight[i] for i in A)
        def legal(A):return price(A)*Q%D==0
        labels=[]
        for p in range(2,N+1):
            if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
            q=p
            while q<=B:q*=p
            if q<=N:labels.append(q)
        for chosen in subsets(q for q in labels if q>B and N%q and all(q%i for i in range(2,isqrt(q)+1))):
            keep=[q for q in labels if N%q==0 or any(q%i==0 for i in range(2,isqrt(q)+1)) or q in chosen]
            rows=[set(range(q,N+1,q)) for q in keep]
            marked=set().union(*rows)
            assert len(marked)==sum(map(len,rows))
            nrows+=1
            answer=set()
            for W in subsets(range(2,N)):
                W.add(N); m=min(W)
                g=sum(i not in W and i+1 not in W for i in range(m,N))
                need=all(legal(W&A) for A in rows)
                free=set(range(m,N+1))-marked
                if price(W)==D:assert need
                if need and price(W)<=D<=price(W|free):
                    answer.add((m,frozenset(W&marked),g))
                nwords+=1
            dynamic=set()
            masks=[[A for A in subsets(row) if legal(A)] for row in rows]
            for tup in product(*masks):
                occupied=set().union(*tup)
                for m in range(2,N+1):
                    if any(x<m for x in occupied) or ({m,N}&marked)-occupied:continue
                    free=set(range(m,N+1))-marked
                    if price(occupied|free)<D:continue
                    best={(1,0):0}
                    for i in range(m,N+1):
                        step={}
                        for (prev,g),mass in best.items():
                            for bit in range(2):
                                if i in (m,N) and bit==0: continue
                                if i in marked and bit!=(i in occupied):continue
                                tag=(bit,g+(prev==bit==0))
                                w=mass+weight[i]*bit
                                step[tag]=min(step.get(tag,w),w)
                        best=step
                    for (bit,g),mass in best.items():
                        if mass<=D:
                            assert bit==1
                            dynamic.add((m,frozenset(occupied),g))
                    npaths+=1
            assert answer==dynamic
    print("Row choices",nrows,"direct word instances",nwords,"eligible path inputs",npaths)

if __name__=='__main__':
    assert __debug__
    parity()
    exact_words()
    high_digits()
    paths()
