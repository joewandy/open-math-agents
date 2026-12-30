"""Exact certificate for the specific band, recursion cutoff and terminal checks."""
from fractions import Fraction as Q
from math import lcm


def lower_log(n, direction=1):
    """Bound log n by reducing to [1,2] and using the atanh series."""
    def small(x):
        z = (x-1)/(x+1)
        assert 0 <= z <= Q(1,3)
        base = 2*sum(z**(2*i+1)/(2*i+1) for i in range(12))
        tail = 2*z**25/(25*(1-z*z))
        return base if direction==1 else base+tail
    p = n.bit_length()-1
    return p*small(Q(2))+small(Q(n,2**p))


def check_labels(b, stop):
    # A unique maximal prime power at an index forces the sign there to vanish.
    for i in range(1,stop+1):
        row = list(range(i*b//50 + 1,i+1))
        while len(row)>1:
            d = lcm(*row)
            nxt = [x for x in row if lcm(*(set(row)-{x})) == d]
            assert len(nxt) < len(row), (i,row)
            row = nxt


def intervals():
    assert lower_log(10**6) > Q('13.81')
    xs = [Q('13.81'),15,18,24,30,40,60,100,300,1000,10**6]
    for l,h in zip(xs,xs[1:]):
        a = Q(l)
        k = lower_log(h,-1)
        w = Q((100*k).__ceil__(),100)
        f = a-w
        assert f > 11
        # Core cost normalized by y/log y, using y>=10^6.
        c = Q('1.46')
        harm = Q('1.5')/a+w*(1+Q('1.5')/f)*a/f
        row = [str(l), str(h), str(w)]
        for alpha,beta,cap in [(0,Q('.34'),40),(Q(".34"),Q(".37"),64)]:
            upper = c+Q('.694')*(1+Q('1.5')/a+(1-alpha)*harm)
            j = min(cap,int(a*beta))
            lower = (Q('.5')-beta-(Q('.5')+beta)/(2*f))*sum(Q(1,i) for i in range(1,j+1))
            margin = 10**6*lower//upper
            assert margin>=51000,(l,beta,margin)
            row.extend([str(j),str(margin)])
        print(*row)


if __name__ == "__main__":
    assert lower_log(2,-1)<Q('.694')
    assert lower_log(3)-lower_log(2,-1)>Q('.405')
    # At boundary c=1.96 the two rational sets each have log count above log N.
    assert Q('1.96')*(1+Q('.051')*Q('.405'))>2
    check_labels(34,40)
    check_labels(37,64)
    print("terminal rows: 40 + 64 passed")
    print("lo hi upper_w | J34 ratio_ppm | J37 ratio_ppm")
    intervals()
