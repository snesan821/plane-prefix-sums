"""Exact planar prefix signing with at most four retained histories.

Input coordinates must be integers or fractions.Fraction. No conversion
to floats. Run as a module for the regression suite.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from random import Random


def reduce_poly(coeffs):
    """Ascending coefficients, evaluated at t^3 = 2 t^2 + 2."""
    v = list(coeffs) + [0, 0, 0]
    while len(v) > 3:
        c = v.pop()
        v[-3] += 2*c
        v[-1] += 2*c
    return tuple(v)


def mul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for a, i in enumerate(p):
        for b, j in enumerate(q):
            out[a+b] += i*j
    return reduce_poly(out)


def lin(*terms):
    return tuple(sum(c*v for (c, _), v in zip(terms, row))
                 for row in zip(*(p for _, p in terms)))


def sign(p):
    """Sign at the cubic root in (2,3) via rational intervals."""
    a,b,c = p
    if not (a or b or c):
        return 0
    lo,hi = F(23593040859,10**10), F(23593040860,10**10)
    while True:
        if a+min(b*lo,b*hi)+min(c*lo*lo,c*hi*hi) > 0:
            return 1
        if a+max(b*lo,b*hi)+max(c*lo*lo,c*hi*hi) < 0:
            return -1
        mid = (lo+hi)/2
        if mid**3-2*mid**2-2 < 0:
            lo = mid
        else:
            hi = mid


# h² = H/D, q = X/Q, M = (Q X² + X Z²)/(Q D).
D = mul((1,0,1), (16,-8,1))
H = (0,0,9)
X, Q, Z = (2,1,0), (20,-8,0), (0,5,-2)
QD, XD = mul(Q,D), mul(X,D)
num = lin((1,mul(Q,mul(X,X))), (1,mul(X,mul(Z,Z))))


def inside(p):
    return sign(lin((1,H),(-max(p[0]**2,p[1]**2),D))) > 0


def region(p):
    a,b = sorted((p[0]**2,p[1]**2), reverse=True)
    return a+b <= 1 or sign(lin((1,num),(-a,QD),(-b,XD))) >= 0


def neg(v):
    return -v[0], -v[1]


def add(v,w):
    return v[0]+w[0], v[1]+w[1]


def half(v):
    return v[0]/2, v[1]/2


def signing(word):
    # A pointer carries the previous history and its relative global
    # orientation, then the sign of this step. Only retain a point and
    # one representative of its negative.
    zero = (F(0), F(0))
    live = {zero: None}
    for u in word:
        if not all(isinstance(x,(int,F)) for x in u) or len(u)!=2:
            raise TypeError('expected integer or Fraction pair')
        w = tuple(map(F,u))
        if w[0]**2+w[1]**2 > 1:
            raise ValueError('column outside the disk')
        viable = {}
        for v, prev in live.items():
            for z, sx in [(v,1),(neg(v),-1)]:
                for y, sy in [(w,1),(neg(w),-1)]:
                    p = add(z,y)
                    if inside(p):
                        viable[p] = prev, sx, sy
        for p,q in combinations_with_replacement(viable,2):
            if region(half(add(p,q))) and region(half(add(p,neg(q)))):
                live = {p:viable[p], q:viable[q]}
                break
        else:
            raise AssertionError('violated the planar invariant')

    node = next(iter(live.values()))
    orientation = 1
    out = []
    while node is not None:
        node, sx, sy = node
        out.append(sy*orientation)
        orientation *= sx
    return out[::-1]


def check(word):
    signs = signing(word)
    assert len(signs) == len(word)
    pos = (0,0)
    for v,s in zip(word,signs):
        assert s in (-1,1)
        pos = add(pos,v if s==1 else neg(v))
        assert inside(pos)
    return signs


if __name__ == '__main__':
    assert reduce_poly((-2,0,-2,1)) == (0,0,0)
    assert not inside((F(168352,100000),0))
    assert inside((F(168351,100000),0))
    assert region((F(1082,1000),0)) and not region((F(1083,1000),0))
    assert check([]) == []
    alphabet = [(1,0),(0,1),(F(3,5),F(4,5)),(F(3,5),-F(4,5))]
    for w in product(alphabet,repeat=4):
        check(w)
    rng = Random(1227)
    for _ in range(60):
        w = []
        for __ in range(60):
            a = F(rng.randrange(-80,80),rng.randrange(1,100))
            w.append(((1-a*a)/(1+a*a),2*a/(1+a*a)))
        check(w)
    # Long near-forced word, in exact rational arithmetic.
    a,b,c,d = [F(x,100000) for x in [39024,92071,64663,76280]]
    check([(a,b),(c,-d)] + [(c-F(1,400),-d),(c,-d)]*260)
    print('Exact planar algorithm passed exhaustive, random and drift cases.')
