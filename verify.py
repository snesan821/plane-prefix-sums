#!/usr/bin/env python3
"""Exact checks for the paper. Python 3.9+, standard library only."""
import re
from pathlib import Path
from fractions import Fraction as F
from itertools import permutations, product
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O so the checks are enabled.")

OLD = (
    (1,7,-3), (1,-7,-3), (6,4,3), (6,4,3), (1,7,-3), (1,-7,-3),
    (6,-4,3), (4,3,6), (4,3,6), (3,4,-6), (0,6,5), (5,0,6), (0,5,6),
    (6,-3,4), (4,-6,3), (5,3,5), (3,-7,-1),
)
THREE = (
    (73,377,-154), (73,-377,-154), (311,200,160), (311,200,160),
    (71,378,-155), (75,-378,-153), (304,-244,142), (170,171,331),
    (170,171,331), (164,219,-312), (0,289,298), (284,-106,284),
    (0,253,329), (290,-129,267), (278,-258,168), (76,179,367),
    (255,-327,0), (-226,348,0), (280,-306,0), (-171,378,0), (342,-235,0),
)


def paths(word, cutoff):
    """Count histories as well as endpoints. No quotient by negation."""
    d = len(word[0])
    live = {(0,) * d: 1}
    counts = []
    blocked = 0
    for i, v in enumerate(word, 1):
        assert len(v) == d
        new = {}
        for p, count in live.items():
            for s in (-1, 1):
                q = tuple(x+s*y for x, y in zip(p, v))
                if max(map(abs, q)) < cutoff:
                    new[q] = new.get(q, 0) + count
                else:
                    blocked += count * 2**(len(word)-i)
        live = new
        counts.append(len(live))
    assert blocked + sum(live.values()) == 2**len(word)
    return live, counts


def check_three():
    for word, k, budget in ((OLD, 14, 61), (THREE, 752, 172548)):
        assert max(sum(x*x for x in v) for v in word) == budget
        live, counts = paths(word, k)
        assert not live and paths(word, k+1)[0]
        print("3D:", len(word), "columns, optimum", k, "/ sqrt(%d)" % budget)
        print("  endpoints below cutoff:", *counts)
    assert 752**2 * 100**2 > 181**2 * 172548


def amplify(x, y):
    m, n = len(x[0]), len(y[0])
    def orig(j, v):
        return tuple(v[i] if l == j else 0
                     for l in range(n) for i in range(m) for _ in (1,-1))
    def det(f, u):
        return tuple(s*u[l] if i == f[l] else 0
                     for l in range(n) for i in range(m) for s in (1,-1))
    w = [det(f, u) for f in product(range(m), repeat=n) for u in y]
    for j in reversed(range(n)):
        parent = list(w)
        for v in x:
            parent.append(orig(j, v))
            parent.extend(w)
        w = parent
    assert len(w)+1 == (len(y)*m**n+1)*(len(x)+1)**n
    return w


def offsets(w, width):
    # A translated path of integer steps with all ranges <= width exists
    # iff it fits in [0,width]^d with integer initial point.
    points = set(product(range(width+1), repeat=len(w[0])))
    for v in w:
        new = set()
        for p in points:
            for s in [1,-1]:
                q = tuple(a+s*b for a,b in zip(p,v))
                if min(q) >= 0 and max(q) <= width:
                    new.add(q)
        points = new
        if not points:
            break
    return points


def check_product():
    # In integer units, range < 2a iff some integer translate fits
    # in [0, 2a-1] when 2a is an integer. Subtract the coordinate minima.
    for k in range(2, 8):
        x = [(k,), (k-1,)] * (k-1)
        assert not offsets(x, 2*k-3)
        w = amplify(x, x)
        assert not offsets(w, 4*k-5)
        assert max(sum(a*a for a in v) for v in w) == 2*k*k
    one = [(1,)]
    pair = amplify(one, one)
    for a, b in ((one, pair), (pair, one)):
        assert not offsets(amplify(a, b), 2)
    # Count weights in units of 1/sqrt(m) and sqrt(2)/sqrt(m).
    for k in range(8):
        m = 2**k
        for extra in range(m+1):
            level = [(1, 0, 1)]*(m-extra) + [(0, 1, 2)]*extra
            while len(level) > 1:
                level = [(a+x, b+y, 2*r*t) for (a,b,r), (x,y,t)
                         in zip(level[::2], level[1::2])]
            assert level == [(m-extra, extra, 2**(m+extra-1))]
    print("Translated scalar and product tests, tree weights and dimensions passed.")


def check_plane():
    """Enclose every parameter using rational arithmetic only."""
    def cubic(u):
        return u**3 - 2*u*u - 2

    lo, hi = F("2.3593040859"), F("2.3593040860")
    assert cubic(lo) < 0 < cubic(hi)
    for _ in range(80):
        mid = (lo + hi) / 2
        if cubic(mid) < 0:
            lo = mid
        else:
            hi = mid

    def root(u):
        return F(isqrt(int(u * 10**40)), 10**20)

    def normal(k):
        low = root(k*k + lo*lo)
        high = root(k*k + hi*hi) + F(1, 10**20)
        return k/high, k/low, lo/high, hi/low

    a, A, b, B = normal(1)
    c, C, d, D = normal(2)
    x, X, z, Z = a+c, A+C, b-D, B-d
    q, Q = x*b/(4*A*Z), X*B/(4*a*z)
    for label, low, high, lower, upper in [
            ("a", a, A, ".39024", ".39025"), ("b", b, B, ".92071", ".92072"),
            ("c", c, C, ".64663", ".64664"), ("d", d, D, ".76280", ".76281"),
            ("h", b+d, B+D, "1.6835119214", "1.6835119215"),
            ("q", q, Q, "3.87", "3.88"),
            ("M", x*x+q*z*z, X*X+Q*Z*Z, "1.171", "1.172")]:
        assert F(lower) < low < high < F(upper), label

    # The 42-column example in the guide, n = 20.
    assert b+d-C/2**20 > F("1.683511")
    assert B+D < F("1.683512")

    # Nearby integer words give finite regression tests for the unit drift.
    # Rounding down keeps the disk constraint. Allow a unit per column
    # for coordinate error when comparing with the theoretical cutoff.
    scale = 10**11
    for n in range(13):
        u, v = (int(a*scale), int(b*scale)), (int(c*scale), -int(d*scale))
        word = [u, v]
        for j in range(n):
            g = c / 2**(n-j)
            word.extend([(int((c-g)*scale), -int(root(1-(c-g)**2)*scale)), v])
        assert len(word) == 2*n+2
        assert all(i*i+j*j <= scale**2 for i, j in word)
        cutoff = int((b+d-C/2**n)*scale) - len(word)
        assert not paths(word, cutoff)[0]
    print("Plane: rational bounds and 13 rounded drift words passed.")


# One state per line. Letters a,b,c,d denote -1,-2,-3,-4.
STATES = {
    3: """000
111
002 220""",
    4: """0000
1111
0002 2220
0022 2200
1aac 1a31 13a1 311a
2bbb 2b22 22b2 222b""",
    6: """000000
111111
000002
000022
000222 222000
1111ac 111131
000004 000040
0002bb 000222
00020d 000240 2220bb 222022
0022bb 002222
11a3ac 11a331 113aac 113a31
002bd0 002b0d 002b04 002b40
22b2bb 22b222 222bbb 222b22
02b2bb 02b222 022bbb 022b22
02b20d 02b240 022b0d 022b40 2004bb 200422 2040bb 204022
13c1ca 13c113 131cca 131c13 31a3ac 31a331 313aac 313a31
22b2d0 22b20d 22b204 22b240 222bd0 222b0d 222b04 222b40""",
}


def check_upper(d, k):
    code = dict(zip("dcba01234", range(-4, 5)))
    states = [[tuple(code[x] for x in p) for p in line.split()]
              for line in STATES[d].splitlines()]
    assert states[0] == [(0,)*d]
    # A possible next state must be contained in each successor set
    # after a single signed permutation of all its points.
    letters = [(1,)+tail for tail in product((-1, 1), repeat=d-1)]
    pending = []
    for state in states:
        assert state and all(len(p) == d and max(map(abs, p)) <= k for p in state)
        for v in letters:
            pending.append({tuple(e*x+f*y for x, y in zip(p, v))
                            for p in state for e in (-1, 1) for f in (-1, 1)})
    total = len(pending)
    for target in states:
        # g and -g are equivalent because the successor sets are symmetric.
        # Eliminating duplicated columns here only skips duplicate actions.
        columns = tuple(zip(*target))
        for order in set(permutations(columns)):
            for signs in letters:
                image = [tuple(x*s for x, s in zip(row, signs)) for row in zip(*order)]
                pending = [r for r in pending if not all(q in r for q in image)]
            if not pending:
                break
        if not pending:
            break
    assert not pending, (d, len(pending))
    print("Dense signs: d =", d, "k =", k, len(states), "states,", total, "inclusions.")


FIVE = "+++++ +++-- ++-+- ++--+ +-+++ +-+-- +++++ +++-- ++++- +++-+"


def check_signs():
    witnesses = {1: [(1,)], 2: [(1, 1), (1, -1)],
                 4: list(zip(*[(1,)+t for t in product((-1, 1), repeat=2)])),
                 5: [tuple(1 if c == "+" else -1 for c in v) for v in FIVE.split()]}
    for d, k in enumerate((1, 2, 2, 3, 4, 4), 1):
        w = witnesses[{3: 2, 6: 5}.get(d, d)]
        w = [v + (v[0],)*(d-len(v)) for v in w]
        assert all(len(v) == d and all(abs(x) == 1 for x in v) for v in w)
        # Independent enumeration, with no symmetry reduction or pruning.
        def cost(signs):
            peak = 0
            for row in zip(*w):
                y = 0
                for s, x in zip(signs, row):
                    y += s*x
                    peak = max(peak, abs(y))
            return peak
        assert min(cost(s) for s in product((-1, 1), repeat=len(w))) == k
        if d in STATES:
            check_upper(d, k)
    print("All six lower examples passed. Upper bounds in 2 and 5 follow by padding.")


def check_generators():
    """Stress the hand proof in dimension three on exact integer inputs."""
    from itertools import combinations
    from random import Random

    def energy(v):
        return sum(x*x for x in v)

    def signed_sums(vectors):
        if not vectors:
            return {(0, 0, 0)}
        return {tuple(sum(s*x for s, x in zip(signs, row)) for row in zip(*vectors))
                for signs in product((-1, 1), repeat=len(vectors))}

    def walk(word, budget):
        gens = []
        previous = signed_sums(gens)
        fours = 0
        for v in word:
            assert energy(v) <= budget
            gens.append(v)
            while len(gens) >= 2:
                pair = next(((a, b, q) for a, b in combinations(range(len(gens)), 2)
                             for q in sorted(signed_sums([gens[a], gens[b]]))
                             if energy(q) <= budget), None)
                if pair is None:
                    if len(gens) == 4:
                        gens = [min(signed_sums(gens), key=energy)]
                        assert energy(gens[0]) <= budget
                        fours += 1
                    break
                a, b, q = pair
                gens.pop(b)
                gens[a] = q
            current = signed_sums(gens)
            assert len(gens) <= 3 and all(energy(p) < 6*budget for p in current)
            assert current <= {tuple(x+s*y for x, y in zip(p, v))
                               for s in (-1, 1) for p in previous}
            previous = current
        return fours

    # No pair of vertices of this regular tetrahedron can be merged.
    assert walk([(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)], 3) == 1
    walk(THREE, 172548)
    rng = Random(1227)
    letters = [v for v in product(range(-5, 6), repeat=3) if 20 <= energy(v) <= 25]
    for _ in range(64):
        walk(rng.choices(letters, k=32), 25)
    print("Three-generator tests passed, including a required four-way merge.")


def check_transcription():
    """Compare the printed certificate data with the code, when bundled."""
    root = Path(__file__).resolve().parent
    if not (root / "paper.tex").exists():
        print("Standalone copy: skipped source transcription checks.")
        return
    tex = (root / "paper.tex").read_text(encoding="utf-8")
    assert re.findall(r"\\begin\{verbatim\}\n(.*?)\n\\end\{verbatim\}", tex, re.S) == list(STATES.values())
    assert re.findall(r"\\ttfamily ([+-]{5})", tex) == FIVE.split()
    rows = tex.split("Survivors up to sign}")[1].split(r"\end{tabular}")[0].splitlines()[1:]
    assert len(rows) == len(THREE)
    live = {(0, 0, 0)}
    for i, (row, v) in enumerate(zip(rows, THREE), 1):
        data = [tuple(map(int, p.split(","))) for p in re.findall(r"\(([-0-9,]+)\)", row)]
        assert int(row.split("&")[0]) == i and data[0] == v
        new = set()
        for p, sign in product(live, (-1, 1)):
            q = tuple(x+sign*y for x, y in zip(p, v))
            if max(map(abs, q)) < 752:
                new.add(max(q, tuple(-x for x in q)))
        assert new == set(data[1:]), i
        live = new
    assert not live
    for name, word in (("Witness", OLD), ("Three", THREE)):
        src = (root / "lean" / (name + ".lean")).read_text(encoding="utf-8")
        triples = re.findall(r"\((-?\d+),(-?\d+),(-?\d+)\)", src.split("def ")[1])
        assert tuple(tuple(map(int, p)) for p in triples) == word
    print("Matched the TeX tables, lower examples and Lean integer words.")


if __name__ == "__main__":
    check_transcription()
    check_signs()
    check_plane()
    check_three()
    check_generators()
    check_product()
