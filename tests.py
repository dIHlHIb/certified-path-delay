"""Adversarial checks for the replay code. Run python3 -B tests.py."""
from io import StringIO
from itertools import product
from random import Random
from verify import (Q, S, LOW, HIGH, FULL, RATES, CASES, current, enclose,
                    matrices, slab, replay, problem, cover, need, controls, restrict_band)


def rejects(func, *args):
    try:
        func(*args)
    except ValueError:
        return
    raise AssertionError('accepted damaged test')


def raw(v, x, n, p, a, b):
    def device(k, g, d):
        # Exchange source and drain if necessary. Evaluate by region.
        if d < 0:
            return -device(k, g-d, -d)
        if g <= 0:
            return 0
        return k*(g*g if d >= g else d*(2*g-d))
    return device(n, v-a, S-x) - device(p, S-v-b, x)


def reference(s, x, lo, hi, param):
    # Endpoint enumeration + possible stationary values for x>1 after reflection.
    n, p, A, B = param
    if s < 0:
        return reference(1, S-x, S-hi, S-lo, (p, n, B, A))
    best = None
    for a, b in product(A, B):
        candidates = [lo, hi]
        if x > S:
            candidates.extend([S-b-Q(n*(x-S), p), Q(p*(S-b)+n*(a+S-x), p+n)])
        for v in candidates:
            if lo <= v <= hi:
                z = raw(v, x, n, p, a, b)
                if best is None or best < z:
                    best = z
    return -(-best // 1)


def oracles():
    rng = Random(354017)
    def pick():
        return rng.randint(-LOW, S+LOW)
    for j in range(3000):
        x = (-LOW, -1, 0, 1, S-1, S, S+1, S+LOW, pick(), pick(), pick(), pick())[j%12]
        g = sorted([pick(), pick()]) if j%3 else [-LOW, S+LOW]
        param = (*RATES[(j//12)%2], FULL, FULL)
        for s in (-1, 1):
            need(current(s, x, *g, param) == reference(s, x, *g, param), 'extremum')

    def blend(z, a, b):
        return (1-z)*a+z*b

    def at(z, q):
        return blend(z, blend(z, *q[:2]), blend(z, *q[1:]))

    for j in range(800):
        # Non-affine curves, interior gate, drain and threshold choices.
        gate, drain = [tuple(zip(*(sorted([pick(), pick()]) for _ in range(3))))
                       for _ in range(2)]
        z = Q(rng.randrange(101), 100)
        v, x = (blend(Q(rng.randrange(21), 20), *(at(z, q) for q in band))
                for band in (gate, drain))
        n, p = RATES[j%2]
        for s in (-1, 1):
            bound = blend(z, *enclose(s, gate, drain, (n, p, FULL, FULL)))
            val = raw(v, x, n, p, rng.randint(LOW, HIGH), rng.randint(LOW, HIGH))
            need(4*s*val <= bound, 'slab interpolation')


def damage():
    spec = CASES['fine']
    header, params = problem(spec)
    with controls('fine') as f:
        head, first = next(f), next(f)
    need(head.strip() == header, 'header')
    rejects(replay, StringIO(head + first), spec)
    rejects(replay, StringIO(head.replace('80', '40') + first), spec)
    rows = list(map(int, first.split()))
    bands = [((0,l,m), (0,u,v)) for l,m,u,v in zip(*[iter(rows)]*4)]
    args = (0, 80, params, matrices(10))
    slab(bands, *args)
    # With time derivatives from the other side of the ramp knot this fails.
    rejects(slab, bands, 800, *args[1:])
    rejects(slab, bands[::-1], *args)
    # Change only an interior control, preserving order and both endpoints.
    altered = bands.copy()
    lo, hi = altered[0]
    altered[0] = (lo, (0,lo[1],hi[2]))
    rejects(slab, altered, *args)
    # Use a synthetic zero vector field to isolate strictness at coincidence.
    zeros = [((0,0,0),)*2]*8
    rejects(slab, zeros, 800, 80, [(0,0,FULL,FULL)]*8, matrices(10))
    # Crossed projected coefficients must move outwards.
    need(restrict_band(((1,2,3),(4,5,6)), 1, [-2,7,4], 2)
         == ((1,2,3),(1,4,3)), 'outward repair')
    parts = [problem(s)[1] for name,s in CASES.items() if name.startswith('cell')]
    cover(parts)
    for i in range(5):
        rejects(cover, parts[:i]+parts[i+1:])


if __name__ == '__main__':
    oracles()
    damage()
    print('Passed 6000 signed extrema, 1600 interior evaluations and replay fault tests.')

