"""Independent integer replay of first-passage barriers. Python 3.9+."""
from fractions import Fraction as Q
from math import lcm
from lzma import open as open_xz
from pathlib import Path
from itertools import product

N, S = 8, 10**12
LOW, MID, HIGH = 32*S//100, 35*S//100, 38*S//100
FULL = (LOW, HIGH)
RATES = [(56, 42), (42, 56)] * 4
UNIT = 400*S*S  # signed current bounds in multiples of 1/UNIT
ROOT = Path(__file__).resolve().parent


def need(test, why):
    if not test:
        raise ValueError(why)


def matrices(percent):
    """Solve M X = I by rational Gauss-Jordan. Form y rows from X."""
    c = Q(percent, 100)
    r = range(N)
    M = [[Q(i == j) + c*(abs(i-j) == 1) for j in r] for i in r]
    X = [row + [Q(j == i) for j in r] for i, row in enumerate(M)]
    for i in r:
        X[i] = [x/X[i][i] for x in X[i]]
        for j in r:
            if j != i:
                X[j] = [a-X[j][i]*b for a, b in zip(X[j], X[i])]
    A = [row[N:] for row in X]
    need(all(sum(A[i][k]*M[k][j] for k in r) == (i == j)
             for i in r for j in r), 'inverse')
    w = [c]*N
    for i in range(N-2, -1, -1):
        w[i] = c/(1-c*w[i+1])
    rows = []
    for i in r:
        rows.append(A[i] + [-c*A[i][0]])
    for i in r:
        prev = rows[i-1] if i else [Q(0)]*N + [Q(1)]
        row = [a+w[i]*b for a, b in zip(rows[i], prev)]
        need(not any(row[:i]) and row[N] == 0, 'uncancelled term')
        need(all(((-1)**(j-i))*row[j] > 0 for j in range(i, N)), 'sign')
        rows.append(row)
    result = []
    for row in rows:
        d = lcm(*(z.denominator for z in row))
        result.append((d, [int(d*z) for z in row]))
    return result, [(z.numerator, z.denominator) for z in w]


def current(sign, x, lo, hi, param):
    """ceil of max sign*F in units 1/(100*S*S), including reverse flow."""
    n, p, a_pair, b_pair = param
    a = a_pair[sign*(S-x) < 0]
    b = b_pair[sign*x >= 0]
    # Terms are weight * max(0, orientation*(v-hinge))**2.
    h1, h2, h3, h4 = a, a+S-x, S-b, S-b-x
    if 0 <= x <= S or lo == hi:
        v = hi if sign > 0 else lo
        return sign*(n*(max(0, v-h1)**2-max(0, v-h2)**2)
                     - p*(max(0, h3-v)**2-max(0, h4-v)**2))
    terms = ((sign*n, h1, 1), (-sign*n, h2, 1),
             (-sign*p, h3, -1), (sign*p, h4, -1))
    cuts = [lo] + sorted({h for _, h, _ in terms if lo < h < hi}) + [hi]
    best = None
    for l, r in zip(cuts, cuts[1:]):
        # On this piece the objective is A*v^2 - 2*B*v + C.
        A = B = C = 0
        for k, h, direction in terms:
            if direction*(l+r-2*h) > 0:
                A += k
                B += k*h
                C += k*h*h
        top = C + max(l*(A*l-2*B), r*(A*r-2*B))
        if A < 0 and A*r <= B <= A*l:
            top = C - (B*B // A)
        best = top if best is None else max(best, top)
    return best


def enclose(sign, gate, drain, param):
    """Return two ends of an affine upper bound on sign*F."""
    x = drain[sign < 0]
    l, u = gate
    D = H = E = G = 0
    for v in (l, u):
        dv = v[2]-v[0]
        hv = v[2]+v[0]-2*v[1]
        D, H = max(D, abs(dv)), max(H, abs(hv))
        E = max(E, abs(dv+x[2]-x[0]))
        G = max(G, abs(hv+x[2]+x[0]-2*x[1]))
    # H,G are 4 times the chord departures, scaled by S.
    pad = 98*(3*S*(H+G)+D*D+E*E)
    return (pad+4*current(sign, x[0], l[0], u[0], param),
            pad+4*current(sign, x[2], l[2], u[2], param))


def valid(band):
    return all(-LOW <= a <= b <= S+LOW for a, b in zip(*band))


def restrict_band(band, side, numerators, denom, pair_face=False):
    """One alternative lower (0) or upper (1) curve, rounded outwards."""
    if side == 0:
        proposed = tuple(min(n//denom, y) for n, y in zip(numerators, band[1]))
        alt = (proposed, band[1])
    else:
        proposed = tuple(max(-(-n//denom), y) for n, y in zip(numerators, band[0]))
        alt = (band[0], proposed)
    # Either whole curve is valid. Never mix the two by tightening controls.
    if valid(alt) and (pair_face or
                       (1-2*side)*(numerators[0]-denom*band[side][0]) > 0):
        return alt
    return band


def slab(bands, j, m, params, system):
    rows, weights = system
    # bands store (lower triple, upper triple), first x, then optional y
    du = int(j < 10*m)
    start = min(10*m, j)*S//(10*m)
    ramp = tuple(start + du*k*(S//(20*m)) for k in range(3))
    X = [(ramp, ramp)] + bands[:N]
    need(all(valid(b) for b in X), 'voltage domain or order')
    need(all(all(a <= b for a, b in zip(*band)) for band in bands[N:]), 'pair order')
    # A local cache is keyed by the complete gate, drain, sign and device.
    cache = {}
    for t, band in enumerate(bands):
        i = t % N
        num, den = weights[i]
        factor, coeff = rows[t]
        for side, face in enumerate(band):
            sign = 2*side-1
            limits = X.copy()
            if t < N:
                limits[i+1] = (face, face)
                if len(bands) > N and i > 0:
                    # U_y - U_x bounds w*x_prev above, L_y - L_x below.
                    diff = [den*(y-x) for y, x in zip(bands[N+i][side], face)]
                    limits[i] = restrict_band(X[i], side, diff, num)
            else:
                diff = [den*y-num*v for y, v in zip(face, X[i][side])]
                limits[i+1] = restrict_band(X[i+1], 1-side, diff, den, pair_face=True)
            left = right = sign*coeff[N]*du*(UNIT//10)
            for k in range(N):
                a = sign*coeff[k]
                if not a:
                    continue
                key = (1 if a > 0 else -1, limits[k], limits[k+1], params[k])
                if key not in cache:
                    cache[key] = enclose(*key)
                l, r = cache[key]
                left += abs(a)*l
                right += abs(a)*r
            scale = sign*(2*m)*(UNIT//S)*factor
            need(left < scale*(face[1]-face[0]) and right < scale*(face[2]-face[1]),
                 f'slab {j}, observation {t}, side {side}: strict test failed')


# Explicit contract. Each point is (driver, opponent) in units of 0.01 V.
CELLS = ('00', '01', '10', '110', '111')
CASES = {
    'fine': (10, 'P', 80, 'box'),
    'fast': (10, 'V', 100, (32, 32)), 'slow': (10, 'V', 100, (38, 38)),
    'naiveF': (10, 'V', 40, (32, 38)), 'naiveS': (10, 'V', 40, (38, 32)),
    'stressF': (18, 'V', 100, (32, 32)), 'stressS': (18, 'V', 100, (38, 38)),
    **{f'cell{i+1}': (18, 'P', 40, s) for i, s in enumerate(CELLS)},
}


def problem(spec):
    c, mode, m, choice = spec
    bounds = [FULL]*(2*N)
    if isinstance(choice, tuple):
        a, b = choice
        label = (('+' if a == 32 else '-') + ('+' if b == 38 else '-'))*N
        bounds = [(q*S//100, q*S//100) for q in choice]*N
    elif choice == 'box':
        label = choice
    else:
        label = ''.join('h*' if ch == '0' else 'l*' for ch in choice).ljust(16, '*')
        for i, ch in enumerate(choice):
            bounds[2*i] = ((LOW, MID), (MID, HIGH))[int(ch)]
    return f'{c} {mode} {m} {label}', [(*RATES[i], *bounds[2*i:2*i+2]) for i in range(N)]


def cover(cells):
    # Every closed half-box of the first three drivers must be contained.
    for half in product(((LOW, MID), (MID, HIGH)), repeat=3):
        target = [(half[i] if i < 3 else FULL, FULL) for i in range(N)]
        need(any(all(a <= l <= u <= b for i in range(N)
                     for (a, b), (l, u) in zip(params[i][2:], target[i]))
                 for params in cells), f'uncovered {half}')


def recover(values, histories):
    # Each stored column is a fifth backward difference with zero prehistory.
    for k, prev in enumerate(histories):
        values = [a+b for a,b in zip(values, prev)]
        histories[k] = values
    return values


def replay(stream, spec):
    c, mode, m, _ = spec
    header, params = problem(spec)
    need(next(stream, '').strip() == header, 'wrong case')
    need(S % (20*m) == 0, 'inexact ramp grid')
    system = matrices(c)
    count = N if mode == 'V' else 2*N
    histories = [[0]*(4*count) for _ in range(5)]
    previous = [(0, 0)]*count
    first = above = None
    for j, line in enumerate(stream):
        values = list(map(int, line.split()))
        need(len(values) == 4*count, 'wrong row length')
        values = recover(values, histories)
        bands = [((l, values[4*i], values[4*i+1]), (u, values[4*i+2], values[4*i+3]))
                 for i, (l, u) in enumerate(previous)]
        slab(bands, j, m, params, system)
        lower, upper = bands[N-1]
        if first is None and max(upper) >= S//2:
            first = j
        if above is None and lower[2] > S//2:
            above = j+1
        previous = [(l[2], u[2]) for l, u in bands]
    need(above is not None and first is not None and first < above, 'incomplete passage')
    return Q(first, m)-5, Q(above, m)-5


def claims(results):
    def hull(names):
        names = tuple(names)
        return min(results[k][0] for k in names), max(results[k][1] for k in names)

    def show(label, outer, fast, slow, cap):
        lo, hi = outer
        sep = results[slow][0]-results[fast][1]
        need(sep > 0, 'unseparated witnesses')
        ratio = (hi-lo)/sep
        need(ratio < Q(cap), 'width claim')
        print(f'{label}  all [{ps(lo)}, {ps(hi)}]  worst [{ps(results[slow][0])}, {ps(hi)}]'
              f'  spread >= {ps(sep)}  width/spread <= {ratio} < {cap}')
    show('c=0.10', results['fine'], 'fast', 'slow', '1.272')
    show('c=0.18', hull(k for k in CASES if k.startswith('cell')), 'stressF', 'stressS', '1.928')
    old = hull(('naiveF', 'naiveS'))
    need(results['fast'][1] < old[0] and results['slow'][0] > old[1], 'corner comparison')
    print('Both uncoupled corners are strictly beaten.')


def ps(q):
    n = q*10000
    need(n.denominator == 1 and n >= 0, 'display precision')
    return f'{int(n)//10000}.{int(n)%10000:04d}'


def controls(name):
    return open_xz(ROOT/'data'/(name+'.xz'), 'rt', encoding='ascii')


def main():
    cover([problem(spec)[1] for name, spec in CASES.items() if name.startswith('cell')])
    results = {}
    for name, spec in CASES.items():
        with controls(name) as stream:
            results[name] = replay(stream, spec)
        print(f'{name:9}', *(ps(x) for x in results[name]), flush=True)
    claims(results)
    # Reporting contract only. No expected endpoint enters replay.
    printed = [line.split() for line in (ROOT/'delays.txt').read_text(encoding='ascii').splitlines()[1:]]
    need(printed == [[k, ps(l), ps(u)] for k, (l,u) in results.items()], 'delay table mismatch')
    print('Verified all cases and delays.txt.')


if __name__ == '__main__':
    main()
