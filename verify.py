"""Sequential proof replay. Python 3.9+, standard library and a C++17 compiler."""
import os
from fractions import Fraction as Q
from pathlib import Path
import lzma
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
SQUARE = {
    'fine': '10 P 80 box',
    'fast': '10 V 100 ' + '+-'*8, 'slow': '10 V 100 ' + '-+'*8,
    'naiveF': '10 V 40 ' + '+'*16, 'naiveS': '10 V 40 ' + '-'*16,
    'stressF': '18 V 100 ' + '+-'*8, 'stressS': '18 V 100 ' + '-+'*8,
    **{'cell'+str(i+1): '18 P 40 ' + ''.join(v+'*' for v in s).ljust(16, '*')
       for i, s in enumerate(('hh', 'hl', 'lh', 'llh', 'lll'))},
}
SMOOTH = dict.fromkeys(('box', 'fast', 'slow', 'long', 'longfast', 'longslow'))


def require(test, reason):
    if not test:
        raise ValueError(reason)


def ps(x):
    v = 10000*x
    require(v.denominator == 1 and v >= 0, 'display')
    return f'{int(v)//10000}.{int(v)%10000:04d}'


def negative(exe, name, first, position, reason):
    # Collapse one pair of first-step barriers to the initial zero.
    fields = first.split()
    for index in position:
        fields[index] = b'0'
    result = subprocess.run([exe, name], input=b' '.join(fields)+b'\n',
                            capture_output=True)
    require(result.returncode == 1 and reason in result.stderr,
            f'expected rejection of {name} {position} on slope')
    print('Rejected changed controls', name, position, flush=True)


def replay(kind, cases, tmp):
    source = ROOT/kind
    exe = tmp/kind
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-ftrapv',
                    str(source/'check.cpp'), '-o', str(exe)], check=True)
    print(kind, flush=True)
    lengths = {}
    with tempfile.TemporaryFile() as stream:
        for name, header in cases.items():
            with lzma.open(source/'data'/(name+'.xz')) as file:
                if header:
                    require(file.readline().decode('ascii').strip() == header, name)
                data = file.read()
                cols = (64 if ' P ' in header else 32) if header else (
                    36 if name.startswith('long') else 32)
                rows = data.splitlines()
                require(all(len(line.split()) == cols for line in rows), 'fields')
                lengths[name] = len(rows)
                del rows
                stream.write(data+b'\n')
                first = data.partition(b'\n')[0]
                if name == 'fine':
                    negative(exe, name, first, [0,1,2,3], b': slope')
                if name == 'box':
                    negative(exe, name, first, [0,1], b': face')
                    negative(exe, name, first, [16,17], b': face')
                if name == 'long':
                    negative(exe, name, first, [16,17], b': face')
        stream.seek(0)
        result = subprocess.run([exe], stdin=stream, check=True, stdout=subprocess.PIPE,
                                text=True).stdout.splitlines()
    require(len(result) == len(cases), 'missing results')
    delays = {}
    steps = 0
    for name, line in zip(cases, result):
        key, a, b, slash, m, *extra = line.split()
        require(name == key and slash == '/' and extra[:3] == ['minus','5','ps'], line)
        lo, hi = Q(int(a),int(m))-5, Q(int(b),int(m))-5
        require(0 < lo <= hi, 'passage')
        require(lengths[name] == int(b), f'{name} file boundary')
        steps += int(b)
        delays[name] = lo, hi
        print(f'{name:10} [{ps(lo)}, {ps(hi)}] ps', *extra[3:])
    expected = [row.split() for row in (source/'delays.txt').read_text().splitlines()[1:]]
    require(expected == [[k, ps(a), ps(b)] for k,(a,b) in delays.items()], 'table')
    require(steps == (41029 if kind == 'square' else 51174), 'step count')
    print(steps, 'steps', flush=True)
    return delays


def width(tag, outer, fast, slow, limit):
    a, b = outer
    sep = slow[0]-fast[1]
    require(a <= fast[0] <= fast[1] < slow[0] <= slow[1] <= b, tag)
    ratio = (b-a)/sep
    require(ratio < Q(limit), 'ratio')
    print(f'{tag}: [{ps(a)}, {ps(b)}] ps, worst [{ps(slow[0])}, {ps(b)}] ps, '
          f'spread >= {ps(sep)}, '
          f'width/spread <= {ratio} < {limit}')


def main():
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'model_test'
        subprocess.run([os.environ.get('CXX','c++'), '-std=c++17', '-O2', '-ftrapv',
                        str(ROOT/'model_test.cpp'), '-o', str(exe)], check=True)
        subprocess.run([exe], check=True)
        a = replay('square', SQUARE, Path(tmp))
        b = replay('smooth', SMOOTH, Path(tmp))
    require(a['fast'][1] < a['naiveF'][0] and a['slow'][0] > a['naiveS'][1],
            'corner comparison')
    cells = [v for k,v in a.items() if k.startswith('cell')]
    hull = min(v[0] for v in cells), max(v[1] for v in cells)
    width('square 0.10', a['fine'], a['fast'], a['slow'], '1.272')
    width('square 0.18', hull, a['stressF'], a['stressS'], '1.928')
    width('smooth inverters', b['box'], b['fast'], b['slow'], '1.739')
    width('smooth mixed', b['long'], b['longfast'], b['longslow'], '2.128')
    print(f'Both corner comparisons passed. Verified in {time.monotonic()-start:.1f} s.')


if __name__ == '__main__':
    main()

