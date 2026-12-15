"""Reproduce the archived examples and certify the alternative node sets.

Newton iteration only suggests rational points. Every accepted enclosure uses
rational arithmetic, the comparison in Certificate.lean and a geometric series.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
import json, subprocess, sys, tempfile, zipfile


def require(flag, detail):
    if not flag:
        raise ArithmeticError(detail)


def replay(source):
    checksum = sha256(Path(source).read_bytes()).hexdigest()
    require(checksum == '304a297c8279c8bcb8bffbf45084aa098437ee4e974ee8adcfff2457512b43b6', checksum)
    with zipfile.ZipFile(source) as z, tempfile.TemporaryDirectory() as tmp:
        base = 'critical-divisor-weights/'
        for name in ('checks.py','checks_revision.py'):
            (Path(tmp)/name).write_bytes(z.read(base+name))
        expected = z.read(base+'verified_output.txt')
        launch = "import sys,runpy;sys.path.insert(0,'.');runpy.run_path('checks.py',run_name='__main__')"
        actual = subprocess.run([sys.executable,'-I','-c',launch],cwd=tmp,check=True,
                                stdout=subprocess.PIPE,timeout=180).stdout
        require(actual == expected, actual)
        return dict(zip_sha256=checksum, exact_match=True, stdout_sha256=sha256(actual).hexdigest(),
                    lines=actual.decode().splitlines())


def values(x):
    return [1-3/u-2*sum(1/(u-v)+1/(u+v) for v in x if v!=u) for u in x]


def guess(d):
    x = [D(4*i+3) for i in range(d)]
    with localcontext() as ctx:
        ctx.prec = 85
        for _ in range(100):
            f = values(x)
            err = max(map(abs, f))
            if err < D('1e-58'):
                return [Q(z.quantize(D('1e-35'))) for z in x]
            mat = []
            for i,u in enumerate(x):
                diag = 3/u**2+2*sum(1/(u-v)**2+1/(u+v)**2 for v in x if v!=u)
                mat.append([diag if v==u else 2/(u+v)**2-2/(u-v)**2 for v in x]+[-f[i]])
            for i in range(d):
                pivot = mat[i][i]
                mat[i] = [v/pivot for v in mat[i]]
                for j in range(d):
                    if i!=j:
                        mat[j] = [a-mat[j][i]*b for a,b in zip(mat[j],mat[i])]
            for j in range(100):
                y = [u+row[-1]/2**j for u,row in zip(x,mat)]
                if y[0]>0 and all(u<v for u,v in zip(y,y[1:])) and max(map(abs,values(y)))<err:
                    x = y
                    break
            else:
                raise ArithmeticError('line search')
    raise ArithmeticError('iteration limit')


def down(q):
    return Q(q*10**60//1,10**60)


def up(q):
    return -down(-q)


def expo(x):
    t = x/128
    require(0<t<1,t)
    term = total = Q(1)
    for j in range(1,51):
        term *= t/j
        total += term
    return down(down(total)**128), up(up(total+term*t/51/(1-t/52))**128)


def fixed(k, places):
    a,b = divmod(k,10**places)
    return str(a)+'.'+str(b).zfill(places)


def interval(low, high, places=15):
    return [fixed(low*10**places//1,places),fixed(-((-high)*10**places//1),places)]


def certify(d):
    x = guess(d)
    require(0<x[0] and all(u<v for u,v in zip(x,x[1:])),d)
    # F_i = (x_i - rhsNode_i)/x_i. Take the exact rational maximum.
    residual = max(map(abs, values(x)))
    eps = Q(1,10**28)
    require(residual <= eps, residual)
    box = [(t*(1-eps),t*(1+eps)) for t in x]
    require(all(v<w for (_,v),(w,_) in zip(box,box[1:])), d)
    require(sum(u for u,v in box)<=d*(2*d+1)<=sum(v for u,v in box),d)
    low = high = Q()
    for i,(a,b) in enumerate(box):
        l, h = expo(a)[0]/2, expo(b)[1]/2
        for j,(c,e) in enumerate(box):
            if i == j:
                continue
            s,t = (a*a-e*e,b*b-c*c) if i>j else (c*c-b*b,e*e-a*a)
            require(s>0 and s<=t,(s,t))
            l,h = down(l*(c*c/t)**2),up(h*(e*e/s)**2)
        low,high = low+l, high+h
    require(low>0 and high-low<high*eps*1000,d)
    return dict(d=d, x_candidates=[fixed(int(t*10**35),35) for t in x],
                max_relative_residual_at_most='1e-28', gain=interval(low,high))


def main():
    original = replay(sys.argv[1])
    data = [certify(d) for d in range(1,13)]
    require([list(map(Q,x['x_candidates'])) for x in data[:2]] ==
            [[3],[Q(5,2),Q(15,2)]], 'small dimensions')
    old = interval(*( (27*expo(Q(2))[j]+expo(Q(6))[j])/32 for j in (0,1)))
    print(json.dumps(dict(archive=original, laguerre_d2_gain=old,
                          hermite=data),indent=2,sort_keys=True))


if __name__=='__main__':
    main()
