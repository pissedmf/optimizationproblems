"""Exact checks on small and medium instances. Python 3.10+, standard library.

Run with --full for the two sixth powers. No floating-point Fourier transform is used.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm, prod


def require(ok, label):
    if not ok:
        raise ValueError(label)


def profile(q, lengths, coeffs):
    orders = [q // gcd(c, q) for c in coeffs]
    return max(Fraction(prod(h for i, h in enumerate(lengths) if i in J),
                        lcm(*(orders[i] for i in J)))
               for k in range(len(lengths)+1)
               for J in combinations(range(len(lengths)), k))


def phases(q, h, c):
    return [(x, c * pow(x, -1, q) % q) for x in range(1, h+1) if gcd(x, q) == 1]


def moment(q, lengths, coeffs):
    """Group equal phase values before convolution. Entries retain multiplicities."""
    f = Counter({0: 1})
    count = 1
    for h, c in zip(lengths, coeffs, strict=True):
        g = Counter(z for _, z in phases(q, h, c))
        count *= sum(g.values())
        v = Counter()
        for t, a in f.items():
            for z, b in g.items():
                v[(t+z) % q] += a*b
        f = v
    require(sum(f.values()) == count, "fibre masses")
    return count, sum(a*a for a in f.values())


def small_cases():
    print("Prime powers      modulus     scale       normalized ratio")
    for p, k, expected in [(2, 1, 2), (2, 2, 8), (2, 3, 32),
                           (3, 2, Fraction(81, 2)), (5, 1, Fraction(65, 4))]:
        q, h = p**(6*k), p**(2*k)
        lengths, coeffs = (h, h, h), (h*h, h*h, 1)
        a, b = moment(q, lengths, coeffs)
        d = profile(q, lengths, coeffs)
        require(d == h and Fraction(b, a) == expected, "prime-power ratio")
        print(f"p={p}, k={k}        {q:9} {str(d):>9} {str(Fraction(b,a)):>18}")
    print()
    for a, b, h, k, expected in [
            (4, 4, 81, 625, Fraction(19435, 14319)),
            (3, 5, 135, 625, Fraction(16217, 11988)),
            (5, 5, 243, 3125, Fraction(151283, 108355))]:
        q = 3**a * 5**b
        total, energy = moment(q, (h,k), (1,-11))
        require(Fraction(energy, total) == expected, "two-list ratio")
        print(f"Two lists modulo 3^{a} * 5^{b}, lengths {h} and {k}, ratio {expected}")
    q = 105**3
    lengths, coeffs = (75, 147, 105), (343, 27, 125)
    total, energy = moment(q, lengths, coeffs)
    require((total, energy) == (112560, 124836), "triangle counts")
    print(f"Triangle modulo {q}, {total} unit triples and {energy} ordered collisions")
    x, y = (4,4,73), (64,89,16)
    for q, coeffs in [(q,coeffs),(105**4,(104186593, 100481877, 97240625))]:
        def entries(xs):
            return [c * pow(t,-1,q) % q for t,c in zip(xs,coeffs)]
        f, g = entries(x), entries(y)
        require((sum(f)-sum(g)) % q == 0 and x != y, "triangle collision")
        require(sum(f) % q == {105**3: 927780, 105**4: 41676180}[q], "shared target")
        print(f"Shared target modulo {q} equals {sum(f)%q}")
        if q == 105**3:
            for i,j,p in [(0,1,5),(1,2,7),(2,0,3)]:
                require(gcd(f[i]+f[j],p**3) == p == gcd(g[i]+g[j],p**3), "depth one")


def sixth_powers():
    q, h, k = 3**6*5**6, 3125, 3645
    a, b = phases(q,h,1), phases(q,k,-199)
    n = len(a)*len(b)
    # Compute the ordered energy and the relevant off-diagonal part. For the
    # latter only the plus targets with gcd 9 are needed.
    counts = array("I", [0]) * q
    cells = {}
    pairs = {}
    collisions = opposite = 0
    for x,z in a:
        for y,w in b:
            t = (z+w) % q
            collisions += 2*counts[t]+1
            counts[t] += 1
            if gcd(t,q) == 9:
                bucket = pairs.setdefault(t,[])
                for oldw in bucket:
                    if gcd(z-oldw,q) == 25:
                        opposite += 2
                bucket.append(w)
                cells.setdefault((t,x%225,y%225),[]).append((x,y))
    sizes = Counter(map(len,cells.values()))
    secants = 0
    blocks = set()
    for (_,i,j),cell in cells.items():
        if len(cell) == 3:
            (x,y),(u,v),(s,t) = cell
            require((u-x)*(t-y) == (v-y)*(s-x), "cell collinearity")
        for (x,y),(u,v) in combinations(cell,2):
            if (x-u)%1125 == (y-v)%1125 == 0:
                secants += 1
                blocks.add((i,j))
    print(f"Sixth powers modulo {q}, {n} pairs, {collisions} ordered collisions")
    print(f"Off-diagonal ordered collisions with gcds (9,25) equal {opposite}")
    print(f"Cells by size {dict(sorted(sizes.items()))}, {secants} secants in {len(blocks)} blocks")
    require((n,collisions,opposite)==(3240648,4299380,2908), "sixth power counts")
    require(sizes=={1:265772,2:1955,3:124} and (secants,len(blocks))==(648,240), "cells")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include the larger collision count")
    args = parser.parse_args()
    small_cases()
    if args.full:
        sixth_powers()
    print("All requested finite checks passed.")
