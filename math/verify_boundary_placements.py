"""Generate optimal boundary configurations and verify every pairwise distance."""

import argparse
from decimal import Decimal, getcontext
from itertools import combinations


getcontext().prec = 60
ZERO, ONE, TWO, THREE = map(Decimal, range(4))
SQRT2 = TWO.sqrt()
SQRT3 = THREE.sqrt()
HALF_DIAGONAL = ONE / SQRT2


def square(n):
    if n == 2:
        return SQRT2, [(ZERO, ZERO), (ONE, ONE)]
    if n == 3:
        t = TWO - SQRT3
        return (ONE + t * t).sqrt(), [(ZERO, t), (ONE - t, ONE), (ONE, ZERO)]

    q, r = divmod(n, 4)
    c = ONE - HALF_DIAGONAL
    extra = (ZERO, ((TWO - c * c).sqrt() - c) / TWO,
             HALF_DIAGONAL, (Decimal(6).sqrt() + SQRT2) / 4)[r]
    f = (ONE - extra * extra).sqrt()
    side = q + extra
    distance = ONE / side
    quotients = ((0, 0, 0, 0), (1, 0, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0))
    if r == 0:
        start = (ZERO,) * 4
    elif r == 2:
        start = (ZERO, HALF_DIAGONAL, ZERO, HALF_DIAGONAL)
    else:
        start = (ZERO, f, HALF_DIAGONAL, extra)
    points = []
    for edge, (offset, surplus) in enumerate(zip(start, quotients[r])):
        for j in range(q + surplus):
            t = (offset + j) / side
            positions = ((t, ZERO), (ONE, t), (ONE - t, ONE), (ZERO, ONE - t))
            points.append(positions[edge])
    return distance, points


def triangle(n):
    k = (n + 2) // 3
    points = []
    for i in range(k):
        t = Decimal(i) / k
        points.append((t, ZERO))
    for i in range(k):
        t = Decimal(i) / k
        points.append((ONE - t / TWO, SQRT3 * t / TWO))
    for i in range(k):
        t = Decimal(i) / k
        points.append(((ONE - t) / TWO, SQRT3 * (ONE - t) / TWO))
    return ONE / k, points[:n]


def on_square(x, y):
    return ZERO <= x <= ONE and ZERO <= y <= ONE and (x in (ZERO, ONE) or y in (ZERO, ONE))


def on_triangle(x, y, eps):
    return (
        y >= -eps and y <= SQRT3 * min(x, ONE - x) + eps
        and min(abs(y), abs(y - SQRT3 * x), abs(y - SQRT3 * (ONE - x))) <= eps
    )


def verify(n):
    eps = Decimal('1e-55')
    results = []
    for shape in (square, triangle):
        distance, points = shape(n)
        assert len(points) == len(set(points)) == n
        if shape == square:
            assert all(on_square(x, y) for x, y in points)
        else:
            assert all(on_triangle(x, y, eps) for x, y in points)
        min_squared = min((x - a) ** 2 + (y - b) ** 2 for (x, y), (a, b) in combinations(points, 2))
        assert abs(min_squared - distance**2) < eps, (n, shape.__name__, min_squared, distance)
        results.append(distance)
    return results


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sizes', nargs='*', type=int, default=list(range(2, 101)))
    args = parser.parse_args()
    for n in args.sizes:
        if n < 2:
            parser.error('each size must be at least 2')
        first, second = verify(n)
        if len(args.sizes) <= 20 or n <= 9:
            print(f'n={n:3}: square={first:.12f}; equilateral triangle={second:.12f}')
    print(f'Verified both configurations at {len(args.sizes)} sizes.')
