"""Evaluate the two formulas in Iterates.lean. Python 3.11 or later."""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb, prod


def path_coefficients(n):
    """Return the exact polynomial via strict paths and divided differences."""
    if n < 0:
        raise ValueError("negative time")
    coeffs = [Fraction(0) for _ in range(2**n + 1)]

    def visit(powers, k, weight):
        divided = sum(
            Fraction(p**n, prod(p - q for q in powers if p != q))
            for p in powers
        )
        coeffs[k] += weight * divided
        if len(powers) <= n:
            for d in range(1, k + 1):
                edge = powers[-1] * (-1)**d * comb(k, d)
                visit(powers + (3**(k+d),), k + d, weight * edge)

    visit((3,), 1, 1)
    return coeffs


def horner(coeffs, x):
    value = 0
    for c in reversed(coeffs):
        value = value * x + c
    return value


def series_coefficients(N):
    """Enclose the first N normalized coefficients at the current precision."""
    from flint import arb
    b = [arb(1)]
    for k in range(1, N):
        half = sum((b[i] * b[k-1-i] for i in range(k//2)), arb(0))
        center = b[k//2]**2 if k % 2 else 0
        b.append((2*half + center) / (3**k - 1))
    return b


def enclosure(x, n, m):
    """Arb ball including rounding plus the analytic error 2 / 3**m."""
    from flint import arb, ctx, fmpq
    if not (0 <= x <= 1 and n >= 0 and m >= 0):
        raise ValueError("need 0 <= x <= 1, n >= 0 and m >= 0")
    N = 2**(n+2) + m
    # Guard bits for the cancellation in F. Arb tracks the actual error.
    with ctx.workprec(2*N + 48):
        if n == 0:
            return arb(fmpq(x.numerator, x.denominator))
        u = min(x, 1-x)
        z = arb(fmpq(u.numerator, u.denominator))
        k = n + m
        for _ in range(k):
            # Equivalent to (1-sqrt(1-4z/3))/2, stable also near zero.
            z = (2*z) / (3*(1+(1-4*z/3).sqrt()))
        t = 3**(n+k) * z
        approx = t * horner(series_coefficients(N), -t)
        return approx + arb(0, (arb(2) / 3**m).upper())


def check():
    """Compare both formulas with direct rational iteration as an independent test."""
    from flint import fmpq
    polynomials = [path_coefficients(n) for n in range(6)]
    for n, p in enumerate(polynomials):
        assert all(c.denominator == 1 for c in p)
        assert p[1] == 3**n and abs(p[-1]) == 3**(2**n-1)
    assert polynomials[2] == [0, 9, -36, 54, -27]
    num_exact = num_series = 0
    for j in range(-4, 17):
        x = Fraction(j, 12)
        value = x
        for n in range(7):
            if n < len(polynomials):
                assert horner(polynomials[n], x) == value
                num_exact += 1
            if 0 <= x <= 1:
                ball = enclosure(x, n, 48)
                exact = fmpq(value.numerator, value.denominator)
                assert abs(ball.mid().fmpq() - exact) <= ball.rad().fmpq()
                assert ball.rad().fmpq() < fmpq(3, 3**48)
                num_series += 1
            value = 3*value*(1-value)
    print(f"{num_exact} exact evaluations and {num_series} interval checks passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=Fraction, nargs="?", default=Fraction(1, 7))
    parser.add_argument("n", type=int, nargs="?", default=4)
    parser.add_argument("--m", type=int, default=48)
    parser.add_argument("--exact", action="store_true", help="finite paths for small n")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    elif args.exact:
        print(horner(path_coefficients(args.n), args.x))
    else:
        print(enclosure(args.x, args.n, args.m).str(50))
