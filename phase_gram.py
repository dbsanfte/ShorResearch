"""Exact rational relations among sparse waveforms at a hidden root of unity.

Input: a unit A modulo N and sparse rational Laurent polynomials P_i. Write
d = ord_N(A), z = exp(2 pi i/d). The rational nullspace of phase_gram is
exactly the relations among the P_i(z). No order or factorization is supplied.

Proof. Let E be the distinct absolute exponent differences appearing in the
Gram entries. Choose C = 2|E|+1 and let B be the product of primes <= C.
For u=A^e the computable weight w(e) is zero unless ord(u)=h divides B;
in that case it is mu(h)/phi(h). On these frequencies w is the Fourier
transform of one full-support probability measure on the primitive residues
modulo d. To see this, use the CRT coordinates u mod p^v of a residue k
mod d. At p<=C use uniform units. Averaging a character of order 1, p or
at least p^2 then gives 1, -1/(p-1) or 0, respectively. At p>C give u
mass (1-cos(2 pi m u/p))/p^v. This is positive exactly on the units,
with Fourier support at 0 and +/-m*p^(v-1). The local frequency of each
listed exponent includes a fixed CRT unit multiplier. Avoid its two bad
choices for m if it gives a character of order p. There are at most 2|E|
bad nonzero residues and p-1>2|E|. Taking the product of all local laws
gives the claimed moments. All choices of m are only used in the proof.

Thus v^T G v is a positive weighted sum of |sum_i v_i P_i(z^k)|^2 over
every primitive k. For rational v vanishing at one primitive k is equivalent
to vanishing at all, by cyclotomic Galois conjugacy. Rational elimination
gives all relations. In particular, rational_value determines whether a
sparse fraction is rational and, if so, returns its value. The cutoff,
number of differences, bit length of B and modular power costs are all
polynomial in the explicitly listed input. Clearing a common coefficient
denominator D gives Gram entry denominators dividing D^2*phi(B); standard
minor bounds give polynomial bit lengths in rational elimination.
"""

from fractions import Fraction
from functools import lru_cache

from sparse_phase_zero import _Ramanujan, _terms, _unit


def phase_gram(n, a, polynomials):
    """Return a symmetric rational matrix with the same rational relations."""
    _unit(n, a)
    rows = [_terms(poly) for poly in polynomials]
    exponents = sorted({e for row in rows for e, _ in row})
    differences = {e - f for i, e in enumerate(exponents) for f in exponents[:i]}
    kernel = _Ramanujan(n, 2 * len(differences) + 1)
    # Absolute differences suffice because all local probability laws are even.
    @lru_cache(maxsize=None)
    def moment(diff):
        if diff == 0:
            return Fraction(1)
        return kernel.truncated(pow(a, diff, n))

    size = len(rows)
    matrix = [[Fraction(0) for _ in rows] for _ in rows]
    for i in range(size):
        for j in range(i + 1):
            value = sum((c * d * moment(abs(e - f))
                         for e, c in rows[i] for f, d in rows[j]), Fraction(0))
            matrix[i][j] = matrix[j][i] = value
    return matrix


def _nullspace(matrix, columns):
    work = [[Fraction(x) for x in row] for row in matrix]
    pivots = []
    for col in range(columns):
        rank = len(pivots)
        source = next((i for i in range(rank, len(work)) if work[i][col]), None)
        if source is None:
            continue
        work[rank], work[source] = work[source], work[rank]
        pivot = work[rank][col]
        work[rank] = [x / pivot for x in work[rank]]
        for i, row in enumerate(work):
            if i != rank and row[col]:
                work[i] = [x - row[col] * y for x, y in zip(row, work[rank])]
        pivots.append(col)
    basis = []
    for free in sorted(set(range(columns)) - set(pivots)):
        vector = [Fraction(0)] * columns
        vector[free] = Fraction(1)
        for i, col in enumerate(pivots):
            vector[col] = -work[i][free]
        basis.append(vector)
    return basis


def phase_relations(n, a, polynomials):
    """Return a rational basis for all relations among the input waveforms."""
    gram = phase_gram(n, a, polynomials)
    return _nullspace(gram, len(gram))


def rational_value(n, a, numerator, denominator):
    """Return F(z)/G(z) if rational, None if irrational, or raise at a pole."""
    gram = phase_gram(n, a, [numerator, denominator])
    norm, cross, denom = gram[0][0], gram[0][1], gram[1][1]
    if not denom:
        raise ZeroDivisionError("denominator vanishes at the hidden root")
    candidate = cross / denom
    return candidate if norm == candidate * cross else None


def invariant_trace(n, a, numerator, denominator, basis):
    """Compute the true uniform mean over primitive conjugates using a basis.

    The caller supplies independent sparse Laurent polynomials spanning a
    nonzero rational space W inside Q(z). Test if R=F/G maps W into W.
    Return None if it does not, or the exact uniform primitive mean if so.
    Multiplication by R then makes W a vector space over the number field
    K=Q(R): Q[R] is already a field since R is algebraic. The matrix has
    characteristic polynomial minpoly(R)^(dim_Q W / [K:Q]). Its normalized
    trace is the average of all conjugates of R, each equally weighted.
    Equal extension counts give that same average over all primitive z.

    For R=X^(-e)/(1+X) at odd order d>1, distinct unit indices k modulo
    sign give distinct magnitudes, since |1+z^k|^2=2+2cos(2pi k/d).
    The degree of R is phi(d), or phi(d)/2 if d divides 2e+1 (the real
    case). Every invariant-space witness has at least that dimension.
    """
    f, g = _terms(numerator), _terms(denominator)
    rows = [_terms(row) for row in basis]
    if not rows:
        raise ValueError("a nonzero invariant-space witness is required")
    def multiply(left, right):
        return _terms((i+j, u*v) for i,u in left for j,v in right)

    # An extra column for G distinguishes a pole from a dependent basis.
    k = len(rows)
    gram = phase_gram(n, a, [multiply(g, p) for p in rows] +
                      [multiply(f, p) for p in rows] + [g])
    if not gram[-1][-1]:
        raise ZeroDivisionError("denominator vanishes at the hidden root")
    if _nullspace([row[:k] for row in gram[:k]], k):
        raise ValueError("the supplied basis is linearly dependent")
    total = Fraction(0)
    for i in range(k):
        indices = [*range(k), k+i]
        block = [[gram[h][j] for j in indices] for h in indices]
        relation = _nullspace(block, k+1)
        if not relation:
            return None
        # The last (free) coefficient is 1. Move the others across the equality.
        total -= relation[0][i]
    return total/k


def _check():
    from cmath import exp
    from math import cos, gcd, pi, prod
    from random import Random
    from sparse_phase_zero import _primes

    def divide_monic(dividend, divisor):
        rem = list(dividend)
        quotient = [0] * max(0, len(rem) - len(divisor) + 1)
        for i in reversed(range(len(quotient))):
            quotient[i] = rem[i + len(divisor) - 1]
            for j, val in enumerate(divisor):
                rem[i + j] -= quotient[i] * val
        return quotient, rem[:len(divisor) - 1]

    @lru_cache(maxsize=None)
    def cyclotomic(d):
        coeff = [-1] + [0] * (d - 1) + [1]
        for i in range(1, d):
            if d % i == 0:
                coeff, rem = divide_monic(coeff, cyclotomic(i))
                assert not any(rem)
        return tuple(coeff)

    def coordinates(d, poly):
        dense = [Fraction(0)] * d
        for e, c in poly:
            dense[e % d] += c
        return divide_monic(dense, cyclotomic(d))[1]

    rng = Random(31953)
    comparisons = 0
    for n in range(2, 60):
        for a in range(1, n):
            if gcd(n, a) != 1:
                continue
            d = next(e for e in range(1, n) if pow(a, e, n) == 1)
            rows = [[(rng.randrange(-80, 81), Fraction(rng.randrange(-3, 4), rng.randrange(1, 8)))
                     for _ in range(rng.randrange(1, 5))] for _ in range(3)]
            rows.append([(e + d, 3*c) for e, c in rows[0]] + rows[1])
            dense = list(zip(*(coordinates(d, row) for row in rows)))
            assert phase_relations(n, a, rows) == _nullspace(dense, len(rows))
            comparisons += 1

    ratio = Fraction(10**100 + 1, 37)
    # 5 has order 96 modulo 97. X^48 = -1, so this ratio equals c.
    assert rational_value(97, 5, [(49, -ratio), (0, ratio)], [(1, 1), (0, 1)]) == ratio
    assert rational_value(97, 5, [(1, 1)], [(0, 1)]) is None
    try:
        rational_value(15, 2, [(0,1)], [(0,1), (2,1)])
    except ZeroDivisionError:
        pass
    else:
        raise AssertionError("missed a zero denominator")
    assert phase_relations(15, 2, [{0:1}, {1:1}, {2:1}]) == [[1, 0, 1]]
    assert phase_relations(7, 3, [[], []]) == [[1, 0], [0, 1]]
    assert phase_relations(7, 3, []) == []

    # At N=33, A=2, y=X^2+X^(-2) satisfies y^2+y-1=0. The two
    # conjugates of 1/(4+y) differ; the physical primitive mean is 7/22.
    y_poly = {2:1, -2:1}
    assert invariant_trace(33, 2, {0:1}, {0:4, **y_poly},
                           [{0:1}, y_poly]) == Fraction(7,22)
    assert invariant_trace(33, 2, {0:1}, {0:4, **y_poly}, [{0:1}]) is None
    trace_checks = 0
    for n, a in [(2,1), (7,3), (23,2), (27,2), (33,2), (37,3), (41,3)]:
        order = next(e for e in range(1,n) if pow(a,e,n)==1)
        degree = len(cyclotomic(order))-1
        basis = [{i:1} for i in range(degree)]
        roots = [exp(2j*pi*k/order) for k in range(order) if gcd(k,order)==1]
        for e in (0, 1, 3, 16):
            exact = invariant_trace(n,a,{-e:1},{0:2,1:1},basis)
            physical = sum(z**(-e)/(2+z) for z in roots)/len(roots)
            assert abs(float(exact)-physical) < 1e-10
            trace_checks += 1

    # Directly build the primitive-only mask in CRT coordinates and compare
    # its actual Fourier transform with the rational kernel, including at
    # nonsquarefree orders and with multiple independent large primes.
    mask_checks = 0
    for d, frequencies in [(2**3 * 11, [1,8,22]), (3**2 * 11*13, [9,99,117]),
                           (11**2 * 3, [3,33]), (17*19, [17,19]), (1, [0])]:
        cutoff = 2*len(frequencies) + 1
        locals_ = []
        for p in _primes(d):
            q = p
            if d % p:
                continue
            while d % (q*p) == 0:
                q *= p
            if p <= cutoff:
                locals_.append((p, q, 0))
                continue
            inv = pow(d//q, -1, q)
            bad = {sign*(e*inv % q)//(q//p) % p for e in frequencies
                   if (e*inv % q) % (q//p) == 0 for sign in (-1,1)}
            m = next(m for m in range(1,p) if m not in bad)
            locals_.append((p, q, m))
        def mass(k):
            if gcd(k,d) != 1:
                return 0
            return prod((1-cos(2*pi*((m*k) % p)/p))/q if m
                        else 1/(q-q//p) for p,q,m in locals_)
        assert abs(sum(mass(k) for k in range(d))-1) < 1e-11
        assert all(mass(k)>0 for k in range(d) if gcd(k,d)==1)
        for e in frequencies:
            h = d // gcd(d,e)
            primes = [p for p in _primes(cutoff) if h % p == 0]
            weight = (Fraction((-1)**len(primes), prod(p-1 for p in primes))
                      if prod(primes) == h else Fraction(0))
            actual = sum(mass(k)*exp(2j*pi*((e*k) % d)/d) for k in range(d))
            assert abs(actual-float(weight)) < 1e-11
            mask_checks += 1
    print(f"{comparisons} exact rational-nullspace comparisons and {mask_checks} CRT moment checks passed")
    print("Order-4 relation: 1 + X^2 = 0. Exact 101-digit rational, irrational and pole cases passed.")
    print(f"{trace_checks} uniform primitive traces verified; irrational filter with two-dimensional witness has exact mean 7/22.")


if __name__ == "__main__":
    _check()
