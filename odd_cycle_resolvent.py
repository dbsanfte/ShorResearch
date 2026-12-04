"""Recover a modular order from a constant-accuracy trace of one sparse fraction.

For an odd-order unit g, let d=ord_N(g) and U the shift on its d-element
orbit. With normalized trace tr and e>=0 define

  T(e) = tr(U^(-e) (I+U)^(-1))
       = mean_{z^d=1} z^(-e)/(1+z) = (-1)^(e mod d)/2.

Indeed (I+U) times sum_{j<d} (-U)^j is 2I. Taking the trace picks the
single term in residue class e. This includes z=1 and the case d=1.
The squared norm of each inverse column is exactly d/4. A direct estimator
using a uniformly chosen complex root has mean squared error (d-1)/4 per
sample (complex variance); its mean has a constant gap from zero.

Observe the sign of T(e) relative to (-1)^e. It first disagrees at e=d,
and disagrees throughout [d,2d). Doubling then binary search recover d
from O(log N) calls, each requiring absolute accuracy strictly below 1/2.
Conversely, knowing d suffices to evaluate T exactly in polynomial time.
The full algorithm takes the trace evaluator as an input; it does not
construct that evaluator from N,g. It first strips powers of two by
raising the original base to 2^bit_length(N) and restores them by squaring.

Sparse approximation obstruction. On the d-point grid the discrete Fourier
coefficients of 1/(1+z) all have magnitude 1/2. Every s-term Laurent
polynomial therefore has mean squared approximation error at least
max(0,d-s)/4 by Parseval. For uniform error <1/2 over all shifted traces,
every one of the d residue classes must occur among its exponents. Algebraic
representations with division are outside this explicit monomial bound.

Moving the pole away from the circle makes the tradeoff explicit. For
0<rho<1 the shifted traces of 1/(1+rho*z) are (-rho)^(e mod d)/(1+rho^d).
Its mean squared magnitude is (1-rho^d)/((1-rho^2)*(1+rho^d)). A fixed
gap c>0 at every residue requires rho^(d-1)>=c and therefore
1-rho<=log(1/c)/(d-1) for d>1. More generally, for ANY one filter whose
d shifted traces have magnitude at least c, Parseval gives mean squared
magnitude >=d*c^2. Thus changing the shape of a common filter cannot keep
both constant signal in every shift and polynomial second moment for
uniform per-root evaluation at large order. This is about the estimator;
it neither forbids structured classical algorithms nor rules out other
importance distributions.
"""

from fractions import Fraction
from math import gcd


def order_from_trace(n, a, trace):
    """trace(n, g, e) must approximate the real T(e) to error < 1/2."""
    if not isinstance(n, int) or n < 2 or not isinstance(a, int) or gcd(n, a) != 1:
        raise ValueError("expected a unit modulo N >= 2")
    b = n.bit_length()
    g = pow(a, 1 << b, n)

    def before_return(e):
        val = trace(n, g, e)
        if val == 0:
            raise ValueError("zero trace estimate has insufficient accuracy")
        return (val > 0) == (e % 2 == 0)

    lower, upper = 0, 1
    while before_return(upper):
        lower, upper = upper, 2*upper
        if upper >= 2*n:
            raise ValueError("inconsistent trace signs")
    while upper - lower > 1:
        mid = (lower + upper)//2
        if before_return(mid):
            lower = mid
        else:
            upper = mid
    order = upper
    value = pow(a, order, n)
    for _ in range(b + 1):
        if value == 1:
            return order
        order *= 2
        value = value*value % n
    raise ValueError("trace signs failed the modular check")


def _check():
    from cmath import exp
    from math import pi
    from phase_gram import phase_gram

    spectral_checks = 0
    for d in range(1, 64, 2):
        roots = [exp(2j*pi*k/d) for k in range(d)]
        spect = [1/(1+z) for z in roots]
        energy = sum(abs(x)**2 for x in spect)/d
        assert abs(energy-d/4) < 1e-10
        for e in range(2*d+1):
            values = [z**(-e)*x for z,x in zip(roots,spect)]
            avg = sum(values)/d
            assert abs(avg-(-1)**(e % d)/2) < 1e-10
            assert abs(sum(abs(x-avg)**2 for x in values)/d-(d-1)/4) < 1e-10
            spectral_checks += 1
        for rho in (0.5, 0.875, 1-1/(2*d)):
            damped = [1/(1+rho*z) for z in roots]
            energy = (1-rho**d)/((1-rho**2)*(1+rho**d))
            assert abs(sum(abs(x)**2 for x in damped)/d-energy) < 1e-10
            for e in (0, d-1, d+1):
                avg = sum(z**(-e)*x for z,x in zip(roots,damped))/d
                assert abs(avg-(-rho)**(e%d)/(1+rho**d)) < 1e-10

    order_checks = 0
    for n in range(2, 100):
        for a in range(1,n):
            if gcd(n,a) != 1:
                continue
            order = next(d for d in range(1,n) if pow(a,d,n)==1)
            odd = order//(order & -order)
            def noisy_trace(modulus, unit, e):
                assert modulus == n and pow(unit,odd,n) == 1
                sign = (-1)**(e % odd)
                noise = Fraction((-1)**(e.bit_count()), 3)
                return Fraction(sign,2) + noise
            assert order_from_trace(n,a,noisy_trace) == order
            order_checks += 1

    # n=23, generator 2 has order 11. A sparse quotient Gram uses
    # denominator-weighted primitive embeddings. Its projection to rationals
    # gives zero at every nontrivial root, although the required full trace
    # at e=16 is -1/2. Even averaging the projections fails.
    proxies = []
    for j in range(11):
        gram = phase_gram(23, pow(2,j,23), [{-16:1}, {0:1,1:1}])
        proxies.append(gram[0][1] / gram[1][1])
    assert proxies == [Fraction(1,2)] + [Fraction(0)]*10
    assert sum(proxies)/11 == Fraction(1,22)
    print(f"{spectral_checks} explicit Fourier traces and {order_checks} order recoveries passed")
    print("At N=23, g=2, e=16 the desired trace is -1/2 and the averaged Gram proxy is +1/22.")


if __name__ == "__main__":
    _check()
