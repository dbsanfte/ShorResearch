"""Conditional classical factoring from coarse magnitudes of complete Salié sums.

For an odd modulus N and a unit t write e_N(x)=exp(2 pi i x/N). Define

  R_N(t) = sum_(z²=1 mod N) e_N(tz)
         = eps_N/sqrt(N) sum_(h unit) (h/N) e_N(-h-t²/(4h)).

The quotient inside e_N is modular division. eps_N=1 or i according as
N=1 or 3 mod 4. Insert the additive-character indicator of z²=1. If
g=gcd(h,N)>1, shifting z by N/g kills the inner sum for unit t. At unit h
the quadratic Gauss sum, by completing the square, is
eps_N sqrt(N) (h/N) e_N(-t²/(4h)); valid also on nonsquarefree N. See
Handbook of Finite Fields, Thm 6.1.172 for the classical Salié evaluation
(https://jackgiffin.com/main/pdfs/Handbook-of-Finite-Fields-Gary-L-Mullen.pdf#page=197).

Oracle: on every odd m and unit t, provide a fixed nonnegative integer
within 1 of |R_m(t)|. Its inputs and outputs have polynomial bit length.
We show that a polynomial-time implementation of this oracle would imply
randomized polynomial-time complete integer factoring. Conversely, given
the prime-power factors, CRT gives one factor of the form 2*cos per component.
Fixed additive accuracy is obtained
using O(log m) working bits by bounding each factor by 2. A constant
additive error here is relative to the square-root normalization of the
original exponential sum. Summing over all units has exponential cost.

Proof of the Fourier signal. Write m_i=p_i^v_i for the prime powers of N.
All roots of one are independent signs in these components. Thus

  R_N(t)=prod_i 2 cos(2 pi u_i t/m_i),   u_i=(N/m_i)^(-1) mod m_i.

Fix a component i, put X=cos(4 pi u_i t/m_i), and let A be the absolute
product of the remaining factors. Over uniform t, A is independent of X,
E[X]=0, E[X²]=1/2, and |R|=A sqrt(2+2X). Every remaining log-magnitude
has mean (log 2)/m_j, since prod_(z^m_j=1)(1+z²)=2 for odd m_j.
Consequently E[log A]>=0 and log A<=(omega(N)-1)log 2, including when the
remaining product is empty. Bounding the mean on the two sides of
-log 2 gives Pr[A>=1/2]>=1/omega(N)>=1/b, b=bit_length(N).

Use the increasing piecewise-linear function L(s)=j+s/2^j-1 on s>=1,
j=floor(log_2 s). Its slopes are between 1/s and 2/s almost everywhere.
For any fixed amplification factor v>=1, take F(t)=L(1+v|R_N(t)|).
Conditional on A, F increases with X. When A>=1/2 its slope with respect
to X is at least vA/((1+vA sqrt(2+2X))*sqrt(2+2X)) >=1/8. Hence its
covariance with X on that event is at least Var(X)/8=1/16: subtract
X/8 and use nonnegative covariance for any increasing function of X.
Off the event the covariance is still nonnegative. Therefore the real
part of the Fourier coefficient at k=2u_i(N/m_i) mod N is >=1/(16b).
Its gcd with N is N/m_i. This proof works for every odd N and all its
prime-power components, with no enumeration of the 2^omega(N) roots.

Amplifying before using the coarse oracle. Set C=1024(b+1), take k equal
to twice the bit length of C, and use k auxiliary distinct primes q>=13,
coprime to N. If one divides N, return that factor. Their product M
has polynomial bit length. Set t'=M t+N sum_q M/q mod NM. The CRT
product gives |R_(NM)(t')|=G|R_N(t)|, G=prod_q 2cos(2pi/q).
Indeed t'/M=t mod N and t'/(NM/q)=1 mod q. Every auxiliary factor
exceeds 3/2, so G>=C. Set v=G/C. We need not calculate G. A rounded
oracle score divided by C gives F within 2/C by the slope bound.
For the zero query use a known upper bound for F(0), adding nonnegative
real mass to every Fourier coefficient. Define the signal to equal F on
the remaining nonunits. The algorithm follows this total signal until it
queries such a nonunit, at which point the gcd immediately gives a divisor.
Otherwise the real signal is
bounded by B=b+k+3, and each of the target coefficients has magnitude
greater than 1/(32(b+1)), even after rounding the oracle at every point.
Use chosen-point Fourier energy search on the actual cyclic group Z/N to
list all such coefficients with bounded failure (interval_fourier_search.py).
Test all reported frequencies by gcd. Fresh repeats, perfect-power testing
and deterministic primality checks give a complete verified factorization.

Two classical evaluation attempts. Uniformly sample h on Z/N and set the
summand to zero on nonunits. Multiplying by eps_N sqrt(N) makes this an
unbiased complex trace estimator, whose variance is exactly phi(N)-|R|².
For comparable odd primes p,q and N=pq, |R|<=4, so the ordinary mean of
K such samples has mean-square error Theta(N/K).

Nor can the reciprocal-phase summand generally be approximated in L² by a
short linear combination of ordinary quadratic phases. In the same balanced
semiprime model let f be the Jacobi-weighted summand, zero on nonunits.
With the normalized counting inner product, probe it by e_N(P(h)) with
P in (Z/N)[X] of bounded degree D>=1. In each prime field the correlation
is O_D(1/sqrt(p)) by the mixed Weil bound: the additive phase has a simple
pole at zero with nonzero residue, excluding Artin-Schreier degeneracy, and
the multiplicative character twists h. CRT gives O_D(1/sqrt(N)) overall.
See Cochrane and Pinner, https://doi.org/10.1016/j.jnt.2005.04.001 .
Two distinct probe phases up to constants have correlation at most
O_D(1/sqrt(min(p,q))) once p,q>D: on at least one component their
nonconstant difference is a polynomial of degree <=D, giving the ordinary
Weil bound (zero for degree one). Therefore the Gram matrix of any
poly(log N) such probes has least eigenvalue >=1/2 for large N, by row
sums. Their span captures at most O_D(number_of_probes/N) squared L²
mass of f, even when the coefficients of the combination are unrestricted.
This concerns approximation of the integrand; a different way of evaluating
its one desired sum could bypass it.
"""

from fractions import Fraction
from math import gcd, prod

from conditional_factoring import is_prime, perfect_power


def magnitude_from_components(n, components):
    """Build the reverse oracle using the supplied odd prime-power factorization."""
    from interval_fourier_search import _Grid

    components = tuple(components)
    if n < 3 or n % 2 == 0 or prod(components) != n:
        raise ValueError("expected the whole odd prime-power factorization")
    weights = []
    for m in components:
        other = n//m
        if m <= 1 or gcd(m,other) != 1:
            raise ValueError("expected pairwise coprime primary components")
        weights.append((other * pow(other, -1, m)) % n)
    grid = _Grid(n, 1, 1)

    def magnitude(t):
        # Each cosine is accurate to 32n/R, where R>=1024n³. Multiplying
        # by 2 gives error <=1/(16n²). In the product the error is at most
        # len(components)*3^(len(components)-1)/(16n²) < 1/2.
        numer = prod(2*grid.at(4*((w*t) % n))[0] for w in weights)
        return round(Fraction(abs(numer), grid.r**len(weights)))

    return magnitude


def _amplifier(n, count):
    primes = []
    candidate = 13
    while len(primes) < count:
        if is_prime(candidate):
            if n % candidate == 0:
                return candidate, 0, 0
            primes.append(candidate)
        candidate += 2
    product = prod(primes)
    shift = n * sum(product // q for q in primes)
    return None, product, shift


def _linear_log(score, scale):
    """Evaluate L(1+score/scale) exactly with binary shifts and a division."""
    numerator = scale + score
    j = numerator.bit_length() - scale.bit_length()
    if scale << j > numerator:
        j -= 1
    return j - 1 + Fraction(numerator, scale << j)


class _DivisorFound(Exception):
    def __init__(self, divisor):
        super().__init__(divisor)
        self.divisor = divisor


def split_with_salie(n, magnitude, failure_bits=8, rng=None):
    """One attempt on an odd non-prime-power composite with the rounded oracle."""
    from interval_fourier_search import heavy_frequencies

    if n < 3 or n % 2 == 0 or failure_bits < 1:
        raise ValueError("expected an odd input >=3 and positive failure exponent")
    b = n.bit_length()
    scale = 1024*(b+1)
    count = 2*scale.bit_length()
    divisor, product, shift = _amplifier(n, count)
    if divisor:
        return divisor if divisor < n else None
    bound = b + count + 3

    def signal(t):
        if t == 0:
            return bound
        common = gcd(t, n)
        if common > 1:
            raise _DivisorFound(common)
        enlarged = n*product
        score = magnitude(enlarged, (product*t + shift) % enlarged)
        if not isinstance(score, int) or score < 0:
            raise ValueError("expected a nonnegative integer magnitude estimate")
        return _linear_log(score, scale)

    try:
        modes = heavy_frequencies(n, signal, bound, Fraction(1, 32*(b+1)),
                                  failure_bits=failure_bits, rng=rng)
    except _DivisorFound as hit:
        return hit.divisor
    for k in modes or ():
        common = gcd(n, k)
        if 1 < common < n:
            return common
    return None


def factor_from_salie(n, magnitude, failure_bits=8, rng=None):
    """Return the full factor list; bounded failure returns None."""
    if n < 2 or failure_bits < 1:
        raise ValueError("expected n>=2 and positive failure exponent")
    pending = [(n, 1)]
    answer = []
    node_confidence = failure_bits + n.bit_length().bit_length()
    while pending:
        m, multiplicity = pending.pop()
        twos = (m & -m).bit_length()-1
        answer.extend([2]*(twos*multiplicity))
        m >>= twos
        if m == 1:
            continue
        if is_prime(m):
            answer.extend([m]*multiplicity)
            continue
        power = perfect_power(m)
        if power is not None:
            base, degree = power
            pending.append((base, degree*multiplicity))
            continue
        divisor = split_with_salie(m, magnitude, node_confidence, rng)
        if divisor is None:
            return None
        if not 1 < divisor < m or m % divisor:
            raise ArithmeticError("invalid divisor")
        pending.extend(((divisor, multiplicity), (m//divisor, multiplicity)))
    if prod(answer) != n or not all(is_prime(p) for p in set(answer)):
        raise ArithmeticError("factorization check failed")
    return sorted(answer)


def check():
    from cmath import exp
    from math import cos, log, sqrt, tau
    from interval_fourier_search import heavy_frequencies
    from jacobi_marginal import jacobi

    def trace(n, t, components):
        return prod(2*cos(tau*((t * pow(n//m,-1,m)) % m)/m) for m in components)

    checked = coefficients = 0
    for components in ((9,), (3, 5), (9, 5), (7, 25), (3, 5, 7), (9, 11, 13)):
        n = prod(components)
        roots = [x for x in range(n) if x*x % n == 1]
        units = [x for x in range(1,n) if gcd(x,n) == 1]
        rounded_trace = magnitude_from_components(n, components)
        for t in units[:30]:
            lhs = sum(exp(1j*tau*((t*z)%n)/n) for z in roots)
            rhs = sum(jacobi(h,n)*exp(1j*tau*((-h-t*t*pow(4*h,-1,n))%n)/n)
                      for h in units) * (1 if n%4 == 1 else 1j)/sqrt(n)
            assert abs(lhs-rhs) < 1e-9 and abs(lhs-trace(n,t,components)) < 1e-9
            assert abs(rounded_trace(t)-abs(lhs)) <= 1
            checked += 1
        for m in components:
            k = (2*(n//m)*pow(n//m,-1,m)) % n
            coeff = sum(log(1+abs(trace(n,t,components)))*cos(tau*((k*t)%n)/n)
                        for t in range(n))/n
            assert coeff >= 1/(16*n.bit_length())
            assert gcd(k,n) == n//m
            coefficients += 1
        if n in (15, 45, 105):
            # Supply a reference signal even at nonunits so that this check
            # exercises spectral extraction without an early gcd on a query.
            def full_signal(t):
                value = round(10**6 * abs(trace(n,t,components)))
                return _linear_log(value, 10**6)
            modes = heavy_frequencies(n, full_signal, 8, Fraction(1,5))
            found = {gcd(k,n) for k in modes if 1 < gcd(k,n) < n}
            assert found == {n//m for m in components}

    n, components, auxiliary = 45, (9,5), (13,17,19)
    divisor, product, shift = _amplifier(n, len(auxiliary))
    assert divisor is None and product == prod(auxiliary)
    gain = prod(2*cos(tau/q) for q in auxiliary)
    for t in range(1,n):
        if gcd(t,n) == 1:
            a = trace(n*product, t*product+shift, components+auxiliary)
            assert abs(a - gain*trace(n,t,components)) < 1e-9
    for c in (1, 11, 1024):
        for x in (0, 1, c, 2*c, 7*c+1):
            assert 0 <= _linear_log(x,c) <= (1+x).bit_length()+1
    print(f"Verified {checked} normalized Salié identities, {coefficients} "
          "factor-carrying Fourier coefficients, and CRT amplification.")


if __name__ == "__main__":
    check()
