"""Two classical ways of approaching the root trace from the unfactored modulus.

For odd N and a unit u, the ordinary complete Kloosterman sum on N² satisfies

    (1/N) sum_{x unit mod N²} e_{N²}(x + u²/x) = sum_{W²=u² mod N²} e_{N²}(2W).

In the block x=h+jN the phase is h+u²/h+jN(1-u²/h²) modulo N².
The j-sum vanishes unless h²=u² mod N. Each survivor lifts uniquely to W
because 2h is a unit, and x+u²/x−2W=(x−W)²/x modulo N². This gives
an exact N-candidate algorithm. For u=1 every nontrivial centered h has
|h|>=sqrt(N+1). Uniform draws find any survivor with probability 2^omega(N)/N.
For the classical prime-power evaluation see https://doi.org/10.5802/jtnb.665 .

Newton's map (h²+1)/(2h) gives a sharp failure case for finding survivors.
If p=3 mod 4 and h avoids 0,1,-1 mod p, every subsequent iterate does too.
Its numerator cannot vanish and its numerator minus or plus the denominator
is (h−1)² or (h+1)². On N=pq with both primes 3 mod 4, the chance a uniform
seed ever exposes a prime via an iterate's numerator, denominator or h²−1 is
at most 3/p+3/q. This concerns those three tests only.

Another idea retains fixed quadratic modes of the Salié trace as functions
of the requested frequency t. Allow arbitrary coefficients and a constant:

    A(t) = sum_h c_h e_N(h t²),     Y(t) = |sum_{z²=1 mod N} e_N(zt)|.

For the SIGNED root trace R on all t mod N, Parseval gives ||R||²=2^omega(N).
Its correlation with a nonunit mode h vanishes: each complete quadratic
Gauss sum has unit linear coefficient z. For unit h its absolute value is
exactly 2^omega(N)/sqrt(N), because completing the square depends on z only
through z²=1. Distinct unit differences give pairwise coherence 1/sqrt(N).
Thus H<=sqrt(N)/2 such modes capture at most 2H*4^omega(N)/N of squared
norm; a nonunit nonzero difference already gives a proper gcd.

For balanced distinct odd primes p,q tending to infinity and uniform UNIT t,
the following argument excludes a uniform additive-one approximation by this
linear model with poly(log N) modes. Frequencies can depend on N. A nonzero
nonunit h or a nonunit difference between distinct frequencies factors N.
Otherwise put beta=1/((sqrt(p)−1)(sqrt(q)−1)). Any distinct pair of modes
has correlation of absolute value <=beta: in each prime field a nondegenerate
quadratic Gauss sum after removing zero has normalized size <=1/(sqrt(p)−1).
This bound is uniform in an additional linear term. By CRT, Y is a product
of two shifted-frequency copies of |2 cos| with independent local inputs.
Their Fourier series have l¹ norm 8/pi, since the cosine coefficients at
harmonic 2j have magnitude (8/pi)/(4j²−1) and the constant is 4/pi.
Therefore |<Y−EY,e_N(h t²)>|<=[(8/pi)²+4]beta for unit h. At h=0 it is
zero. For H modes including zero and (H−1)beta<=1/2, Gershgorin bounds
the inverse Gram operator norm by 2. Projection of Y−EY onto the span
captures at most 2H[(8/pi)²+4]² beta² mean square. But Var(Y) tends to
4−(4/pi)^4>1, by the local cosine Riemann sums. Thus even the best linear
fit has mean-square error >1 for all sufficiently large balanced semiprimes
in this regime. Frequency choices depending on t and nonlinear algorithms
are outside this argument.
"""

from cmath import exp
from math import gcd, pi, sqrt, tau


def phase(residue, modulus):
    return exp(1j * tau * (residue % modulus) / modulus)


def stationary_lifts(n, u=1):
    """Find the nonvanishing blocks using only modular tests over Z/n."""
    if n < 3 or n % 2 == 0 or gcd(n, u) != 1:
        raise ValueError("expected an odd modulus >=3 and a unit")
    for h in range(n):
        defect = h*h - u*u
        if defect % n == 0:
            step = -(defect // n) * pow(2*h, -1, n) % n
            yield h + n*step


def magnitude_fit(n, frequencies):
    """Variance, best-fit error, and largest centered unit-chirp correlation."""
    units = [t for t in range(n) if gcd(t, n) == 1]
    roots = [h for h in range(n) if (h*h-1) % n == 0]
    target = [abs(sum(phase(h*t, n) for h in roots)) for t in units]

    def dot(x, y):
        return sum(a.conjugate()*b for a, b in zip(x, y)) / len(x)

    mean = sum(target) / len(target)
    centered = [v-mean for v in target]
    largest = 0
    residual = list(target)
    basis = []
    for h in frequencies:
        column = [phase(h*t*t, n) for t in units]
        if gcd(h, n) == 1:
            largest = max(largest, abs(dot(column, centered)))
        for vector in basis:
            weight = dot(vector, column)
            column = [a-weight*b for a, b in zip(column, vector)]
        length = dot(column, column).real ** 0.5
        vector = [v/length for v in column]
        basis.append(vector)
        weight = dot(vector, residual)
        residual = [a-weight*b for a, b in zip(residual, vector)]
    return dot(centered, centered).real, dot(residual, residual).real, largest


if __name__ == "__main__":
    for n in (15, 27, 45, 65, 77, 105):
        square = n*n
        for u in (1, 2):
            direct = sum(phase(x+u*u*pow(x, -1, square), square)
                         for x in range(square) if gcd(x, n) == 1) / n
            grouped = sum(phase(2*w, square) for w in stationary_lifts(n, u))
            assert abs(direct-grouped) < 1e-11
    for n in (45, 77):
        roots = [h for h in range(n) if (h*h-1) % n == 0]
        signed = [sum(phase(h*t, n) for h in roots) for t in range(n)]
        for h in range(n):
            correlation = sum(v*phase(-h*t*t, n) for t, v in enumerate(signed))/n
            expected = len(roots)/sqrt(n) if gcd(h, n) == 1 else 0
            assert abs(abs(correlation)-expected) < 1e-11
    p, q = 127, 131
    beta = 1/((sqrt(p)-1)*(sqrt(q)-1))
    variance, error, correlation = magnitude_fit(p*q, range(6))
    assert correlation <= ((8/pi)**2+4)*beta
    assert 1 < error <= variance
    print("12 square-modulus identities and 122 signed correlations verified")
    print(f"magnitude variance {variance:.6f}, six-mode fit MSE {error:.6f}, "
          f"largest centered unit-chirp correlation {correlation:.6f}")
