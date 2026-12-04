"""Use raw arithmetic parity as the scalar Fourier signal in order finding.

Inputs: odd N, unit a of order r, Q dyadic >= N^2. Sign means (-1)^z
on the canonical residue 0<=z<N. The scalar Fourier probability of a
sequence F of Q signs is |sum_x F(x) exp(-2*pi*i*x*y/Q)/Q|^2.

1. Exact affine ensemble. Choose u,v independently uniform mod N and set
F(x)=sign(u*a^x+v mod N). For fixed labels z,z' the two affine outputs
are uniform and independent conditional on their shared class modulo
h=gcd(z-z',N): the difference is uniform on h*(Z/N), and v makes the
first residue independent of that difference. Each class has N/h terms
with alternating signs. The conditional mean has magnitude h/N. Thus the
sign autocorrelation is (h/N)^2. This is also the probability that both
independent uniform residues U,V annihilate z-z' modulo N. Equivalently,
z=z' mod N/D, where D=gcd(U,V,N). Comparing every coefficient of the
squared finite Fourier amplitude proves the exact mixture identity

    averaged parity Fourier law = E_D ShorLaw(N/D, a; Q).

Use the constant sequence at modulus 1. The full-modulus term has weight
prod_{p|N}(1-1/p^2) >= prod_{p odd}(1-1/p^2)=8/pi^2. The formula is
valid for repeated prime powers. It yields an order reduction even if
the scalar sampler is only available at the original modulus. Every
individual characteristic coefficient is exactly computable with gcd
and modular powering, without sampling or expanding the Fourier series.

2. Remove the affine shift. For F(x)=sign(u*a^x mod N) with u uniform,
the lag-d correlation is C(h)=N^-1 sum_z sign(z)sign(hz mod N), h=a^d.
Below it is computed exactly in O(log N) Euclidean steps once h is known.
For odd r the signs still suffice: in L^2(Z/N), sign(z) has total squared
mass alpha=2/(N*sin(pi/(2N)))^2 >=8/pi^2 on the additive frequencies
±(N-1)/2. Dilation by a permutes additive frequencies. These two orbits
are disjoint since -1 is outside <a>, and each frequency is a unit.
For their normalized two-mode projection the averaged bin distribution
is exactly ShorLaw: each mode yields the work-label equality kernel and
their paths never cross. Replacing this projection by sign(z) changes
the output distribution by at most sqrt(1-alpha) in TV, by pure-state
trace distance and the Fourier measurement isometry.

Uniform multipliers also give a direct prime-power guarantee for every r,
including even orders. Write f(z)=sign(z), t=(N-1)/2 and U_h f(z)=f(hz).
The additive Fourier coefficients at ±t have modulus
1/(N*sin(pi/(2N))) >= 2/pi. Every other coefficient has modulus <=1/3
by the odd-index formula below. For a unit h distinct from ±1, dilation
permutes the coefficients and moves both dominant indices off ±t.
Parseval and the reverse triangle inequality at just these two indices give

    1-C(h) = ||f-U_h f||²/2 >= (2/pi-1/3)².

At h=-1 the signs differ at every nonzero z, so 1-C(-1)=2-2/N.
On the exact r-grid, let J be a Fourier bin for the sign signal with
uniform u. For a prime ell|r, averaging exp(2*pi*i*m*J/ell) over m
is the indicator ell|J. Its expectation at each m is C(a^(mr/ell)).
All ell-1 nonidentity shifts satisfy the bound above, whence

    Pr[ell does not divide J] >= (1-1/ell)*(2/pi-1/3)² > 1/25.

These bins supply the full ell-part of r in their reduced denominator.
On the finite Q-grid the nearest-bin estimate in part 3 applies to
the direct sum over all u. For b=bit_length(N)>=12 its error rho is
<1/64, so the square-root probability of the corresponding nearest bins
is at least (2/pi)/5-1/64 > 1/10. Thus mean TV error <=1/200 leaves
success probability >=1/200 per prime, with a uniform multiplier and
independent trials. An equivalent sampler can draw the averaged bin law
directly. This denominator bound applies without a TV comparison to Shor.

This correlation also recognizes small multiplicative relations. Put
t=(N-1)/2. Index the additive frequencies by t*j mod N for odd -N<j<=N.
The scalar sign's Fourier transform there has magnitude
1/(N*|sin(pi*j/(2N))|) <= 1/|j|, by summing the geometric series.
The squared mass omitted by retaining |j|<=B is <=2/B. If h is a unit
and its dilation maps the retained frequencies off the same set, then
|C(h)|<=2*sqrt(2/B) by Cauchy-Schwarz and unitarity of dilation.
Therefore |C(a^d)|>=1/H forces v*a^d=w mod N for some signed odd
v,w of magnitude <=16H^2. Such a relation is recovered in O(H^2)
operations. A nonunit v can directly expose a factor when 16H^2<N.
For unit v, reduce v,w by their ordinary gcd (also a unit mod N).
There is a converse formula for the resulting coprime signed odd ratio:

    |C(w/v) - 1/(v*w)| <= 4*(|v|+|w|)/N.

Indeed set z=2*v*t mod N in the average for C. Its integrand becomes
H(v*t/N) H(w*t/N) for H(s)=(-1)^floor(2*frac(s)). This step function
has at most 2*(|v|+|w|) jumps counting period boundaries. On the mesh
t/N each jump alters the Riemann sum from the integral by at most 2/N,
including values at endpoints. Its integral is 1/(v*w): the Fourier
coefficients of H are 2/(pi*i*j) at signed odd j, zero at even j.
Matching v*j=w*k requires j=w*t,k=v*t for odd t. Summing the products
uses Parseval for H (mean square one). Thus whenever N>256H^3, high
correlation supplies a factor or a ratio with |v*w|<=2H. For unit v
each fixed pair specifies at most one lag mod r, so O(H log(2H)/r)
of all lags can attain the threshold without uncovering a factor.
Conversely |v*w|<=H/2 implies bias >=1/H in this large-N range.
Choosing informative lags remains a separate arithmetic problem.

3. Remove the full-sized random multiplier. Put b=bit_length(N) and
F_i(x)=sign(2^i*a^x mod N), i=1,...,b. These b signs encode every
residue z injectively, since the ith parity is floor(2^i z/N) mod 2,
the ith fractional binary digit of z/N. Together they give floor(2^b z/N).
For each prime l|r, each x, and each 0<j<l, the labels at x and
x+j*r/l are distinct; their b signs differ in at least one coordinate.
By averaging these shifts over j=0,...,l-1 and applying Parseval on the
r-cycle, the spectral mass at frequencies k with l not dividing k,
averaged over uniform i, is at least 2*(1-1/l)/b >=1/b. Those k give a
reduced phase denominator carrying the full l-part of r.

Finite-grid transfer needs no random time shift. At y_j=nearest(Q*j/r),
the amplitude is the jth row of a matrix times the r-point normalized
Fourier coefficients of F_i. The diagonal has magnitude >=2/pi by the
sine quotient. Off-diagonal entry (j,k) has magnitude <= r/(Q*d), where
d is the nonzero circular distance between j and k: use sin(pi*t)>=2t
for 0<=t<=1/2 and remove the possible 1/(2Q) rounding displacement.
Row and column absolute off-diagonal sums are <=rho=2r(1+log r)/Q,
so the off-diagonal operator has norm <=rho. Restricting to any subset
of rows, the Euclidean triangle inequality (also for the direct sum over
i) gives the square-root probability of its nearest bins at least
(2/pi)*sqrt(mean r-grid mass)-rho. For b>=12, rho<=2(1+b)/2^(b-1)
< (2/pi-1/2)/sqrt(b), so each prime-power succeeds with probability
>=1/(4b). A scalar sampler of mean TV error <=1/(8b) suffices. LCM the
continued-fraction denominators recovered from independent trials, verify
a^E=1, and use the usual gcd ladder. Small N can be handled directly.
If ±2 belongs to <a>, the jth sign is a time shift, up to an overall
sign, of the raw LSB. On the r-grid all b spectra then coincide, and the
same finite-grid bound proves that multiplier 1 alone suffices.

Individual time-domain signs, all affine ensemble lag correlations, and
all unshifted uniform-multiplier lag correlations are classical polynomial
time. The reduction still needs a sampler for the squared Fourier law
of the given single sign sequence; cheap access to lags is insufficient
in this derivation. The Fourier/Parseval identities used here can be
compared with the Lean declarations sum_hat_mul_conj and sum_norm_hat_sq:
https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Algebra/AddChar/Fourier.lean#L53-L73
May and Schlieper's prior quantum one-bit compression uses universal
hashing: https://arxiv.org/abs/1905.10074 .
"""

from fractions import Fraction
from math import gcd, lcm
from random import SystemRandom

from robust_fourier import convergent_denominators, fourier_grid


def _floor_sum(count, modulus, slope, intercept):
    """Sum floor((slope*x+intercept)/modulus) for 0<=x<count, nonnegative inputs."""
    total = 0
    while True:
        whole, slope = divmod(slope, modulus)
        total += whole*count*(count-1)//2
        whole, intercept = divmod(intercept, modulus)
        total += whole*count
        count, intercept = divmod(slope*count+intercept, modulus)
        if count == 0:
            return total
        modulus, slope = slope, modulus


def dilation_correlation(n, multiplier):
    """Exact average sign(z)*sign(multiplier*z mod n) on an odd modulus."""
    if n < 3 or n % 2 == 0:
        raise ValueError("expected odd n >= 3")
    h = multiplier % n
    disagree = 0
    for parity in (0, 1):
        count = (n+1-parity)//2
        odd_quotients = (_floor_sum(count, n, 2*h, h*parity)
                         - 2*_floor_sum(count, 2*n, 2*h, h*parity))
        disagree += count-odd_quotients if ((h+1)*parity) % 2 else odd_quotients
    return Fraction(n-2*disagree, n)


def small_ratio(n, a, lag, inverse_correlation):
    """Find a short odd relation v*a^lag=w mod n when the lag correlates.

    For 16H^2<n both entries are nonzero proper residues up to sign.
    For smaller moduli an exact order search costs polynomial time in H.
    """
    if (n < 3 or n % 2 == 0 or gcd(n, a) != 1
            or not isinstance(inverse_correlation, int) or inverse_correlation < 1):
        raise ValueError("expected an odd modulus, unit and positive integer H")
    bound = 16*inverse_correlation**2
    h = pow(a, lag, n)
    for v in range(1, min(bound, n)+1, 2):
        w = v*h % n
        if w % 2 == 0:
            w -= n
        if abs(w) <= bound:
            if gcd(v, n) == 1:
                common = gcd(v, abs(w))
                return v//common, w//common
            return v, w
    return None


def ensemble_characteristic(n, a, q, d, affine=True):
    """Exact dth characteristic coefficient of the finite-Q averaged law."""
    if n < 3 or n % 2 == 0 or gcd(a, n) != 1 or q < 1:
        raise ValueError("expected odd n, unit a and a positive grid")
    d %= q

    def lag(length):
        h = pow(a, length, n)
        if affine:
            return Fraction(gcd(h-1, n)**2, n**2)
        return dilation_correlation(n, h)

    return ((q-d)*lag(d) + d*lag(q-d))/q


def multiple_from_parity_spectrum(n, a, sample, failure_bits=8, rng=None,
                                  *, uniform_multiplier=False):
    """Recover an order multiple given sample(n,a,Q,multiplier) on a scalar sign.

    By default choose a fresh power of two as in part 3; mean TV error
    at most 1/(8b) suffices. With uniform_multiplier=True, use a fresh
    uniform residue as in part 2; mean TV error at most 1/200 suffices.
    In that mode a direct sampler for the averaged law may ignore the
    multiplier. Calls are independent. Return None or a verified multiple.
    """
    if n < 3 or n % 2 == 0 or gcd(a, n) != 1 or failure_bits < 1:
        raise ValueError("expected odd n, a unit and positive failure bits")
    bits = n.bit_length()
    if bits < 12:
        order, residue = 1, a % n
        while residue != 1:
            order += 1
            residue = residue*a % n
        return order
    q = fourier_grid(n)
    rng = rng if rng is not None else SystemRandom()
    exponent = 1
    trial_factor = 200 if uniform_multiplier else 8*bits
    for _ in range(trial_factor*(bits.bit_length()+failure_bits)):
        multiplier = (rng.randrange(n) if uniform_multiplier
                      else pow(2, rng.randrange(1, bits+1), n))
        y = sample(n, a, q, multiplier)
        if not isinstance(y, int) or not 0 <= y < q:
            raise ValueError("scalar Fourier sampler returned an invalid bin")
        for denominator in convergent_denominators(y, q, n):
            exponent = lcm(exponent, denominator)
        if pow(a, exponent, n) == 1:
            return exponent
    return None


if __name__ == "__main__":
    from cmath import exp
    from collections import Counter
    from math import pi, tau
    from random import Random

    def sign(z):
        return 1-2*(z%2)

    def spectrum(values):
        length = len(values)
        roots = [exp(-1j*tau*j/length) for j in range(length)]
        return [abs(sum(v*roots[(x*y) % length] for x,v in enumerate(values))/length)**2
                for y in range(length)]

    # The original 15 example has a flat spectrum at precisely its four phases.
    signs_15 = [sign(pow(2,x,15)) for x in range(4)]
    assert signs_15 == [-1, 1, 1, 1]
    assert all(abs(value-.25) < 1e-12 for value in spectrum(signs_15))
    # A single fixed multiplier loses every nonzero phase on this composite.
    assert pow(3,9,9841) == 1 and all(pow(3,x,9841) != 1 for x in range(1,9))
    assert [sign(pow(3,x,9841)) for x in range(9)] == [-1]*9

    euclidean_cases = 0
    short_cases = 0
    for n in range(3, 140, 2):
        for h in range(n):
            direct = Fraction(sum(sign(x)*sign(h*x % n) for x in range(n)), n)
            assert direct == dilation_correlation(n, h)
            if h != 1 and gcd(h,n) == 1:
                assert 1-direct >= (2/pi-1/3)**2
            euclidean_cases += 1
            if n > 64 and gcd(h,n) == 1 and 2*abs(direct) >= 1:
                v, w = small_ratio(n,h,1,2)
                assert (v*h-w) % n == 0 and max(abs(v),abs(w)) <= 64
                short_cases += 1
    for n in (315, 1009, 65537):
        for v in range(1, 20, 2):
            for w in range(-19, 20, 2):
                if gcd(v*w, n) == 1 and gcd(v,w) == 1:
                    coeff = dilation_correlation(n, w*pow(v, -1, n))
                    assert abs(coeff-Fraction(1,v*w)) <= Fraction(4*(v+abs(w)),n)

    bin_cases = denominator_cases = 0
    for n in (3, 5, 9, 15, 21, 25, 27, 35):
        for a in range(1, n):
            if gcd(a,n) != 1:
                continue
            labels = [1]
            while (next_label := labels[-1]*a % n) != 1:
                labels.append(next_label)
            r = len(labels)
            bit_spectra = [spectrum([sign((2**i*z) % n) for z in labels])
                           for i in range(1, n.bit_length()+1)]
            uniform_spectra = [spectrum([sign(u*z % n) for z in labels]) for u in range(n)]
            for prime in (2,3,5,7,11,13,17,19,23,29,31):
                if r % prime == 0:
                    mass = sum(p for ps in bit_spectra for j,p in enumerate(ps) if j % prime)
                    assert mass+1e-10 >= 2*(1-1/prime)
                    uniform_mass = sum(p for ps in uniform_spectra
                                       for j,p in enumerate(ps) if j % prime)/n
                    by_lags = 1-sum(dilation_correlation(n, labels[m*r//prime])
                                    for m in range(prime))/prime
                    assert abs(uniform_mass-by_lags) < 1e-10
                    assert by_lags >= (1-1/prime)*(2/pi-1/3)**2
                    denominator_cases += 1
            q = 8  # exercises also short grids with incomplete periods
            roots = [exp(-1j*tau*j/q) for j in range(q)]
            for affine in (False, True):
                shifts = range(n) if affine else (0,)
                masses = [0.]*q
                for u in range(n):
                    for v in shifts:
                        bins = spectrum([sign((u*labels[x % r]+v) % n) for x in range(q)])
                        for y,p in enumerate(bins):
                            masses[y] += p/(n*len(shifts))
                for d in range(q):
                    coeff = sum(p*roots[(d*y) % q] for y,p in enumerate(masses))
                    assert abs(coeff-float(ensemble_characteristic(n,a,q,d,affine))) < 1e-10
                    bin_cases += 1
                if affine:
                    multiplicities = Counter(gcd(u,v,n) for u in range(n) for v in range(n))
                    mixed = [0.]*q
                    for divisor, count in multiplicities.items():
                        modulus = n//divisor
                        labs = [labels[x % r] % modulus for x in range(q)]
                        for y in range(q):
                            terms = [sum(roots[x*y % q] for x in range(q) if labs[x]==v)
                                     for v in set(labs)]
                            mixed[y] += count*sum(abs(t)**2 for t in terms)/(n*q)**2
                    assert max(abs(s-t) for s,t in zip(mixed,masses)) < 1e-10
                    assert multiplicities[1]/n**2 >= 8/pi**2
    # Finite-Q conditional reduction exercised with an exact scalar sampler
    # at r=4. The four r-grid bins are represented exactly on this Q grid.
    rng = Random(599)
    n, a = 4097, 64
    assert pow(a, 4, n) == 1 and pow(a, 2, n) != 1
    def sampler(n, a, q, multiplier):
        probs = spectrum([sign(multiplier*pow(a, j, n) % n) for j in range(4)])
        return rng.choices(range(4), weights=probs)[0]*(q//4)
    for uniform in (False, True):
        result = multiple_from_parity_spectrum(n, a, sampler, rng=rng,
                                               uniform_multiplier=uniform)
        assert result is not None and pow(a, result, n) == 1
    # Direct nearest-bin evaluation on nonaligned finite grids, without
    # diagonalizing the cycle or assuming the latent phases are incoherent.
    for n, a, r, primes in ((2049,2,22,(2,11)), (3073,2,219,(3,73))):
        labels = [pow(a,j,n) for j in range(r)]
        assert len(set(labels)) == r and pow(a,r,n) == 1
        q = fourier_grid(n)
        full = {p: 0. for p in primes}
        for i in range(1, n.bit_length()+1):
            fs = [sign((2**i*z) % n) for z in labels]
            for j in range(r):
                y = (2*q*j+r)//(2*r)
                root = exp(-1j*tau*y/q)
                phase = -tau*((r*y+q//2) % q-q//2)/q
                common, extra = divmod(q,r)
                sections = {}
                for length in (common, common+1):
                    sections[length] = (length if phase == 0 else
                        (exp(1j*phase*length)-1)/(exp(1j*phase)-1))
                amplitude = sum(s*root**x*sections[common+(x<extra)]
                                for x,s in enumerate(fs))/q
                for p in primes:
                    if j % p:
                        full[p] += abs(amplitude)**2
        assert min(full.values()) >= 0.25  # before dividing by b
    print(f"Checked {euclidean_cases} Euclidean correlations, {bin_cases} finite-grid "
          f"coefficients, {denominator_cases} prime-power bounds and {short_cases} short ratios.")
