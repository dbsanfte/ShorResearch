"""A global quadratic Fourier statistic gives a checkable order multiple.

Let r be the order of a modulo N, Q=2^m >= N^2, and Y the first
register of standard Shor order finding after its inverse Fourier transform.
Given an odd c between 1 and Q-1, suppose that for *some* integer ell

    |E exp(2 pi i (c Y^2 + ell Y)/Q)| >= 1/H.

The algorithm below finds a positive E with a^E=1 (mod N), in polynomial
time in log Q, log N and the numerical H. It needs no quantum samples, ell,
or oracle for that expectation. It can also find returns for weaker signals.

Proof. Write e(t)=exp(2 pi i t), T(x)=(1-|x|)_+. The difference of two
exponent indices in the same work-register class is jr, with multiplicity
Q*T(jr/Q). Thus the statistic is the sum of the normalized Fourier
coefficients of the chirp at jr, weighted by T(jr/Q), over signed j.
For Q>=4 the coefficient at d vanishes for ell-d odd (translate by Q/2).
Otherwise its value is gamma * sqrt(2/Q) * e(A*((ell-d)/2)^2/Q), where
A=-c^(-1) modulo Q. Completing the square gives the phase. Squaring the
absolute Gauss sum and using character orthogonality leaves two kernel
terms, both 1, so |gamma|=1.

If r is even and ell odd the statistic vanishes. Otherwise the surviving
j=j0+d0*z have (j0,d0)=(0,1) for even r, and (ell mod 2,2) for odd r.
Set R=r*d0/2, L=Q/R, s=j0/d0. After removing a constant unit phase and
the factor sqrt(2/Q), the statistic is a sum with terms

    T(2*(z+s)/L) * e(alpha*z^2+beta*z),  alpha=A*R^2/Q.

To pass to a Gaussian window, write T(x)=v(x)*exp(-pi*x^2/4).
The inverse Fourier representation of v has L1 norm <16: ||v||_1<=3,
and ||D^2 v||_TV<=80 (on either half of its support |v''|<=36; the
three derivative jumps total <8). Bound its transformed magnitude by
min(3,80/(4*pi^2*t^2)) and split the integral at |t|=1. The triangle
inequality now gives a real frequency b such that

    |G| = |sum_z exp(-pi*((z+s)/L)^2)*e(alpha*z^2+b*z)|
        >= sqrt(Q/2)/(16*H).

Square the sum and group by h=z-z'. Completing the square in z' and
applying Poisson summation to its translated Gaussian gives

    |G|^2 <= L/sqrt(2) * sum_{h,k} exp(-pi/2 *
                     ((h/L)^2 + L^2*(k-2*alpha*h)^2)).

The sum is >= R/(512*H^2) on a lattice of determinant one. Its shortest
length lambda is <=2 by Minkowski. A shortest vector is primitive, so its
parallel lattice lines have separation 1/lambda. On any shifted line the
Gaussian sum is bounded by its centered value (Poisson), at most one plus
its integral divided by the spacing. Applying this twice gives mass at
most (1+sqrt(2)/lambda)*(1+sqrt(2)*lambda) <= 16/lambda.
Consequently lambda <=8192*H^2/R. When r>32768*H^2 this is <1, whereas
a nonzero vertical vector has length >=L>=1. The shortest vector gives

    0<|h|<=8192*H^2*Q/R^2,      |w|=|Q*k-2*A*R^2*h|<=8192*H^2.

Since c*A=-1 mod Q, 2*R^2*h=v*Q+c*w, |v|<=24576*H^2. Its absolute
value E is nonzero, satisfies r^2 | 2E, and is a multiple of r: for
even r, 2R^2=r*(r/2), and for odd r, 2R^2=2r^2. Testing the rectangle
of (v,w) only requires matching powers of a^Q and a^(-c). A modular
match suffices to return a multiple; it need not be the lattice witness.
Small orders are covered by bounded_odd_order.

For odd r>32768*H^2, the congruence also bounds how often a curvature
works for any ell. Now R=r; w=0 would force Q/2 | h, contrary to the
bound on h. Each nonzero w permits at most gcd(w,Q)<=|w| solutions c
for a fixed signed h. Thus O(H^6 * Q/r^2) curvatures in [0,Q) can
attain that threshold, even when ell may be chosen after c.

Conversely at H=2, Q>=32768*r^2 and r odd, all odd c=k*r^2 with
1<=k<=Q/(16384*r^2) attain the threshold. Condition on an eigenphase
j/r. The distance D from Y to Qj/r on the circle exceeds 16 with
probability <=(1/2)*sum_{u>=16} u^-2 <=1/30: the squared geometric
sum is <=1/(4D^2), with at most two bins in each unit-distance shell.
Otherwise rY (mod Q) has a centered representative of magnitude <=16r.
There the real part of e(k*(rY)^2/Q) is >=cos(2*pi/64). Even if every
tail term had real part -1 the average would exceed 1/2. Negating c
conjugates the statistic. These useful curvatures use the hidden order;
this argument gives no public all-input rule for choosing one.

Rational slopes also realize the certificate. For t odd, k positive odd
and coprime to t, set c=k*r^2/t modulo Q (use a modular inverse), r odd.
If r>=256*t^(3/2) and Q>=65536*k*r^2*sqrt(t), then the magnitude at
ell=0 is at least 1/(2*sqrt(t)). To see this, let d be the centered
representative of rY modulo Q. The phase equals

    e(k*d^2/(t*Q)) * e(k*j*d^2/t),     where 1+j*Q=0 modulo t.

The second factor has period t and mean of magnitude 1/sqrt(t), by
quadratic Gauss orthogonality for odd t. Its expectation under d differs
from that mean by <=(16*pi+4)*t/r. Indeed p(d) is a mixture of squared
Dirichlet kernels of lengths floor(Q/r) and ceil(Q/r): the work-register
fibres have those two lengths. Its maximum is <=2/r. The sum of adjacent
absolute differences of p is <=8*pi/r. To see this last bound, a Dirichlet
kernel of length M changes by <=2*pi*M/Q times its l2 norm upon translation
by one, by Plancherel. Cauchy-Schwarz gives the corresponding variation
bound 4*pi*M/Q for the normalized squared kernel. Summation by parts on
centered d, using partial sums <=2t of the centered periodic factor,
now gives the claimed error. For W=ceil(16*sqrt(t)), the event |d|>Wr
has probability <=1/(2*(W-1)) by the eigenphase tail bound above. The
first factor changes the expectation by at most
1/(W-1)+2*pi*k*W^2*r^2/(t*Q). These three errors sum to <1/(2*sqrt(t)).
This family includes curvatures for which neither c nor Q-c is a return.

The curvature-selection search problem on the usual Shor grid is equivalent
to factoring under randomized polynomial-time reductions. In one direction,
project a random unit a to g=a^(2^b) (b=N.bit_length()), of odd order r.
A selector returning an odd c with inverse-polynomial bias for g lets the
algorithm find a multiple E of r. Then 2^b E is a return for a, so Shor's
ordinary gcd ladder splits with probability at least 1/2 on an odd modulus
having multiple distinct prime divisors, EVEN CONDITIONALLY ON g. Indeed
powering by 2^b kills the 2-primary subgroup and permutes the odd part.
The 2-primary component of a therefore stays uniform for every fixed g.
By CRT its local components are independent and cyclic at odd prime powers,
and no 2-order level has mass above 1/2 on one such component. The event
that all levels agree has probability <=1/2. The selector only sees N,g,Q,
so any inverse-polynomial success rate over uniform g in the odd subgroup
on each modulus suffices. Perfect powers and even factors are handled first.

Conversely, given the factorization of an odd N>1, compute t, the odd part
of phi(N); no factorization of any p-1 is needed. For every unit of odd
order r we have r|t and t<=N/2<=sqrt(Q)/2. Choose c=t^2, ell=0. Even at
the ordinary Q>=N^2 this always has real expectation >1/3. In the uniform
eigenphase mixture, write delta for the signed distance of Q*j/r to the
nearest integer. The conditional probability of that bin is at least
sinc(pi*delta)^2 >= 1-pi^2*delta^2/3 (sinc here is sin(x)/x). Since r is
odd and Q a power of two, these displacements run once through the centered
residues divided by r. Their mean square is (r^2-1)/(12*r^2). Thus the
probability P of the nearest-bin event is >=1-pi^2/36. On that event the
phase e(t^2*Y^2/Q)=e((t*delta)^2/Q): multiply the equality between rY
and its error by t/r, then reduce the square modulo Q. Its real part is
>=cos(pi/8) since |delta|<=1/2 and t<=sqrt(Q)/2. Allowing -1 on the
complement gives P*(1+cos(pi/8))-1 > 1/3. This proves the converse
using only the prime powers of N even when its group order is not factored.

Source constructions used in the derivation:
https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Lattice/Gauss/Mass/Coset.lean
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/CyclicEigenbasis.lean
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/QuantumFactoring/CRTLevels.lean
The local QuadraticChirp.lean checks finite Gauss identities and the
final integer certificate. The Gaussian bounds above are a written proof.
"""

from math import gcd

from known_phase import bounded_odd_order


def rectangle_relation(n, a, q, c, v_limit, w_limit):
    """Find a pair (v,w) with nonzero returning exponent v*q+c*w, or None."""
    if n < 2 or gcd(a, n) != 1 or q < 1 or not 0 < c < q:
        raise ValueError("expected a unit and 0 < c < q")
    if min(v_limit, w_limit) < 0:
        raise ValueError("coefficient limits must be nonnegative")
    base = pow(a, c, n)
    inverse = pow(base, -1, n)
    residue = pow(base, w_limit, n)
    by_residue = {}
    for w in range(-w_limit, w_limit + 1):
        # At a given v at most one w gives exponent zero.
        if residue not in by_residue:
            by_residue[residue] = [w]
        elif len(by_residue[residue]) == 1:
            by_residue[residue].append(w)
        residue = residue * inverse % n

    step = pow(a, q, n)
    residue = 1
    for v in range(v_limit + 1):  # simultaneous sign reversal covers v < 0
        for w in by_residue.get(residue, ()):
            exponent = abs(v*q + w*c)
            if exponent:
                return v, w
        residue = residue * step % n
    return None


def rectangle_return(n, a, q, c, v_limit, w_limit):
    """Find a nonzero return |v*q+c*w| in the signed rectangle, or None."""
    pair = rectangle_relation(n, a, q, c, v_limit, w_limit)
    if pair is None:
        return None
    v, w = pair
    return abs(v*q + w*c)


def chirp_return(n, a, q, c, inverse_bias):
    """Find a verified order multiple if the public chirp has the stated bias."""
    if (n < 2 or gcd(a, n) != 1 or q < n*n or q & (q-1) or
            not isinstance(inverse_bias, int) or inverse_bias < 1 or c % 2 == 0):
        raise ValueError("expected a unit, dyadic q >= n^2, odd c, and H >= 1")
    c %= q
    bound = 8192 * inverse_bias**2
    order = bounded_odd_order(n, a, 4*bound)
    if order is not None:
        return order
    width = 1
    while True:
        exponent = rectangle_return(n, a, q, c, 3*width, width)
        if exponent is not None or width == bound:
            return exponent
        width = min(bound, 2*width)


def curvature_from_factorization(prime_powers):
    """Given the prime factorization of an odd N>1, return one good curvature."""
    totient = 1
    for prime, multiplicity in prime_powers:
        if prime < 3 or prime % 2 == 0 or multiplicity < 1:
            raise ValueError("expected positive powers of odd primes")
        totient *= (prime-1)*prime**(multiplicity-1)
    if totient == 1:
        raise ValueError("empty factorization")
    odd_part = totient // (totient & -totient)
    return odd_part**2


def split_with_selector(n, a, q, selector, inverse_bias):
    """One reduction trial. Only the projected odd-order base is sent to the selector."""
    from sparse_vote_projection import ladder_split

    if n < 3 or n % 2 == 0 or not 0 < a < n:
        raise ValueError("expected odd n >= 3 and 0 < a < n")
    common = gcd(a, n)
    if common > 1:
        return common
    two_power = 1 << n.bit_length()
    projected = pow(a, two_power, n)
    c = selector(n, projected, q)
    if c is None or c % 2 == 0:
        return None
    exponent = chirp_return(n, projected, q, c, inverse_bias)
    if exponent is None:
        return None
    split = ladder_split(n, a, exponent*two_power)
    return split.equal_block if split else None


def blum_chirp_reply(n, a, q, c, inverse_bias, rng=None):
    """On a Blum semiprime and Jacobi -1 base, return (factor, fair_sign).

    Exactly one field is populated. If there is no factor the sign simulates
    either quadrature of the chirp at any linear term within TV 1/(2H).
    For T adaptive queries on fresh independent Fourier samples the error
    before finding a factor is at most T/(2H), by sequential coupling.

    Modulo primes 3 mod 4, a square has odd order and a nonsquare has
    twice an odd order. Jacobi -1 puts the two components on different
    sides. Removing all powers of two from any return therefore splits n.
    """
    from jacobi_marginal import jacobi
    from random import SystemRandom

    if n <= 1 or n % 2 == 0 or jacobi(a, n) != -1:
        raise ValueError("expected an odd Blum semiprime and Jacobi -1 base")
    exponent = chirp_return(n, a, q, c, inverse_bias)
    if exponent is None:
        if rng is None:
            rng = SystemRandom()
        return None, 1 if rng.getrandbits(1) else -1
    odd = exponent // (exponent & -exponent)
    factor = gcd(pow(a, odd, n) - 1, n)
    if not 1 < factor < n:
        raise ValueError("input failed the Blum splitting promise")
    return factor, None


if __name__ == "__main__":
    from cmath import exp
    from math import sqrt, tau
    from sparse_vote_projection import ladder_split
    from jacobi_marginal import jacobi

    checked = 0
    for n in range(2, 25):
        for a in range(1, n):
            if gcd(a, n) != 1:
                continue
            q = 1 << (n*n-1).bit_length()
            for c in {1, q-1, q//2-1}:
                for v_max, w_max in ((0, 0), (1, 2), (0, 5), (4, 0), (3, 3)):
                    candidates = {abs(v*q+w*c) for v in range(v_max+1)
                                  for w in range(-w_max, w_max+1)} - {0}
                    verified = {e for e in candidates if pow(a, e, n) == 1}
                    got = rectangle_return(n, a, q, c, v_max, w_max)
                    assert (got in verified) if verified else (got is None)
                    checked += 1

    gauss_checks = 0
    for q in (4, 8, 16, 32):
        roots = [exp(1j*tau*k/q) for k in range(q)]
        for r in range(1, q+1):
            # Directly trace the work label x mod r; square each amplitude.
            probabilities = [sum(abs(sum(roots[(-x*y) % q]
                                          for x in range(s, q, r)))**2
                                 for s in range(r))/q**2 for y in range(q)]
            for c in range(1, q, 2):
                amplitude = sum(roots[(c*y*y) % q] for y in range(q))/q
                assert abs(abs(amplitude) - sqrt(2/q)) < 1e-12
                inverse = pow(c, -1, q)
                for ell in range(q):
                    direct = sum(p*roots[(c*y*y+ell*y) % q]
                                 for y, p in enumerate(probabilities))
                    dual = 0j
                    for d in range(-((q-1)//r)*r, q, r):
                        if (ell-d) % 2 == 0:
                            phase = roots[(-inverse*((ell-d)//2)**2) % q]
                            dual += (1-abs(d)/q)*amplitude*phase
                    assert abs(direct-dual) < 1e-12
                    gauss_checks += 1

    n = 18960730620197339135011
    a = 3258041198701676414689
    odd_order = 524287
    q = 1 << (n*n-1).bit_length()
    lift = 1 << n.bit_length()
    g = pow(a, lift, n)
    # Neither coefficient by itself returns, and the genuine oblique
    # relation (v,w)=(2,-3) returns. A bound of 4 suffices here by the
    # rational-slope argument; the exact odd order falls just below the
    # conservative small-order cutoff for H=4. The t=3 arc argument below
    # gives H=3, for which this example takes the rectangle-search branch.
    c = (5*odd_order**2 * pow(3, -1, q)) % q
    # The t=3 periodic factor only takes two values on a 120-degree arc.
    # Project onto its bisector to get >=1/2 for any weights. The small
    # real phase and tail change the mean by <1/6 for these parameters.
    assert all(pow(g, u, n) != 1 for u in (q, c, q-c))
    assert bounded_odd_order(n, g, 32768*9) is None
    assert rectangle_relation(n, g, q, c, 12, 4) == (2, -3)
    exponent = chirp_return(n, g, q, c, 3)
    assert exponent is not None and pow(g, exponent, n) == 1
    split = ladder_split(n, a, lift*exponent)
    factor = split.equal_block
    assert sorted((factor, n//factor)) == [137438691329, 137957735459]
    blum_checks = 0
    for p, other in ((3, 7), (7, 11), (11, 19), (19, 23)):
        modulus = p*other
        grid = 1 << (modulus**2-1).bit_length()
        for base in range(1, modulus):
            if jacobi(base, modulus) == -1:
                divisor, sign = blum_chirp_reply(modulus, base, grid, 7, 2)
                assert divisor in (p, other) and sign is None
                blum_checks += 1
    # The inverse reduction chooses c for every odd subgroup at once.
    from math import sin, pi
    converse_checks = 0
    for modulus, factors in ((9, [(3, 2)]), (15, [(3, 1), (5, 1)]),
                             (33, [(3, 1), (11, 1)]), (49, [(7, 2)])):
        grid = 1 << (modulus**2-1).bit_length()
        c_good = curvature_from_factorization(factors)
        for base in range(1, modulus):
            if gcd(base, modulus) != 1:
                continue
            odd_base = pow(base, 1 << modulus.bit_length(), modulus)
            r = bounded_odd_order(modulus, odd_base, modulus)
            blocks, remainder = divmod(grid, r)
            real = 0.
            for y in range(grid):
                d = ((r*y+grid//2) % grid)-grid//2
                angle = pi*d/grid
                def kernel(length):
                    return length**2 if d == 0 else (sin(length*angle)/sin(angle))**2
                mass = ((r-remainder)*kernel(blocks) + remainder*kernel(blocks+1))/grid**2
                real += mass*exp(1j*tau*(c_good*y*y % grid)/grid).real
            assert real > 1/3
            converse_checks += 1
    fibres = 0
    for modulus, p, other in ((15,3,5), (35,5,7), (77,7,11), (221,13,17)):
        good_c = curvature_from_factorization(((p, 1), (other, 1)))
        grid = 1 << (modulus**2-1).bit_length()
        by_projection = {}
        for base in range(1, modulus):
            if gcd(base, modulus) == 1:
                g = pow(base, 1 << modulus.bit_length(), modulus)
                trial_factor = split_with_selector(modulus, base, grid, lambda n,g,q: good_c, 3)
                by_projection.setdefault(g, []).append(trial_factor in (p, other))
        assert all(2*sum(hits) >= len(hits) for hits in by_projection.values())
        fibres += len(by_projection)
    print(f"Verified {checked} rectangle searches and {gauss_checks} chirp identities.")
    print(f"Verified {blum_checks} Blum-semiprime splits and {converse_checks} converse cases.")
    print(f"Verified conditional split probability on all {fibres} projected-base fibres.")
    print(f"Tuned 75-bit example: |2Q-3c|={abs(2*q-3*c)}, return={exponent}, "
          f"factors={factor},{n//factor}")
