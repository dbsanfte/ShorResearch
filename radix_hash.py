"""Nonadaptive global residues of the same Shor bin, decoded by visible carries.

Let x0=(uY+v) mod Q on the power-of-two grid. For odd radices t_i,
predetermine affine states x_i=(prod_{j<i} t_j)^(-1) x0 mod Q. Read
z_i=x_i mod t_i. Then t_i x_(i+1)=x_i+Q*w_i for a unique 0<=w_i<t_i.
The visible digit determines w_i=−z_i/Q mod t_i. Summing after multiplying
by the preceding radix products gives x0 mod prod_i t_i. The inverse
mapping between the z_i and this residue is a bijection (invert the unit
−Q, unpack mixed radix, then undo each digit permutation). Once the product
reaches Q the full original Y follows deterministically from the hashes.
This is a reduction from sampling the JOINT hash record to Fourier sampling,
using the same draw of Y throughout. It supplies no general source for Y.

Each coordinate still has the original random affine marginal when u,v are
uniform (u odd). For any distinct x,y, let M=Q/gcd(Q,x−y). The difference
after multiplication, before the shift, is Q/M times a uniform odd j<M.
Adding v makes the integer difference (Q/M)*j or (Q/M)*(j−M) with
probabilities 1−j/M and j/M. Since t is odd, reducing the results mod t
gives a collision probability (4/M) sum_{1<=l<M/t, l odd}(1−lt/M).
There are K odd l in that interval. Their sum is K², so the probability
is [1−(1−2Kt/M)^2]/t <= 1/t. By the prefix bijection the same bound
holds for a whole joint prefix with t replaced by the radix product T.
Thus if the Shor order is r<=Q, the expected TV distance of the prefix
from uniform digits, with the initial public scramble, is at most
0.5 sqrt((T−1)(1/r+r/(4Q²))). Indeed the maximum Shor bin mass is at
zero, at most 1/r+r/(4Q²) by counting equal work-label pairs. Applying
Cauchy-Schwarz to the average collision probability gives the TV bound.

For any prescribed u,v, sample_prefix gives an approximate JOINT readout
from modular powers alone when T is affordable. Its time is polynomial in
T, log Q, log N and 1/delta. The event x0=c mod T is a single progression
c+Tj, 0<=j<L. Changing Fourier variable h=dT and setting B=(c−v)/T mod Q,
its mass is sum_h C(du) Re D_[B,B+L)(h)/Q, since C is real. Sample dyadic
frequency shells uniformly, then h uniformly in a shell. With S shells the
shell count times S/Q times the Dirichlet kernel has magnitude <=S (the
zero shell contributes at most S, all other cases follow by the geometric
series bound). _Grid.weight computes this importance weight within 1/V.
Each bucket has mean absolute error <=1/V+(S+1)/sqrt(M) at sample size M.
Clipping and normalizing a vector costs at most its original total absolute
error in TV, even when all entries clip to zero. For small Q we sum over
frequencies instead, accumulating at most Q/V absolute error per bucket.
The resulting residue maps bijectively to its entire transcript, so errors
do not accumulate with the number of digits. For fixed t and T polynomial
in the input length, the number of ternary digits can grow logarithmically.

RadixHash.lean checks the one-step and mixed-radix reconstruction identities.
"""

from fractions import Fraction
from math import gcd, prod


def affine_reads(q, u, v, radices):
    """Specify the complete list of affine queries before seeing any answers."""
    if q < 2 or q & (q-1) or gcd(u, q) != 1:
        raise ValueError("expected a dyadic grid >=2 and a unit multiplier")
    result = []
    for t in radices:
        if t < 3 or t % 2 == 0:
            raise ValueError("expected odd integer radices >=3")
        result.append((u % q, v % q, t))
        inv = pow(t, -1, q)
        u, v = (inv*u) % q, (inv*v) % q
    return result


def decode_residue(q, radices, readings):
    """Recover (uY+v mod Q) mod T for T the product of the supplied radices."""
    if q < 2 or q & (q-1):
        raise ValueError("expected a dyadic grid >=2")
    place, weighted = 1, 0
    for t, z in zip(radices, readings, strict=True):
        if t < 3 or t % 2 == 0 or not 0 <= z < t:
            raise ValueError("invalid radix or reading")
        weight = (-z * pow(q, -1, t)) % t
        weighted += place * weight
        place *= t
    return (-q*weighted) % place


def affine_collision(q, t, difference):
    """Exact probability of a collision over a random odd multiplier and shift."""
    if q < 2 or q & (q-1) or t < 1 or t % 2 == 0:
        raise ValueError("expected a dyadic grid >=2 and odd modulus")
    if difference % q == 0:
        return Fraction(1)
    m = q//gcd(q, difference)
    count = ((m-1)//t+1)//2
    return Fraction(4*count*(m-t*count), m*m)


def _prefix_weights(n, a, q, u, v, total_radix, precision_bits, rng):
    from interval_fourier_search import _Grid, _shells
    from scattered_fourier import characteristic

    # For total_radix>q the final buckets past q are empty.
    buckets = min(q, total_radix)
    inv = pow(total_radix, -1, q)
    intervals = []
    for c in range(buckets):
        lo = ((c-v)*inv) % q
        intervals.append((lo, lo + 1+(q-1-c)//total_radix))
    shells = _shells(q)
    count = len(shells)
    samples = ((4*(count+1)*buckets) << precision_bits)**2
    dense = q <= samples
    scale = (4*buckets*(q if dense else 1)) << precision_bits
    grid = _Grid(q, scale, count)
    weights = [0]*buckets

    def accumulate(h, factor):
        # All characteristics are exact multiples of 1/Q.
        strength = int(q*characteristic(n, a, q, u*inv*h))
        if strength:
            for c, (lo, hi) in enumerate(intervals):
                weights[c] += strength*grid.weight(lo, hi, h, factor)

    if dense:
        for h in range(q):
            accumulate(h, 1)
    else:
        for _ in range(samples):
            lo, hi, size = rng.choice(shells)
            position = rng.randrange(size)
            side = hi-lo+1
            h = lo+position if position < side else q-(lo+position-side)
            accumulate(h, count*size)
    return [max(0, w) for w in weights]


def sample_prefix(n, a, q, u, v, radices, precision_bits=4, rng=None):
    """Joint global readout with TV error <=2^-precision_bits, without an order."""
    from random import SystemRandom

    if n < 2 or gcd(a, n) != 1 or precision_bits < 1:
        raise ValueError("expected a unit base and positive precision")
    radices = tuple(radices)
    affine_reads(q, u, v, radices)
    if not radices:
        return ()
    if rng is None:
        rng = SystemRandom()
    radix = prod(radices)
    weights = _prefix_weights(n, a, q, u, v, radix, precision_bits, rng)
    mass = sum(weights)
    if mass:
        draw = rng.randrange(mass)
        for residue, weight in enumerate(weights):
            draw -= weight
            if draw < 0:
                break
    else:
        residue = rng.randrange(len(weights))
    packed = (-residue*pow(q, -1, radix)) % radix
    digits = []
    for t in radices:
        digits.append((-q*(packed % t)) % t)
        packed //= t
    return tuple(digits)


if __name__ == "__main__":
    from cmath import exp
    from math import tau
    from random import Random
    from robust_fourier import convergent_denominators

    prefixes = 0
    for q in (4, 8, 16, 32, 64):
        for u, v in ((1, 0), (3, 1), (5, 7)):
            for radices in ((3, 3, 3, 3), (3, 5, 7), (9, 9, 5)):
                queries = affine_reads(q, u, v, radices)
                for y in range(q):
                    x = (u*y+v) % q
                    z = [((a*y+b) % q) % t for a, b, t in queries]
                    for k in range(len(z)+1):
                        assert decode_residue(q, radices[:k], z[:k]) == x % prod(radices[:k])
                        prefixes += 1
    for q in (2, 4, 8, 16, 32):
        for t in range(1, q+1, 2):
            for delta in range(1, q):
                hits = sum((u*delta+v) % q % t == v % t
                           for u in range(1, q, 2) for v in range(q))
                assert affine_collision(q,t,delta) == Fraction(2*hits, q*q) <= Fraction(1,t)
    # Actual Shor bin from s/r=1/4 for base 2 modulo 15. The bin is a
    # supplied ideal measurement, and postprocessing uses only its four reads.
    q, y, u, v, radices = 64, 16, 5, 7, (3,)*4
    z = [((a*y+b) % q) % t for a,b,t in affine_reads(q,u,v,radices)]
    recovered = pow(u, -1, q)*(decode_residue(q,radices,z)-v) % q
    r = next(d for d in convergent_denominators(recovered, q, 15) if pow(2,d,15)==1)
    factors = sorted((gcd(2**(r//2)-1, 15), gcd(2**(r//2)+1, 15)))
    assert recovered == y and factors == [3,5]
    # Compare the complete dense Fourier calculation with the definition
    # of Shor's bin probabilities, including an order not dividing Q.
    for n, a in ((15,2), (21,4)):
        q,u,v,total = 32,5,7,9
        target = [0.0]*total
        for y in range(q):
            waves = {}
            for x in range(q):
                label = pow(a, x, n)
                waves[label] = waves.get(label, 0) + exp(-1j*tau*x*y/q)
            target[((u*y+v) % q) % total] += sum(abs(z)**2 for z in waves.values())/q**2
        weights = _prefix_weights(n,a,q,u,v,total,12,Random(1))
        assert sum(abs(w/sum(weights)-p) for w,p in zip(weights,target))/2 < 2**-12
        assert len(sample_prefix(n,a,q,u,v,(3,3),rng=Random(3))) == 2
    print(f"Verified {prefixes} prefixes. Readings {z} recover bin {recovered} and factors {factors}.")
