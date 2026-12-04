"""Predicting the first marginal sign from the bits of an actual power residue.

Let N=pq be an odd product of distinct primes. Use the first informative
width L, odd order part d, unit g and period R from jacobi_marginal.py.
The queried position s is uniform on [0,L), L<=2R, and the target sigma
is the centered triangle sign. Write e(x)=exp(2 pi i x), z_s=g**s mod N.

For a fixed readout F on Z/N, use normalized additive Fourier coefficients
Fhat(u)=N^-1 sum_z F(z)e(-uz/N). Put B(u)=phi(t)sqrt(N/t), t=gcd(u,N).
With C(L,R)=2(1+log L)(5+2 log(2R)), we have

  |E_s sigma(s) F(z_s)| <= C(L,R)/L * sum_{u!=0} |Fhat(u)| B(u).

The constant mode drops because sigma has mean zero. B(u)=sqrt(N) on
units, (p-1)sqrt(q) on nonzero multiples of p, and (q-1)sqrt(p) on
nonzero multiples of q. The worst is O(N**(3/4)) for balanced p,q.

Proof. On the cyclic subgroup K=<g> of F_p^* x F_q^*, the exponent twist
g**s -> e(hs/R) is a group character. Average all its extensions to the
full product: this extends the character by zero outside K. A complete
frequency sum of e(u g**s/N) is consequently an average of products of
local Gauss sums. In the p field the local additive frequency is u/q
mod p, with q inverted there. If nonzero, the local sum has magnitude
sqrt(p) for nonprincipal multiplicative twist and 1 for principal twist.
If zero, it is 0 or p-1, respectively. The q calculation is identical.
This gives B(u) for every exponent twist. See Theorem 2.2 in K. Conrad,
https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf.
Off-grid interval completion and the L1 bound for the Fourier coefficients
of sigma in jacobi_marginal.py give the factor C(L,R), uniformly in an
additional real-frequency twist e(alpha s).

Joint readouts. More generally suppose F(s,z) is a sum of terms
w e(alpha s+uz/N) of total absolute weight W. Real alpha are allowed.
Subtract the uniform-residue baseline E_{z mod N} F(s,z) at each s. The
u=0 terms then cancel, and the same proof bounds the absolute signed
correlation of the difference by (C/L) sum_{terms u!=0}|w|B(u).
Thus an input-dependent choice of representation and frequencies is fine
when fixed for all s. A baseline that varies with s may predict the sign
on its own; the theorem controls only what observing z_s adds to it.

Bit readouts. An individual bit of the representative 0<=z<N, encoded as
a sign, is a square wave on a dyadic period T<=2**b, b=bit_length(N).
Constant higher bits have zero correlation. Its normalized Fourier L1 on
Z/T is <=2(1+log T) by total variation 4 and summation by parts. For every
harmonic e(hz/T), its normalized coefficients on Z/N are geometric sums
and their L1 is <=5+2 log(2N) by the same equally-spaced kernel estimate
as interval completion. Hence one bit has Fourier L1 O(log**2 N).
The affine transformation z -> A z+c mod N with A a unit permutes the
coefficients up to phases, preserving each gcd class of frequencies.
Replacing c by c+beta*s for integer beta creates only exponent twists.
The baseline for a bit of this affine residue is constant, so its raw
correlation is negligible on the typical inputs described below.

For k fixed bit features of arbitrary unit affine transforms of z,
any common Boolean function of these signs has Fourier L1 bounded by
2**(k/2) (C0*(1+log N)**2)**k for an absolute C0: use the Boolean
Walsh expansion, Parseval, and convolution of normalized coefficients
for products. This also bounds joint Fourier weight for different drifts
beta_i on the features, subject to subtracting their joint baseline.
For a single common drifted coordinate, the baseline remains constant.
With balanced uniform distinct primes and a uniform unit, L>=N**(1-eps)
with probability 1-o(1) for every fixed eps>0 (jacobi_marginal.py).
Consequently the correlation above the baseline tends to zero for
k <= (1/8-eta)*b/log2(b) for any fixed 0<eta<1/8. One bit has absolute
correlation <=N**(-1/4+eps) on that same high-probability scale.

Bounded variation. For |F|<=1 on Z/n let V=sum_z |F(z+1)-F(z)|. Its
Fourier L1 outside frequency 0 is O(sqrt(V) log(2n)). Indeed, on a
dyadic octave H<=min(u,n-u)<2H choose j=max(1,floor(n/(4H))). Then
1/8<=j min(u,n-u)/n<=1/2, so |1-e(uj/n)|>=2 sin(pi/8). Parseval and
telescoping give, for this octave,

  sum |Fhat(u)|**2 <= O(1) E_z |F(z+j)-F(z)|**2 <= O(jV/n)=O(V/H).

Here |F(z+j)-F(z)|<=2, and its sum over z is at most jV. Cauchy-Schwarz
on O(H) frequencies gives O(sqrt(V)) per octave. The same proof works
for bounded complex-valued tables and non-dyadic n.

For singular frequencies compress to Fbar(x)=p^-1 sum_{j<p} F(x+jq),
0<=x<q. Then Fbarhat(v)=Fhat(pv) with exactly these normalizations.
Its cyclic variation is at most V/p: at the wrap x=q-1 to 0, permute
the j summands so that each original increment still has length one.
Thus the weighted sum over nonzero multiples of p costs at most
O((p-1)sqrt(q) sqrt(V/p) log(2q)), and similarly for multiples of q.
The unit modes cost O(sqrt(NV) log(2N)) by the original octave bound.
Taking these together yields the stronger signed-correlation estimate

  |E_s sigma(s) F(z_s)| <= O(sqrt(NV) log(2N) C(L,R)/L).

This controls every bounded table constant on at most M arbitrary
intervals, where V<=2M, uniformly over their N,a-dependent boundaries.
In particular any function of the top k of b bits has M<=2**k intervals,
truncated at N. For every fixed eta>0 and k<=(1-eta)b its correlation
tends to zero on the typical balanced input family: choose the order
epsilon below eta/2. A common unit affine transform, including a common
additive drift, preserves the weighted Fourier estimate. The same bound
holds for the k least significant bits: with M=2**k, take the canonical
t=M^-1 z mod N. Then z=Mt-N floor(Mt/N) and hence z mod M is determined
by floor(Mt/N), which cuts t into at most M intervals. Multiplying by
the unit M^-1 preserves the weighted spectral bound. This also covers
any contiguous k-bit window: at least half the b-k unused bits lie on
one end, so the window is a function of at most (b+k)/2 bits from the
other end. All claims concern uniform s; there is no bound on an
independent computation from s outside the stated form.
"""

from cmath import exp
from fractions import Fraction
from math import gcd, lcm, log, pi, prod, sin, sqrt, tau

from jacobi_marginal import triangle_sign
from sparse_exponent_bounds import order


def additive_coefficients(values):
    modulus = len(values)
    return [sum(value * exp(-1j*tau*u*z/modulus) for z, value in enumerate(values)) / modulus
            for u in range(modulus)]


def gauss_bound(primes, frequency):
    return prod((p-1 if frequency % p == 0 else sqrt(p)) for p in primes)


def bit_sign(value, bit):
    return -1 if (value >> bit) & 1 else 1


def bit_majorities(n, base, odd_order, affine, drift, constant):
    """Exact signed correlations with all bits on the entire first-scale grid."""
    if gcd(affine, n) != 1 or gcd(base, n) != 1:
        raise ValueError("expected unit affine multiplier and base")
    width = 1 << odd_order.bit_length()
    totals = [0] * n.bit_length()
    power = 1
    for s in range(width):
        z = (affine * power + drift * s + constant) % n
        target = triangle_sign(odd_order, width, s)
        for bit in range(len(totals)):
            totals[bit] += target * bit_sign(z, bit)
        power = power * base % n
    return tuple(Fraction(total, width) for total in totals)


def best_top_bit_correlation(n, base, odd_order, bits):
    """Optimize the readout table on this example, by taking each bucket's majority sign."""
    if not 0 <= bits <= n.bit_length():
        raise ValueError("invalid number of top bits")
    width = 1 << odd_order.bit_length()
    shift = n.bit_length() - bits
    buckets = [0] * (1 << bits)
    power = 1
    for s in range(width):
        buckets[power >> shift] += triangle_sign(odd_order, width, s)
        power = power * base % n
    return Fraction(sum(map(abs, buckets)), width)


def check():
    completed = 0
    for p, q, g in ((3, 5, 2), (5, 7, 2), (7, 11, 2)):
        n = p*q
        period = lcm(order(g, p), order(g, q))
        d = period // (period & -period)
        width = 1 << d.bit_length()
        signs = [triangle_sign(d, width, s) for s in range(width)]
        powers = [pow(g, s, n) for s in range(2*period)]
        for u in range(n):
            kernel = [exp(1j*tau*u*z/n) for z in powers[:period]]
            coefficients = additive_coefficients(kernel)
            assert max(map(abs, coefficients))*period <= gauss_bound((p, q), u) + 1e-8
            completed += period

        for bit in range(n.bit_length()):
            feature = [bit_sign(z, bit) for z in range(n)]
            weights = additive_coefficients(feature)
            period_bit = 1 << (bit+1)
            assert sum(map(abs, weights)) <= 2*(1+log(period_bit))*(5+2*log(2*n))
            # Directly reconstruct each drifted bit from the joint characters.
            transformed = [(2*powers[s]+3*s+5) % n for s in range(width)]
            baseline = Fraction(sum(feature), n)
            direct = sum(sgn*(feature[z]-baseline) for sgn, z in zip(signs, transformed)) / width
            by_modes = sum(weight * sum(sgn*exp(1j*tau*u*z/n) for sgn, z in zip(signs, transformed))
                           for u, weight in enumerate(weights) if u) / width
            assert abs(by_modes-direct) < 1e-9

        for bits in range(1, n.bit_length()+1):
            blocks = 1 << bits
            table = [bit_sign(i*i+3*i+2, 2) for i in range(blocks)]
            block_width = (1 << n.bit_length()) // blocks
            values = [table[z//block_width] for z in range(n)]
            for z in range(n):
                rotated = z * pow(blocks, -1, n) % n
                assert z % blocks == -n * ((blocks*rotated)//n) % blocks
            weights = additive_coefficients(values)
            variation = sum(abs(v-values[i-1]) for i, v in enumerate(values))
            h = 1
            while h <= n//2:
                step = max(1, n//(4*h))
                octave = [u for u in range(n) if h <= min(u, n-u) < 2*h]
                energy = sum(abs(weights[u])**2 for u in octave)
                assert energy <= 2*step*variation/(n*(2*sin(pi/8))**2) + 1e-9
                h *= 2
            for bad_prime, other in ((p, q), (q, p)):
                compressed = [sum(values[x::other])/bad_prime for x in range(other)]
                small_variation = sum(abs(v-compressed[i-1]) for i, v in enumerate(compressed))
                assert small_variation <= variation/bad_prime + 1e-9
                for v, entry in enumerate(additive_coefficients(compressed)):
                    assert abs(entry-weights[bad_prime*v]) < 1e-9

    for p, q, g in ((47, 59, 2), (107, 167, 4)):
        n = p*q
        period = lcm(order(g, p), order(g, q))
        d = period // (period & -period)
        raw = bit_majorities(n, g, d, 1, 0, 0)
        drifted = bit_majorities(n, g, d, 2, 3, 5)
        print(f"N={n}, d={d}, L={1 << d.bit_length()}: maximum absolute bit correlation "
              f"{max(map(abs, raw))}; with unit multiplier and drift {max(map(abs, drifted))}.")
        bits = n.bit_length()//2
        best = best_top_bit_correlation(n, g, d, bits)
        print(f"Maximum correlation of any readout of the top {bits} bits: {best}.")
    print(f"Verified {completed} complete coefficients and the drifted-bit reconstruction.")


if __name__ == "__main__":
    check()
