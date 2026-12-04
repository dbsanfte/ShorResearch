"""Recover ord_N(a) using only the s=1 sign, on related modular inputs.

The oracle sign_at_one(N,a,Q,L) gives the sign of D_L(1)-1 for the
half-wave law in sign_marginal.py. Choose Q=2**(bit_length(N)+1).
If d>3 is the odd part of ord_N(a), its first informative dyadic width
L is the first power of two greater than d. All earlier signs are zero.
At this width sign(D_L(1)-1)=sign(4d-3L), and there is no tie: 3L/4
is even. The odd parts 1 and 3 can be detected using modular powering.
Thus queries at this one position identify L and give the first interval
for d. Its lower and upper integer endpoints lo,hi satisfy lo>=5 and
hi/lo<=3/2. The following reduction extracts the remaining bits using
the same position on new inputs; it is not a method for evaluating that
oracle from N and a. The new moduli include a known square factor.

Let b=bit_length(N), H=2b+3, F=H!. To split the current interval at the
integer mid, take a dyadic W>=2**(4b+9)*H*F. Search integers k in the
open interval

       3W/(4mid+3) < k < 3W/(4mid+1).

This puts theta=3W/(4k) strictly between mid+1/4 and mid+3/4. For all
d in the bracket, W/2 < kd < W. Indeed with mid=floor((lo+hi)/2),
theta<(lo+hi)/2+3/4 and theta>(lo+hi)/2-1/4; the endpoint ratio and
lo>=5 imply (2/3)theta<lo and hi<(4/3)theta. The interval contains
more than 4N² and more than H*F integers: its real length is
6W/((4mid+1)(4mid+3)), and mid<N. Also k>N and has O(b log b) bits.

Skip k if gcd(k,2N)>1. Use CRT to form the unit A equal to a modulo N
and 1+k modulo k². The latter has exact order k for every positive k,
by (1+k)^j=1+jk mod k². Thus the odd part d' of ord_(Nk²)(A) is
lcm(k,d)=kd/gcd(k,d). It is >=k>3. Find its first informative width
by querying s=1. If gcd(k,d)=1, the width is W. Every other gcd is
odd and at least 3, so d'<W/3 and its first width is smaller than W.
This checks coprimality with the unknown d through the same oracle. At
an accepted width W, the sign distinguishes d>mid and d<=mid exactly.

In the default deterministic search, try the first H integers in the
interval congruent to 1 modulo F. They are odd and pairwise coprime:
a common prime would have to divide a nonzero index difference smaller
than H, hence F, contradicting their residue 1. There are fewer than H
distinct primes dividing 2Nd, so at least one candidate is accepted.
This yields an elementary polynomial-time reduction. A consecutive scan
with a smaller W=2**(4b+9) is also polynomial by Iwaniec's Jacobsthal
bound; see https://doi.org/10.1515/dema-1978-0121 and the strengthened
https://github.com/openai/math/blob/main/lean/docs/021.md.

Alternatively supply a random generator to sample multipliers. The
sampling interval contains at least two full-period lengths of
2Nd. Thus at least half the usual density phi(2Nd)/(2Nd) is coprime to
2Nd. This density is >=1/(1+log2(2Nd)): the i-th distinct prime factor
is >=i+1, so the Euler product is >=1/(1+number of distinct primes).
Each of O(b) binary-search steps then uses O(b) expected trials, each
with O(b log b) oracle calls and polynomial-bit arithmetic. This alternative
is Las Vegas relative to an exact oracle. Repeated squaring recovers the
2-part at the end. The oracle must work on the lifted moduli; a predictor
promised only for squarefree semiprimes or one fixed instance is weaker.

One scale-free bit suffices. The oracle mantissa_sign(N,a) gives only
sign(4d-3L) for its own first L. For d>3 this is simply the second most
significant bit of d, encoded as -1 or +1. It does not reveal L, take a width
argument, or answer questions at earlier scales. Normalize to the unknown
b-bit integer U=d*2**(b-bit_length(d)). It has the same sign as d, and
its odd part is d. The initial bit splits [2**(b-1)+1,2**b-1] at the
known boundary 3*2**(b-2), yielding the required endpoint ratio. For each
bisection midpoint mid of this U interval, use the previous construction
with H=4b+5. The multiplier interval again fits H candidates, now using
mid<2**b. Among the H pairwise coprime candidates, strictly more than
half are coprime to 2Nd. For every such k the oracle sign on the lifted
unit equals the desired sign of 4kU-3W: the true odd part kd differs
from kU only by an exact dyadic scaling. Discard candidates sharing a
factor with N and take a majority, allowing every other bad candidate
to vote incorrectly. This deterministically recovers U with O(b²) single
Boolean oracle calls and O(b log b)-bit moduli. Small d=1,3 are again
detected directly. Computing even this single mantissa bit for every
modular input and computing the full order are polynomial-time equivalent.

Generic comparison. Even with its first width L given, the s=1 sign has
an exponential generic-group query lower bound on a suitable input
distribution. Choose a fair bit and draw a uniform prime order from
(L/2,5L/8) or (7L/8,L) accordingly. Each class has Theta(L/log L)
possibilities by the prime number theorem, and their s=1 signs differ.
Supply a generator and the identity in an unknown-order cyclic group,
with independent opaque labels; permit multiplication and inversion of
issued handles. Until a nontrivial equality, the transcript is simulated
by formal integer exponents and fresh distinct labels, independently of
the prime class. After T operations, each difference has absolute size
<=2**(T+1) and there are O((T+2)**2) differences. Each nonzero difference
has O((T+1)/log L) candidate prime divisors. Coupling to the simulation
bounds prediction advantage by O((T+2)**3/L), including randomized
algorithms. The argument specializes the collision method from A. V.
Sutherland, Order Computations in Generic Groups, ch. 6 (2007),
https://math.mit.edu/~drew/sutherland-phd.pdf. Ordinary arithmetic on a
known residue representative supplies information outside this model.
The change of modulus in the positive reduction matters here. Choose
prime orders instead in (L/2,9L/16) or (11L/16,3L/4). Their s=1 signs
are all negative; their s=2 signs are respectively positive and negative.
Every nonidentity element of either prime-order group has its group's
order. Consequently an exact scale-free s=1 oracle on elements of that
one fixed group adds only an equality test with the identity; the same
Omega(L**(1/3)) lower bound still holds for its next recovery sign s=2.
"""

from math import factorial, gcd


def first_width(modulus, base, sign_at_one):
    """Find the first nonzero s=1 sign under the odd-order-part >3 promise."""
    grid = 1 << (modulus.bit_length()+1)
    width = 2
    while width <= grid:
        sign = sign_at_one(modulus, base, grid, width)
        if sign not in (-1, 0, 1):
            raise ValueError("expected an exact sign")
        if sign:
            return width, sign
        width *= 2
    raise ValueError("oracle supplied no informative sign")


def multiplier_candidates(first, last, count, stride, rng):
    if rng is None:
        aligned = first + (1-first) % stride
        if aligned+(count-1)*stride > last:
            raise ValueError("interval too short for a full set of coprime multipliers")
        yield from range(aligned, aligned+count*stride, stride)
        return
    while True:
        yield rng.randrange(first, last+1)


def small_odd_order(n, a):
    power = pow(a, 1 << n.bit_length(), n)
    if power == 1:
        return 1
    return 3 if pow(power, 3, n) == 1 else None


def restore_two_part(n, a, odd):
    power = pow(a, odd, n)
    result = odd
    while power != 1 and result < n:
        power = power*power % n
        result *= 2
    if power != 1 or result >= n:
        raise ValueError("oracle signs inconsistent with an element order")
    return result


def lifted_unit(n, a, k):
    square = k*k
    return n*square, a + n*((1+k-a)*pow(n, -1, square) % square)


def order_from_s1(n, a, sign_at_one, rng=None):
    """Compute the order from an exact position-one oracle for every modular input."""
    if n < 2 or gcd(a, n) != 1:
        raise ValueError("expected a unit modulo n >= 2")
    a %= n
    bits = n.bit_length()
    d = small_odd_order(n, a)
    if d is None:
        width, sign = first_width(n, a, sign_at_one)
        boundary = 3*width//4
        lo, hi = width//2+1, min(width-1, n-1)
        if sign < 0:
            hi = min(hi, boundary-1)
        else:
            lo = max(lo, boundary+1)
        count = 2*bits+3
        stride = factorial(count)
        target_width = 1 << (4*bits+9+(count*stride).bit_length())
        while lo < hi:
            mid = (lo+hi)//2
            first_k = 3*target_width//(4*mid+3) + 1
            last_k = (3*target_width-1)//(4*mid+1)
            for k in multiplier_candidates(first_k, last_k, count, stride, rng):
                if gcd(k, 2*n) != 1:
                    continue
                modulus, base = lifted_unit(n, a, k)
                lifted_width, sign = first_width(modulus, base, sign_at_one)
                if lifted_width == target_width:
                    if sign > 0:
                        lo = mid+1
                    else:
                        hi = mid
                    break
            else:
                raise ValueError("no accepted multiplier; oracle signs are inconsistent")
        d = lo
    return restore_two_part(n, a, d)


def order_from_mantissa_sign(n, a, mantissa_sign):
    """Recover the order with a single width-free first-scale bit per supplied unit."""
    if n < 2 or gcd(a, n) != 1:
        raise ValueError("expected a unit modulo n >= 2")
    a %= n
    small = small_odd_order(n, a)
    if small is not None:
        return restore_two_part(n, a, small)
    bits = n.bit_length()
    width = 1 << bits
    boundary = 3*width//4
    if mantissa_sign(n, a) > 0:
        lo, hi = boundary+1, width-1
    else:
        lo, hi = width//2+1, boundary-1
    count = 4*bits+5
    stride = factorial(count)
    target = 1 << (4*bits+9+(count*stride).bit_length())
    while lo < hi:
        mid = (lo+hi)//2
        first = 3*target//(4*mid+3) + 1
        last = (3*target-1)//(4*mid+1)
        positive = negative = 0
        for k in multiplier_candidates(first, last, count, stride, None):
            if gcd(k, n) != 1:
                continue
            modulus, base = lifted_unit(n, a, k)
            sign = mantissa_sign(modulus, base)
            if sign > 0:
                positive += 1
            elif sign < 0:
                negative += 1
            if max(positive, negative) > count//2:
                break
        if positive > count//2:
            lo = mid+1
        elif negative > count//2:
            hi = mid
        else:
            raise ValueError("oracle signs inconsistent with the coprime majority")
    odd = lo//(lo & -lo)
    return restore_two_part(n, a, odd)


def check():
    from math import isqrt, lcm
    from random import Random

    from sign_marginal import scaled_marginal
    from sparse_exponent_bounds import order

    rng = Random(2026)
    inputs = [(n, a) for n in range(2, 60) for a in range(1, n) if gcd(a, n) == 1]
    inputs += [(77, 2), (143, 2), (121, 2), (2773, 2)]
    total_calls = accepted = rejected = mantissa_calls = 0
    for n, a in inputs:
        r = order(a, n)  # Exhaustive reference on the small original modulus.
        odd = r//(r & -r)

        def known_order_oracle(modulus, base, grid, width):
            nonlocal total_calls, accepted, rejected
            total_calls += 1
            assert grid == 1 << (modulus.bit_length()+1)
            lifted_order = r
            if modulus != n:
                k = isqrt(modulus//n)
                assert modulus == n*k*k and base % n == a and base % (k*k) == 1+k
                lifted_order = lcm(r, k)
                assert pow(base, lifted_order, modulus) == 1
            lifted_odd = lifted_order//(lifted_order & -lifted_order)
            first = 1 << lifted_odd.bit_length()
            assert width <= first  # The real algorithm requests only these scales.
            sign = 0 if width < first else (1 if 4*lifted_odd > 3*width else -1)
            if modulus == n and n < 60:
                excess = scaled_marginal(n, a, grid, width, 1) - 1
                assert sign == (excess > 0) - (excess < 0)
            if modulus != n and width == first:
                if gcd(k, odd) == 1:
                    accepted += 1
                else:
                    rejected += 1
            return sign

        assert order_from_s1(n, a, known_order_oracle) == r
        assert order_from_s1(n, a, known_order_oracle, rng) == r

        def bit_only(modulus, base):
            nonlocal mantissa_calls
            mantissa_calls += 1
            local_odd = odd
            if modulus != n:
                k = isqrt(modulus//n)
                assert modulus == n*k*k and base % n == a and base % (k*k) == 1+k
                local_odd = lcm(odd, k)
            threshold = 3*(1 << local_odd.bit_length())
            return (4*local_odd > threshold) - (4*local_odd < threshold)

        assert order_from_mantissa_sign(n, a, bit_only) == r
    assert accepted > 0 and rejected > 0
    print(f"Both schedules recovered all {len(inputs)} reference orders using {total_calls} position-one signs.")
    print(f"Amplified moduli: {accepted} coprime multipliers accepted, {rejected} shared-factor multipliers rejected.")
    print(f"The width-free algorithm recovered the same orders with {mantissa_calls} Boolean queries.")


if __name__ == "__main__":
    check()
