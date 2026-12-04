"""Factor using an additive approximation to a positive universal exponent.

Single input. Suppose [T-D,T+D] contains a positive multiple of lambda(n),
the Carmichael exponent, e.g. phi(n). For an integer tuple of units a,
let g denote that tuple with componentwise multiplication modulo n. A
baby-step/giant-step search finds an exponent E in this interval satisfying
g^E=1. If L=max(1,T-D), write E=L+i*s+h for 0<=h<s and s=ceil(sqrt(W)),
where W is the interval length. Compare g^h with g^(-L-is). Repeated
baby values are legal. The smallest associated h determines whether the
last incomplete block contains a solution. The search exhausts the range
when no solution exists. It never assumes the unknown shift is unique.

For each prime power ell^v exactly dividing lambda(n), at most 1/ell
of uniform units have order missing that full power: the kernel of
x -> x^(lambda(n)/ell) has index at least ell. For k independent units
the probability their tuple order misses any full prime power is at most
sum_{i>=2} i^(-k) <= 2^(-k)*(1+2/(k-1)) <= 2^(1-k) for k>=3.
Thus k=f+2 suffices for the recovered E to be a lambda(n)-multiple except
with probability 2^(-f-1). Every E is checked against the actual tuple.
Use the original factor tree with independent splitting randomness and
failure probability <=2^(-f-1) when E is good. Every returned prime and
the full product are verified. The time is soft-O(k b sqrt(D+1)) bit
operations plus polynomial costs in b,k,log(2+|T|+D), with b=bit_length(n)
and fast integer arithmetic; the sorted table stores O(k b sqrt(D+1))
residue bits plus indices. Rejection for uniform units takes polynomial
expected time. In particular polynomial additive error in b suffices. The
interval discrete-log method is classical; see Pollard's interval variant,
https://doi.org/10.1090/S0025-5718-1978-0491431-9 . Reduction from an
exact group exponent to factoring is standard (Shoup, Section 10.6,
https://shoup.net/ntb/ntb-b1.pdf).

All-input approximation oracle. An oracle that also accepts prime powers
and general composite moduli is stronger than a single additive hint.
Set m=n^k, k>=2. A known divisor of lambda(m) is

    s = n^(k-1) / gcd(2,n^(k-1)).

Indeed, for each odd p^v exactly dividing n, lambda(p^(kv)) is divisible
by p^(kv-1), which includes p^((k-1)v). For p=2 there is at most one
missing factor of two, since kv-2 >= (k-1)v-1. Combining these local
statements via lcm proves s|lambda(m). Also lambda(n)|lambda(m).
Hence, if an integer hint is within strictly less than s/2 of ANY positive
multiple of lambda(m), rounding to the nearest multiple of s reconstructs
that integer exactly. Its value can exceed m, and no bound on its unknown
multiplier is needed beyond the cost of reading the oracle output.

In particular suppose throughout the oracle domain its additive error is

    <= m * 2^(-(log_2 m)^(1/h))

for fixed positive integer h, about some positive lambda(m)-multiple.
With k=max(2,ceil((b+4)^h/(b-1))), (log_2 m)^(1/h)>=b+4, so the error
is <m/(4n)<=s/2. The queried modulus has O((b+4)^h) bits, polynomial
for fixed h. A single such oracle call plus polynomial classical work
factors n with bounded failure and no false answers. For an approximate
totient specifically, phi(n^k)=n^(k-1)phi(n), so division by n^(k-1)
and rounding even recovers phi(n). The result does not supply this oracle
or apply a semiprime-only accuracy promise to a padded prime power.
"""

from bisect import bisect_left
from math import gcd, isqrt
from random import SystemRandom

from conditional_factoring import _factor_tree


def interval_multiple(n, units, estimate, error):
    """Smallest positive exponent in the integer interval annihilating the tuple."""
    units = tuple(a % n for a in units) if n >= 2 else ()
    if n < 2 or not units or error < 0 or any(gcd(a, n) != 1 for a in units):
        raise ValueError("expected n >= 2, a nonempty unit tuple and a nonnegative error")
    low, high = max(1, estimate - error), estimate + error
    if low > high:
        return None
    width = high - low + 1
    size = 1 + isqrt(width - 1)
    value = (1,) * len(units)
    babies = []
    for h in range(size):
        babies.append((value, h))
        value = tuple(x * a % n for x, a in zip(value, units))
    babies.sort()
    step = tuple(pow(a, -size, n) for a in units)
    giant = tuple(pow(a, -low, n) for a in units)
    for start in range(low, high + 1, size):
        pos = bisect_left(babies, (giant, 0))
        if pos < size and babies[pos][0] == giant:
            exponent = start + babies[pos][1]
            if exponent <= high:
                if not all(pow(a, exponent, n) == 1 for a in units):
                    raise ArithmeticError("invalid interval collision")
                return exponent
        giant = tuple(x * a % n for x, a in zip(giant, step))
    return None


def factor_from_interval(n, estimate, error, failure_bits=8, rng=None):
    """Use one hint on n; return verified prime factors or None."""
    if n < 2 or error < 0 or failure_bits < 1:
        raise ValueError("expected n >= 2, nonnegative error, positive failure exponent")
    rng = SystemRandom() if rng is None else rng
    draws = 4 * (n.bit_length().bit_length() + failure_bits + 1)
    easy = _factor_tree(n, None, draws, rng)
    if easy is not None:
        return easy
    units = []
    while len(units) < failure_bits + 2:
        a = rng.randrange(1, n)
        if gcd(a, n) == 1:
            units.append(a)
    exponent = interval_multiple(n, units, estimate, error)
    return None if exponent is None else _factor_tree(n, exponent, draws, rng)


def padded_multiple(n, approximate_multiple, accuracy_root):
    """Round one oracle answer at n^k; guaranteed correct under the module promise."""
    if n < 2 or not isinstance(accuracy_root, int) or accuracy_root < 1:
        raise ValueError("expected n >= 2 and a fixed positive integer accuracy root")
    bits = n.bit_length()
    k = max(2, ((bits + 4) ** accuracy_root + bits - 2) // (bits - 1))
    scale = n ** (k - 1)
    spacing = scale // gcd(2, scale)
    estimate = approximate_multiple(n * scale)
    if not isinstance(estimate, int):
        raise ValueError("expected an integer approximation")
    return spacing * ((2 * estimate + spacing) // (2 * spacing))


def factor_from_padded_hint(n, approximate_multiple, accuracy_root, failure_bits=8, rng=None):
    """Use an all-input approximation callback at a single padded modulus."""
    if n < 2 or failure_bits < 1:
        raise ValueError("expected n >= 2 and a positive failure exponent")
    rng = SystemRandom() if rng is None else rng
    draws = 4 * (n.bit_length().bit_length() + failure_bits)
    easy = _factor_tree(n, None, draws, rng)
    if easy is not None:
        return easy
    exponent = padded_multiple(n, approximate_multiple, accuracy_root)
    return None if exponent < 1 else _factor_tree(n, exponent, draws, rng)


def check():
    from math import lcm, prod
    from random import Random

    cases = 0
    for n in range(2, 32):
        units = [a for a in range(1, n) if gcd(a, n) == 1]
        for a in units:
            pair = (a, units[(a + 1) % len(units)])
            for error in (0, 2, 5, 13):
                for estimate in (0, n // 2, n + 7, 3 * n):
                    expected = next((e for e in range(max(1, estimate-error), estimate+error+1)
                                     if all(pow(v, e, n) == 1 for v in pair)), None)
                    assert interval_multiple(n, pair, estimate, error) == expected
                    cases += 1

    rng = Random(260341)
    for factors in ((11, 23, 607), (2, 11, 11, 23), (5, 5, 5, 23, 23)):
        n = prod(factors)
        phi = n
        for p in set(factors):
            phi = phi // p * (p - 1)
        for displacement in (-17, 0, 17):
            assert factor_from_interval(n, phi + displacement, 17, 8, rng) == list(factors)
        calls = []

        def approximate(m):
            power, k = n, 1
            while power < m:
                power *= n
                k += 1
            assert power == m and k >= 2
            lam = 1
            for p in set(factors):
                degree = k * factors.count(p)
                local = (2 ** (degree-2) if p == 2 and degree >= 3
                         else p ** (degree-1) * (p-1))
                lam = lcm(lam, local)
            exact = 3 * lam
            if n % 2 == 0:
                assert exact % (n ** (k - 1)) != 0  # the factor of two matters
            noise = m >> (isqrt(m.bit_length()) + 2)
            assert noise > 0
            calls.append((m, exact))
            return exact - noise

        recovered = padded_multiple(n, approximate, 2)
        assert recovered == calls[-1][1]
        assert factor_from_padded_hint(n, approximate, 2, 8, rng) == list(factors)
        assert len(calls) == 2 and calls[0] == calls[1]
    print(f"Verified {cases} shifted intervals, signed errors, and padded noisy "
          "Carmichael multiples on odd, even and repeated-prime inputs.")


if __name__ == "__main__":
    check()
