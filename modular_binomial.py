"""Binary-input binomial residues over an arbitrary, initially unfactored modulus.

Let u=min(k,n-k). Discover exactly the primes <=u dividing the modulus
by batch gcd on consecutive integer products. In the first unsuccessful
coprimality block, the first integer sharing a factor is itself the least
remaining prime factor. Remove its entire power and repeat. A surviving
cofactor with no primes <=u needs just one modular inverse of the factorial.
No factoring oracle is used. Block formation/evaluation is the classical
Pollard-Strassen method, see Bostan, Gaudry and Schost:
https://doi.org/10.1137/S0097539704443793 .

To see the improvement specific to (-1)^k binom(N-1,k), write M=p^e|N.
For any k<N, the rational product of (1-N/i) over p-free i is integral
at p and is 1 modulo M. The product of the remaining factors is the
ordinary integer (-1)^j binom(N/p-1,j), j=floor(k/p). Consequently

    (-1)^k binom(N-1,k) = (-1)^j binom(N/p-1,j) (mod p^e)

at every index, including those well beyond the first prime divisor. The
cofactored binomial is an integer even if a single factor has negative
p-adic valuation, so removing the unit product does not lose precision.
Factorial products after this reduction have short side <=u/p if applied
after binomial symmetry. For that short side smaller than p the denominator
is invertible. For larger indices we use p-free factorials, batching the
p-1 units in a complete block via polynomial interpolation and doubling.

With fast polynomial multiplication, costs below suppress logarithmic
factors and factors polynomial in the bit lengths of n and the modulus.
For a general coefficient the bound is O~(sqrt(u+1)) at every modulus
without advice. For the signed coefficient with modulus N and n=N-1,
the portion AFTER small-prime discovery costs only O~(1+u^(1/4)) across
the prime-power components: min(sqrt(p),sqrt(u/p)) <= u^(1/4). The
discovery phase costs O~(1+sqrt(min(u,sqrt(N)))). In the balanced case
u~sqrt(N) that cost remains of order N^(1/4). The pure-Python backend
uses Python's actual integer multiplication; see block_factorial.py.
"""

from math import gcd, isqrt

from block_factorial import block_products


def _width(length):
    return 1 + isqrt(max(0, length-1))


def _product(start, length, modulus):
    result = 1
    for piece in block_products(start, length, _width(length), modulus):
        result = result*piece % modulus
    return result


def _least_in_prefix(modulus, limit):
    """Return the first nonunit in [2,limit], with geometric stages."""
    first = 2
    while first <= limit:
        length = min(first, limit-first+1)
        width = _width(length)
        blocks = block_products(first-1, length, width, modulus)
        for pos, block in enumerate(blocks):
            if gcd(block, modulus) > 1:
                start = first+pos*width
                for value in range(start, min(start+width, first+length)):
                    if modulus % value == 0:
                        return value
                raise ArithmeticError("earliest nonunit block contained no least prime divisor")
        first += length
    return None


def _small_components(modulus, limit):
    """Yield (p,e,p^e), then (0,0,R) if a nontrivial unit-denominator part remains."""
    while modulus > 1:
        cap = min(limit, isqrt(modulus))
        if cap > max(256, modulus.bit_length()**2):
            from conditional_factoring import is_prime, perfect_power
            if is_prime(modulus):
                if modulus <= limit:
                    yield modulus, 1, modulus
                else:
                    yield 0, 0, modulus
                return
            prime_power = perfect_power(modulus)
            if prime_power is not None:
                root, multiplicity = prime_power
                for p, e, component in _small_components(root, limit):
                    yield p, e*multiplicity, component**multiplicity
                return
        prime = _least_in_prefix(modulus, cap)
        if prime is None:
            if modulus <= limit:  # the square-root search proved primality
                yield modulus, 1, modulus
            else:
                yield 0, 0, modulus
            return
        power = 1
        exponent = 0
        while modulus % prime == 0:
            modulus //= prime
            power *= prime
            exponent += 1
        yield prime, exponent, power


def _unit_denominator(n, k, modulus):
    if (n+1) % modulus == 0:
        return (-1 if k%2 else 1) % modulus
    numerator = _product(n-k, k, modulus)
    denominator = _product(0, k, modulus)
    return numerator * pow(denominator, -1, modulus) % modulus


def _local(n, k, prime, exponent, modulus):
    from prime_power_unit_factorials import PrimePowerFactorials

    negative = False
    while k and (n+1) % modulus == 0:
        j = k//prime
        negative ^= bool((k-j)%2)
        n = (n+1)//prime - 1
        k = min(j, n-j)
    if k == 0:
        value = 1
    elif k < prime:
        value = _unit_denominator(n,k,modulus)
    else:
        value = PrimePowerFactorials(prime,exponent).binomial(n,k)
    return (-value if negative else value) % modulus


def binomial_mod(n, k, modulus):
    """Return binom(n,k) mod modulus exactly, without its prime factorization."""
    if not 0 <= k <= n or modulus < 1:
        raise ValueError("expected 0<=k<=n and a positive modulus")
    if modulus == 1:
        return 0
    k = min(k,n-k)
    if not k:
        return 1
    result, period = 0, 1
    for prime, exponent, component in _small_components(modulus,k):
        if prime:
            value = _local(n,k,prime,exponent,component)
        else:
            value = _unit_denominator(n,k,component)
        shift = (value-result) * pow(period,-1,component) % component
        result += period*shift
        period *= component
    return result


if __name__ == "__main__":
    from math import comb
    from random import Random

    count = 0
    for n in range(1, 60):
        for modulus in (1, 2, 4, 8, 9, 27, 80, 225, 257, n+1):
            for k in range(n+1):
                assert binomial_mod(n,k,modulus) == comb(n,k) % modulus
                count += 1
    rng = Random(173)
    for _ in range(1000):
        n = rng.randrange(2,10000)
        k = rng.randrange(n+1)
        modulus = rng.randrange(2,20000)
        assert binomial_mod(n,k,modulus) == comb(n,k) % modulus
        count += 1
    for n,k,modulus in ((2**1024+41,513,2**20*3**15*67),
                         (10**200+12,177,2**13*7**12*79**2)):
        assert binomial_mod(n,k,modulus) == comb(n,k) % modulus
        count += 1
    print(f"Checked {count} modular coefficients against exact integer binomials.")
