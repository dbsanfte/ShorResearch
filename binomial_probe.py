"""Recover the least prime divisor from signed binomial-prefix equality bits.

For N>=2 let A(k)=(-1)^k binom(N-1,k), a single coefficient of the
compact polynomial (1-X)^(N-1). Pascal's identity also gives
A(k)-1=sum_{j=1}^k (-1)^j binom(N,j). The equality bit asks A(k)=1 mod N.

Let p0 be the least prime factor. For 0<=k<N and k<2p0,

  A(k) = 1 - sum_{p|N prime, p<=k} N/p       (mod N),
  N/gcd(N,A(k)-1) = prod_{p|N prime, p<=k} p.

Proof including prime powers. In the rational product A(k)=prod_{1<=j<=k}
(1-N/j), work locally at p^e exactly dividing N. Every j prime to p is a
unit modulo p^e, so its factor reduces to 1. If k>=p there is precisely one
p-divisible index, j=p, since k<2p0<=2p. Its factor is the integer 1-N/p.
Thus v_p(gcd(N,A(k)-1)) is e below p and e-1 from p onwards in the stated
range. The displayed sum has these same local residues since each N/q with
q!=p is zero modulo p^e. CRT proves the first formula and the valuations
prove the second. For every composite N, the equality bit is true up to
p0-1 and false on the whole interval [p0,2p0). Behavior at larger k is
irrelevant. The first failing dyadic K is in this interval. Binary search
on (K/2,K] returns p0 with O(log p0) equality bits, including on powers.
For primes every allowed k has equality. Recursion gives complete factoring.

Alternatively O(log N) nonadaptive EXACT modular coefficient probes suffice
to split every composite N. Include all dyadics K<N and integer roots
floor(N^(1/j)), 2<=j<=bit_length(N). The first failing dyadic's radical
in the second formula splits N unless N is squarefree and every prime
factor lies in [p0,K]. In that case N has at least two distinct primes;
j=omega(N) gives a geometric mean strictly below the largest and at least
p0, still <2p0. Its radical is a proper divisor.

For N=p*q with p<q<4p, just ONE preselected coefficient yields the larger
factor itself: set k=floor(sqrt(N)), so p<=k<min(q,2p). The CRT sum is
then 1-q. Thus (1-A(k)) mod N equals q as an ordinary integer, without
even a gcd. At N=15 the coefficient is -364, giving q=5. This also
specifies exactly what precision is needed by an approximate evaluator:
in the canonical interval A(k)=N+1-q, so an additive error E gives the
same additive error on q.

The default evaluator works directly modulo N, including beyond the
threshold range. It batches factorial blocks to find the small prime
components of the modulus and uses p-free factorials for the remaining
local coefficient work (see modular_binomial.py). In the searched interval
the equality bit agrees with gcd(k!,N)=1. The block-product work is still
exponential in the input bit length in the worst case; its fast-polynomial
bound is roughly sqrt(k) up to logarithmic factors. See Bostan, Gaudry and Schost,
https://doi.org/10.1137/S0097539704443793 .
"""

from math import gcd, isqrt, prod

from modular_binomial import binomial_mod


def signed_coefficient(n, k):
    """Compute A(k) with modular products and prime-power arithmetic."""
    if n < 2 or not 0 <= k < n:
        raise ValueError("expected n>=2 and 0<=k<n")
    value = binomial_mod(n-1, k, n)
    return (-value) % n if k % 2 else value


def balanced_split(n, coefficient=signed_coefficient):
    """Recover q from one residue for p<q<4p, verify any returned divisor."""
    if n < 2:
        raise ValueError("expected n>=2")
    divisor = (1-coefficient(n, isqrt(n))) % n
    return divisor if 1 < divisor < n and n % divisor == 0 else None


def least_factor(n, equals_one=None):
    """Return the least prime factor on composites, or None on primes.

    equals_one(n,k) supplies only the Boolean equality A(k)=1 mod n.
    """
    if n < 2:
        raise ValueError("expected n>=2")
    if equals_one is None:
        equals_one = lambda modulus, k: signed_coefficient(modulus, k) == 1
    lo, hi = 1, 2
    while hi < n and equals_one(n, hi):
        lo, hi = hi, 2*hi
    if hi >= n:
        return None
    while hi-lo > 1:
        mid = (lo+hi)//2
        if equals_one(n, mid):
            lo = mid
        else:
            hi = mid
    if n % hi:
        raise ValueError("inconsistent binomial equality responses")
    return hi


def _integer_root(n, degree):
    if degree == 2:
        return isqrt(n)
    lo, hi = 1, 1 << ((n.bit_length()+degree-1)//degree)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**degree <= n:
            lo = mid
        else:
            hi = mid
    return lo


def public_indices(n):
    """The entire exact-value probe list, chosen before accessing coefficients."""
    if n < 2:
        raise ValueError("expected n>=2")
    bits = n.bit_length()
    dyadics = {1 << j for j in range((n-1).bit_length())}
    roots = {_integer_root(n, j) for j in range(2, bits+1)}
    return tuple(sorted(dyadics | roots))


def nonadaptive_split(n, coefficient=signed_coefficient):
    """Return a proper factor from one of the preselected exact residues."""
    for k in public_indices(n):
        radical = n//gcd(n, coefficient(n, k)-1)
        if 1 < radical < n:
            return radical
    return None


if __name__ == "__main__":
    limit = 5000
    least = list(range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if least[p] == p:
            for n in range(p*p, limit+1, p):
                least[n] = min(least[n], p)

    n_composite = n_prime = formulas = power_cases = max_queries = 0
    for n in range(2, limit+1):
        trace = []
        def equals(modulus, k):
            trace.append(k)
            return signed_coefficient(modulus, k) == 1
        found = least_factor(n, equals)
        split = nonadaptive_split(n)
        if least[n] == n:
            assert found is None and split is None
            n_prime += 1
            continue
        p0 = least[n]
        assert found == p0 and 1 < split < n and n % split == 0
        assert max(trace) < 2*p0
        max_queries = max(max_queries, len(trace))
        primes, remaining = [], n
        while remaining > 1:
            p = least[remaining]
            primes.append(p)
            while remaining % p == 0:
                remaining //= p
        power_cases += len(primes) == 1
        n_composite += 1
        for k in range(2*p0):
            ps = [p for p in primes if p <= k]
            observed = signed_coefficient(n,k)
            assert observed == (1-sum(n//p for p in ps)) % n
            assert n//gcd(n, observed-1) == prod(ps)
            formulas += 1
    print(f"Verified {n_composite} composites ({power_cases} prime powers), "
          f"{n_prime} primes and {formulas} exact prefix formulas; "
          f"largest composite query count {max_queries}.")
