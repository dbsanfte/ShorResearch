"""Deterministic cyclic readout near the first central-binomial nonunit.

Let N=pq for distinct odd primes, n=2k and p<=n<min(2p,q). Suppose that
n-p<=H. Write h=n-p. In characteristic p, (1+X)^n=(1+X)^h(1+X^p), so
its support lies in the PUBLIC intervals [0,H] and [n-H,n]. Clamp H to
k-1 (which still bounds h). For odd m=2H+3 at least one residue r mod m
misses both intervals. The polynomial for that residue,

    H_r(z)=sum_j binom(n,r+jm) z^j,

is identically zero mod p. Mod q it is nonzero since r<=n<q. A uniform
twist z therefore makes gcd(N,H_r(z))=p with probability >=1-1/m,
as the degree is <=n/m. A fixed unit twist z=1 by itself can fail.

The deterministic version evaluates modulo (X^m-1)^m. It retains each
H_r(z) modulo (z-1)^m. If q|m, gcd(m,N) already gives a divisor.
Otherwise, over an algebraic closure of F_q, write ζ for a primitive
m-th root. Then m*t^r H_r(t^m)=sum_l ζ^(-lr)(1+ζ^l*t)^n. The matrix
of ordinary derivatives of orders j=0,...,m-1 of these summands' base
functions at t=1 has entries

    n(n-1)...(n-j+1) (1+ζ^l)^n [ζ^l/(1+ζ^l)]^j.

The row and column factors are units (m<=n+1<=q and m is odd). The
remaining Vandermonde matrix is invertible. Consequently the weighted
sum cannot vanish to order m there. Since t->t^m is unramified at 1,
H_r is nonzero mod (z-1)^m over F_q. The gcd with N of all coefficients
in this residue class in the one modular remainder gives a proper factor.
The computation costs polynomial time in H and log N. An ordinary gcd
search in the short interval is also available under this promise.

For *any* exponent n and p coprime to m, write n=sum_i d_i*p^i in base
p. Lucas's theorem gives the support of the twisted coefficient vector
as the sum of the sets {0,p^i,...,d_i*p^i} in Z/m. Adding {0,p^i} to
a nonempty proper subset increases its size by at least one because p^i
generates Z/m. Thus at least min(m,1+sum_i d_i) residues have NONZERO
polynomials H_r(z) over F_p. No structurally missing residue can exist
when the digit sum is >=m-1. In the first crossing n=p+h this requires
m>=h+3 for a hole, within a factor of two of the sufficient width. For
n=N=pq with p<q<2p and m<=min(p,q-p+2) coprime to N, there is no hole
on either side. This concerns structural zeros before specializing z.
"""

from math import comb, gcd

from interval_projection import _monic_remainder, _multiply


def _power_remainder(exponent, divisor, modulus):
    result, base = [1], [1, 1]
    while exponent:
        if exponent % 2:
            result = _monic_remainder(_multiply(result, base, modulus), divisor, modulus)
        exponent //= 2
        if exponent:
            base = _monic_remainder(_multiply(base, base, modulus), divisor, modulus)
    return result


def threshold_split(modulus, k, max_gap):
    """Return a verified proper divisor via unit-twist jets, or None outside the promise."""
    if not all(isinstance(v, int) for v in (modulus, k, max_gap)):
        raise TypeError("expected integers")
    if modulus < 3 or modulus % 2 == 0 or k < 1 or max_gap < 0:
        raise ValueError("expected an odd modulus at least 3, positive k and nonnegative gap")
    n = 2*k
    gap = min(max_gap, k-1)
    m = 2*gap+3
    factor = gcd(m, modulus)
    if 1 < factor < modulus:
        return factor
    occupied = set(range(gap+1)) | {(n-i) % m for i in range(gap+1)}
    residue = next(r for r in range(m) if r not in occupied)
    # In the basis X^r z^j with z=X^m the relation is exactly (z-1)^m.
    divisor = [0]*(m*m+1)
    for j in range(m+1):
        divisor[m*j] = (-1)**(m-j)*comb(m,j) % modulus
    value = _power_remainder(n, divisor, modulus)
    factor = gcd(modulus, *value[residue::m])
    return factor if 1 < factor < modulus else None


def check():
    assert (comb(12,3)+comb(12,8)) % 143 == 0 and gcd(comb(12,8),143) == 11
    assert threshold_split(143, 6, 1) == 11
    splits = 0
    primes = (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    for p in primes:
        for q in primes:
            for h in (1, 3, 5):
                n = p+h
                if n >= min(2*p,q):
                    continue
                for bound in (h, h+1):
                    result = threshold_split(p*q, n//2, bound)
                    assert result in (p,q)
                    splits += 1
    supports = 0
    for p in (3, 5, 7):
        for n in range(50):
            v, digit_sum = n, 0
            while v:
                v, digit = divmod(v,p)
                digit_sum += digit
            for m in range(1,13):
                if gcd(p,m) == 1:
                    residues = {j % m for j in range(n+1) if comb(n,j) % p}
                    assert len(residues) >= min(m,digit_sum+1)
                    supports += 1
    print(f"{splits} promised splits and {supports} digit-sum bounds passed")


if __name__ == "__main__":
    check()
