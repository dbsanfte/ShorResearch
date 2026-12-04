"""Which finite-field group orders can public polynomial exponents reach?

Take two distinct uniform primes p,q in [X,2X], put N=pq, b=ceil(log2(2X)).
Fix an extension-degree bound J <= b^C for a constant C, and a list of nonzero integer
polynomials P for each bit scale. The list can change with b. Its size,
maximum degree and maximum coefficient bit length must all be poly(b).
Allow all positive exponents whose prime divisors come from the nonzero
P(N). Include the constant polynomial 2. This permits arbitrary products,
powers, divisors, and choices among them after seeing group elements. The
values of P need no prior factorization. For fixed polynomial exponents,
one can also put their nonzero pairwise sums and differences on the list,
covering comparisons of two powers or two Lucas traces at the same seed.

For each fixed eta>0 and K>0, except on an O(b^-K) fraction of inputs,
for BOTH r=p,q and EVERY 1<=j<=J the largest divisor of r^j-1 supported
on the available exponent primes is < X^eta (for all sufficiently large X).
Its logarithm is in fact O(tau(j)*(log b)^2), where tau counts divisors.
Consequently, in ANY cyclic subgroup of F_(r^j)^* of order >=X^delta,
the fraction of uniform elements that any allowed exponent can kill is
at most X^(eta-delta). It suffices to set eta<delta. This also applies to
inversion-paired traces: in the quadratic Lucas case the exact fraction
of all parameters that can hit 2 is (H_minus+H_plus)/(2r), with H_± the
supported parts of r±1. Adding -2 as a target cannot enlarge this envelope
once arbitrary powers of 2 are allowed. Polynomially many independent
uniform seeds retain negligible average success in b. Nonuniform seeds,
other observations, and arbitrary algorithms for choosing exponents
outside these prime supports are beyond the statement.

Proof. Set y=b^A with a sufficiently large fixed A depending on K and the
list bounds. For a content prime l>y (one dividing every coefficient of
some P), the range [X,2X] has at most j*(X/l+2) integers r with l|r^j-1,
by the field root bound. There are poly(b) content primes in total. Divide
by the prime count Theta(X/b) and sum over the polynomially many degrees:
the fraction of exceptional r is
O(poly(b)/y). Fix a surviving p. For each l>y dividing any p^j-1, l does
not divide p. Each P(p*T) is nonzero over F_l and has at most deg(P) roots.
There are O(b*J^2) candidate l. The same count over q shows that the chance
ANY such l divides ANY P(pq) is O(poly(b)/y). Swap p and q; conditioning
on distinctness costs at most a constant. This argument uses no equi-
distribution of primes in large progressions.

Here is the small-prime-part estimate uniform in growing j. Write rho(m)
for the number of j-th roots of 1 modulo m. It is multiplicative by CRT.
For prime l put d_l=gcd(j,l-1), w=v_l(j). The finite unit group gives
rho(l^a) <= 2*d_l*l^min(a-1,w), including l=2. Set s=1-1/log(y).
The sum over a>=1 of rho(l^a)/l^(a*s) is O((1+w)*d_l/l) uniformly for
l<=y. Indeed l^((w+1)/log(y)) is bounded since l^w<=j<=b^C and l<=y.
Use this for the first w+1 terms and a geometric tail thereafter.
Also sum_{l<=y} w*d_l/l <= sum_l v_l(j) <= log2(j). For the other part,
write d_l=sum_{h|j, h|l-1} phi(h). Summing reciprocals over all integers
1+h*k up to y, k>=1, gives <=(1+log y)/h. Thus sum_{l<=y} d_l/l is
O(tau(j)*log(y)). Using log(1+x)<=x yields an Euler product bound

    sum_(m y-smooth) rho(m)/m^s <= exp(O(tau(j)*log(y)+log(j))).

Set Z=exp(D*tau(j)*(log b)^2). This is X^o(1) uniformly since
tau(j)=j^o(1) for large j and J<=b^C. Whenever the y-smooth part of
p^j-1 reaches Z, it contains a divisor between Z and Zy: multiply its
prime factors one by one until reaching Z. For each such m the number
of candidate p is at most (X/Z+2)*rho(m). Sum using the Euler bound
times (Zy)^s, then divide by the prime count. Since
Z^(s-1)=b^(-D*tau(j)/A), choosing D sufficiently large makes the
exceptional fraction O(b^(-K-C-1)). Union over j and both primes.
This proves the stated stronger logarithmic bound. If the list
is indexed by the bit length of N, union the at most three bit lengths.
For the smooth-number estimate see A. Granville,
https://doi.org/10.1017/9781139049801.010 .

The exact envelope below is for diagnostics with known local group sizes.
It allows all multiplicities of every available exponent prime, even
when the algorithm actually uses a shorter exponent.
"""

from fractions import Fraction
from itertools import combinations
from math import gcd, prod


def supported_part(order, values):
    """Largest divisor of order with all its primes present in the given values."""
    if order < 1:
        raise ValueError("the group order must be positive")
    remaining = order
    for value in values:
        if value == 0:
            continue
        common = gcd(remaining, value)
        while common > 1:
            remaining //= common
            common = gcd(remaining, value)
    return order // remaining


def lucas_envelope(prime, values):
    """Exact fraction of local traces that can hit 2, allowing powers of 2."""
    values = (2, *values)
    return Fraction(supported_part(prime-1, values) + supported_part(prime+1, values),
                    2*prime)


def check():
    from conditional_factoring import is_prime
    from lucas_split import lucas_trace

    # Verify the envelope by direct local trace evaluation. Repeating each
    # available factor log2(p+1) times saturates every possible multiplicity.
    checks = 0
    for p in range(3, 100, 2):
        if not is_prime(p):
            continue
        for values in ((0,), (2, 3), (5, -7), (p*p-1,), (15, 26, 0)):
            e = (2*prod(abs(v) for v in values if v))**(p+1).bit_length()
            actual = sum(lucas_trace(u, e, p) == 2 for u in range(p))
            assert Fraction(actual, p) == lucas_envelope(p, values)
            checks += 1

    # A separate check of the degree-j implication with finite input sizes.
    # It verifies the exact prime-support identity, not an asymptotic rate.
    primes = [p for p in range(101, 200, 2) if is_prime(p)]
    orders_checked = 0
    for p, q in combinations(primes, 2):
        n = p*q
        values = (2, n-1, n+1, n*n+n+1)
        for r in (p, q):
            for j in range(1, 5):
                order = r**j-1
                h = supported_part(order, values)
                assert order % h == 0 and gcd(order//h, prod(values)) == 1
                assert gcd(order, pow(prod(values), order.bit_length(), order)) == h
                orders_checked += 1

    root_counts = 0
    for ell in (2, 3, 5, 7, 11):
        for a in range(1, 5):
            m = ell**a
            for j in (1, 2, 3, 6, 16, 25, 36, 60, 107, 121):
                observed = sum(pow(x, j, m) == 1 for x in range(m))
                bound = 2*gcd(j, ell-1)*gcd(j, ell**(a-1))
                assert observed <= bound
                root_counts += 1
    print(f"Verified {checks} Lucas trace envelopes, {orders_checked} cyclic group orders, "
          f"and {root_counts} prime-power root counts.")


if __name__ == "__main__":
    check()
