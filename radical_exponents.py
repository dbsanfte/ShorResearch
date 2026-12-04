"""Large local order factors rarely divide scalar exponents containing square roots.

Take distinct random uniform primes p,q in [X,2X], N=pq, b=bit_length(N).
Fix polynomially many expressions at each b, of the form

    E(N) = A N + C + sum_j d_j floor(sqrt(k_j N)) + e(N).

A,d_j,k_j are integers of polynomial *magnitude*, k_j>0, the number of
terms is polynomial, and C has polynomial *bit length*. The integer correction
e(N) may be chosen arbitrarily from a numerically polynomial interval about
zero. The dictionary is fixed independently of p,q; both its selection at
run time and bounded corrections can depend on all bits of N and earlier
results. The finitely many bit-length dictionaries across [X²,4X²] can
be pooled. A fixed number of slots with all possible numerically polynomial
A,d_j,k_j gives a polynomial dictionary. Arbitrarily chosen polynomially
many slots could give exponentially many different expressions.

For any D>0 there is a K such that, except on an O(b^-D) fraction of inputs,
simultaneously for every nonzero tested E, no prime l>b^K dividing any of
p-1,p+1,q-1,q+1 divides E. The same holds for divisors of such nonzero E.
This covers E=N+1-floor(sqrt(4N)), the analogous Lehman giant steps, and
differences of two dictionary expressions. See Harvey and Hittmeir for the
algorithmic use of the giant-step exponents, https://arxiv.org/abs/2105.11105 .

Proof. Fix the scale X, take b0=ceil(log2(4X²)), y=b0^K, H=sqrt(y);
b0/b=1+O(1/b), so changing K absorbs this harmless cutoff convention.
Fix s in {-1,1}, p and a prime l>y dividing p-s. Put S=sum d_j sqrt(k_j),
R=sum |d_j|+max|e|, both polynomially bounded in absolute value. Modulo l,
the tested value equals an integer within R of the real number

    F(q)=s A q+C+S sqrt(pq).

Thus a hit requires F(q) within R of some multiple of l. The variation of
F on [X,2X] is O(X poly(b)), even if C is exponentially large in magnitude.
For A!=0 and |S|<1/2, |F'|>=1-1/sqrt(8)>1/2. If |S|>=1/2 instead,
|F''(q)|=|S| sqrt(p)/(4q^(3/2)) >= c/X. F' is monotone, so the set
where |F'|<=1/H contains O(1+X/H) integers. The at most two remaining
pieces have |F'|>=1/H. On each such piece the number of allowed integer q
is O((1+X poly(b)/l)(1+RH)), by counting multiples of l in the padded range
of F and bounding the length of each preimage. The derivative-bounded case
|S|<1/2 obeys the same formula. After division by X these bounds are all
O(poly(b)/H) since l>y and y<=X.

If A=0 and |S|X>H, the function is monotone with |F'| comparable to |S|
and its range has length O(X|S|). Here the bound is

    O((1+X|S|/l)(1+R/|S|)) / X = O(poly(b)/H)

for all sufficiently large X, when H>R. This proof needs no lower bound for
a nonzero signed sum of square roots. If A=0 and |S|X<=H, the *actual*
integer E belongs to {C+j: |j|<=2H+R}. Discard zeros from this set. Every
remaining integer has polynomial bit length and so at most polynomially many
large prime divisors. For each such divisor l>y, the progression p=s mod l
has at most X/l+1 integer candidates. Counting the O(H+R) possible j,
then restricting to primes, costs O(poly(b)/H) in the choice of p. This
argument covers identically cancelling radicals and arbitrary bounded e(N).

The prime number theorem loses only O(log X) in converting the integer-q
bounds to fractions of primes. Each p-s has O(b) candidate large divisors.
Sum over these, the dictionary and both signs; interchange p and q and
condition on p!=q. The bound is polynomial in b divided by H. Choosing K
large proves the claim. This gives no exclusion for unrestricted k(N).

One large multiplier depending on N is also covered. Set k(N)=floor(N/u²)
with 1<=u<=poly(b). For n=N and t=floor(sqrt(n floor(n/u²))),

    0 <= n-u*t < u²+u.

Indeed n-u sqrt(n floor(n/u²))=(n mod u²)/(1+u sqrt(floor(n/u²)/n)).
Multiplying a tested expression containing d*t by u converts this term to
d*N plus a bounded correction, leaving the displayed dictionary. All
numerically polynomial u may be selected after inspecting N. Likewise a
fixed number of such terms can be cleared together by the product of the u.

A separate family of nonlinear large multipliers. One can test
P(N)+sum_j d_j floor(N^a_j)+e(N), where P has fixed maximum degree and
polynomial coefficient bit length. The powers come from a fixed finite set
of positive nonintegers with a largest surviving exponent a>1/2; combine
identical powers first. Each nonzero d_j is integral with polynomial
magnitude, and e is bounded as before. For rational powers all floors
are computable in polynomial bit time by integer roots. The same probability
conclusion holds. In particular for any fixed rational noninteger a>1,
k(N)=floor(N^(2a-1)) gives a large input-dependent multiplier whose
sqrt(N*k(N)) differs from N^a by at most N^(1-a), by rationalization.
Thus applying both floors introduces at most one extra integer of error.

To prove this, for fixed p,l write G(q)=P(pq)+sum d_j (pq)^a_j.
Take m a fixed integer exceeding 2, deg(P), and 2a. For 1<=h<=T=b^M,
the mth derivative of hG(q)/l has constant sign and magnitude between
lambda and O(lambda) for lambda comparable to h|d| X^(2a-m)/l. Here d
is the coefficient of the highest power: each lower term is smaller by
a fixed power of X even allowing for its polynomial coefficient. The
polynomial disappears after m derivatives. Uniformly, lambda<=X^(-c)
and lambda X^m>=X^c for some c>0 since l<=2X+1 and a>1/2. The mth
derivative estimate therefore gives

    abs(sum_(X<q<=2X) exp(2 pi i hG(q)/l))/X <= X^(-c')

for some c'>0 independent of p,l,h. See Arias de Reyna's explicit
van der Corput estimate, https://arxiv.org/abs/2407.02094 . A sign change
of the entire phase conjugates the sum. If a tested integer is a multiple
of l then G(q)/l is within R/l of an integer. Choose K with R/y<=1/(2T).
The Fejer kernel |sum_(j=0)^(T-1) exp(2 pi i j z)|²/T is at least 4T/pi²
in that band, by the sine formula. Its average on G(q)/l is at most
1+O(T X^(-c')), by expanding the square. Thus the integer-q hit fraction
is O(1/T+X^(-c')); choose M then K to pay for prime restriction and the
polynomial lists. The proof also covers l dividing p^v-1 for fixed v
provided 2a>v, replacing 2X+1 by (2X)^v in the derivative lower bound.

For a uniform element of a cyclic local group of size p-1 or p+1 this
implies order after exponentiation by E is >=X^(1-epsilon) on all these
queries except with probability O(b^-D), for any fixed epsilon,D>0.
Indeed the y-smooth part of p±1 exceeds X^(epsilon/3) only rarely, by
the Rankin estimate in sparse_exponent_bounds.py (the sign of the
progression changes nothing). The expected missing index of a uniform
element is at most the divisor count tau(p±1)=X^o(1). Markov bounds the
probability of index >=X^(epsilon/3). The surviving order is the original
order divided by its gcd with E. A fixed, deliberately selected group
element need not have the uniform missing-index property.
"""

from math import isqrt


def radical_exponent(n, affine, constant, terms, correction=0):
    """Compute the integer exponent exactly; terms are (coefficient, radicand)."""
    return affine*n + constant + correction + sum(
        coefficient*isqrt(k*n) for coefficient, k in terms)


def check():
    families = (
        (1, 1, ((-1, 4),)),
        (2, -17, ((3, 3), (-2, 5), (-1, 11))),
        (0, 0, ((2, 2), (-1, 8))),
        (0, 1 << 130, ((3, 7), (-1, 5))),
    )
    counts = []
    for p, sign, ell in ((431, 1, 43), (433, -1, 31)):
        assert (p-sign) % ell == 0
        for affine, constant, terms in families:
            hits = 0
            for q in range(400, 801):
                n = p*q
                correction = n % 7 - 3
                value = radical_exponent(n, affine, constant, terms, correction)
                reduced = radical_exponent(n, 0, constant+sign*affine*q,
                                           terms, correction)
                assert (value-reduced) % ell == 0
                # Enclose each real square root at a much finer dyadic scale.
                scale = 1 << 28
                nearby = ((sign*affine*q+constant)*scale
                          + sum(d*isqrt(k*n*scale**2) for d, k in terms))
                assert abs(nearby-reduced*scale) <= (
                    abs(correction) + sum(abs(d) for d, _ in terms))*scale
                if value and value % ell == 0:
                    hits += 1
                    distance = min(nearby % (ell*scale), -nearby % (ell*scale))
                    assert distance <= (3 + sum(abs(d) for d, _ in terms))*scale
            counts.append(hits)
    assert counts == [17, 7, 0, 8, 13, 11, 0, 13]
    # Exact clearing with a large, input-dependent multiplier.
    for n in (15, 2773, 6301643452451, (1 << 320)+733):
        for u in range(1, 70):
            t = isqrt(n*(n//u**2))
            error = n-u*t
            assert 0 <= error < u*u+u
            assert u*(7*n-3*t+19) == (7*u-3)*n+19*u+3*error
    for n in [*range(2, 251), 6301643452451, (1 << 320)+733]:
        for numerator in (5, 7):
            # a=numerator/4, 2a-1=(numerator-2)/2.
            k = isqrt(n**(numerator-2))
            t = isqrt(n*k)
            direct = isqrt(isqrt(n**numerator))
            assert 0 <= direct-t <= 1
    print("Verified eight conditional counts of nonzero hits over 401 integer q:",
          counts, "and 778 input-dependent large-multiplier checks.")


if __name__ == "__main__":
    check()
