"""Finite-field readouts of the inverse of one plus an odd orbit shift.

Let N be odd, let g be a modular unit of odd order D, and denote g^t mod N
by g_t. In (Z/N)[X]/(X^N-1) the polynomial F=1/2 sum_(t<D) (-1)^t X^g_t
satisfies F(X)+F(X^g)=X. The Euler derivative X*d/dX preserves the
quotient because the coefficient N vanishes. Its kth iterate evaluated at
1 is 1/(1+g^k) mod N: multiply the finite alternating geometric series
by 1+g^k. This denominator is a unit because g has odd order at every
p|N. Sparse linear combinations of these residue moments are therefore
computable without the order in polynomial bit time.

Fix an odd prime p|N, d=ord_p(g), H=<g>. Its local coefficient sign is
f(g^t)=(-1)^(t mod d). Suppose P,Q over F_p are Laurent polynomials and
f(x)Q(x)=P(x) for x in H. Assume Q is not identically zero on H. Count
their nonzero coefficients AFTER folding exponents mod d, giving s_P,s_Q.
Then s_P+s_Q>=d+1. Indeed the Fourier coefficients of f on H equal
2/[d(1+g^(-k))], by the geometric sum. Thus the kth coefficient P_k is
(2/d)*sum_j Q_j/(1+g^j*z) at z=g^(-k). This rational function has s_Q
distinct simple poles, none on H, with nonzero residues. Its numerator
has degree at most s_Q-1 and is nonzero, so at most s_Q-1 coefficients
P_k vanish. This holds even with removable singularities on H and with
arbitrarily large exponents. Q=1 attains equality. The bound concerns a
formula taking the residue x as input, as opposed to the sparse spectral
fraction 1/(1+z) whose Fourier coefficient is being sought.

There is a second obstruction to encoding the GLOBAL sign f_D on input
x=g^e by a rational expression modulo N with unit denominator. At each
prime p, this expression sees only the local x. In every progression of
exponents of spacing d=ord_p(g) the D/d values of the desired sign
alternate. For e uniform mod D the agreement is at most (1+d/D)/2.
Even a dense rational expression fails to give all signs if d<D.

By contrast, an integer residue reducing to the *local* sign at every
p|N would suffice for factoring. local_threshold takes this evaluation
as an oracle. Given e, saturate gcd(N, R_e+(-1)^e); a prime enters when
its local sign disagrees with (-1)^e. The smallest odd local order m
first disagrees at m and remains in disagreement on [m,2m). Doubling
then bisection recover m in O(log N) evaluations. The accepting primes
at the first disagreement are exactly those having order m. Their block
is independently checked by gcd with g^m-1 and saturated for prime powers.
If all orders agree, stripping powers of two from any input base a and
restoring them in a squaring ladder splits whenever its local 2-adic order
valuations differ. For uniform units and at least two distinct odd primes,
that probability is at least 1/2 by CRT and cyclicity of the local groups.
This argument uses the local sign oracle as input; the efficiently
implemented Euler moments alone do not compute that oracle.

For two distinct local odd orders d1,d2, one uniformly random exponent
mod lcm(d1,d2) gives opposite local signs with probability
(1-gcd(d1,d2)^2/(d1*d2))/2 >= 1/3. To see this, put h=gcd(d1,d2),
write the exponent u+hv, and use the independent residues v mod d1/h,
v mod d2/h. Both moduli are odd. A mismatch yields a proper gcd with
R_e-1. A public uniform e on 0,...,L-1 loses at most lcm(d1,d2)/(4L)
in probability, with lcm(d1,d2)<=N for distinct primes of N.

There is a fixed-characteristic encoding of the global sign as well. Over
F_3 let P be the permutation matrix of x -> gx on all N residues, with
columns indexed by inputs. All cycles are odd. Thus (I+P)^(-1) exists,
and its (g^e,1) entry is (-1)^(e mod D)/2 in F_3. By the rank-one
determinant identity, I+P+|1><g^e| is singular iff this sign is +1.
The unperturbed determinant in F_3 is 2^(number of cycles)=(-1)^N.
This gives a succinct matrix with polynomial-time computable row indices
and at most one extra edge beyond two permutations. An explicit N-row
elimination takes exponential time in log N. The reduction does not
supply a fast algorithm deciding singularity on the succinct description.

For sparse rows u_i and columns v_j the Euler moment matrix is a Cauchy
matrix with entries 1/(1+g^u_i g^v_j). Its square minor has a zero
determinant in a local prime field iff two of the row powers agree or
two of the column powers agree, by the Cauchy determinant formula.
Consequently every local nonunit from these moment determinants can
already be detected using the explicit pair differences of the exponents.
"""

from dataclasses import dataclass
from math import gcd

from sparse_vote_projection import equal_prime_block, ladder_split


def euler_moment(n, g, exponent):
    """Value of the Fourier-weighted orbit residue moment for odd-order g."""
    if n<3 or n%2==0 or gcd(n,g)!=1 or not isinstance(exponent,int) or exponent<0:
        raise ValueError("expected odd modulus, modular unit and nonnegative exponent")
    return pow(1+pow(g,exponent,n),-1,n)


@dataclass(frozen=True)
class LocalThreshold:
    least_local_order: int
    prime_power_block: int


def local_threshold(n, g, sign_oracle):
    """sign_oracle(n,g,e) agrees with the sign at each distinct p|n."""
    if n<3 or n%2==0 or gcd(n,g)!=1:
        raise ValueError("expected an odd modulus and a unit")

    def block(e):
        return equal_prime_block(n,sign_oracle(n,g,e)+(1 if e%2==0 else -1))

    lo,hi = 0,1
    while block(hi)==1:
        lo,hi = hi,2*hi
        if hi>=2*n:
            raise ValueError("inconsistent local signs")
    while hi-lo>1:
        mid = (hi+lo)//2
        if block(mid)==1:
            lo = mid
        else:
            hi = mid
    threshold = block(hi)
    if threshold==1 or threshold!=equal_prime_block(n,pow(g,hi,n)-1):
        raise ValueError("local threshold failed modular verification")
    return LocalThreshold(hi,threshold)


def split_with_local_signs(n, a, sign_oracle):
    if n<3 or n%2==0 or gcd(n,a)!=1:
        raise ValueError("expected an odd modulus and a unit")
    power = 1 << n.bit_length()
    result = local_threshold(n,pow(a,power,n),sign_oracle)
    if result.prime_power_block!=n:
        return result.prime_power_block
    split = ladder_split(n,a,power*result.least_local_order)
    return split.equal_block if split else None


def _check():
    from fractions import Fraction
    from itertools import combinations, islice
    from math import lcm,prod

    def order(n,g):
        return next(i for i in range(1,n) if pow(g,i,n)==1)

    def primes(n):
        return [p for p in range(2,n+1) if n%p==0 and all(p%k for k in range(2,p))]

    checks = 0
    for p in (3,5,7,11,13,23,31,43):
        # Verify the exact Cauchy formula for a range of nontrivial Q.
        for g in range(1,p):
            d = order(p,g)
            if d%2==0:
                continue
            weights = [(-1)**t for t in range(d)]
            for r in range(1,min(4,d)+1):
                for support in islice(combinations(range(d),r),12):
                    coefficients = {j:1+(j%2) for j in support}
                    seq = [sum(c*pow(g,t*j,p) for j,c in coefficients.items())%p
                           for t in range(d)]
                    spectrum = [sum(weights[t]*seq[t]*pow(g,-t*k,p) for t in range(d))
                                *pow(d,-1,p)%p for k in range(d)]
                    expected = [sum(c*pow(1+pow(g,j-k,p),-1,p) for j,c in coefficients.items())
                                *2*pow(d,-1,p)%p for k in range(d)]
                    assert spectrum==expected
                    assert sum(bool(v) for v in spectrum)+r>=d+1
                    checks += 1

    def det3(matrix):
        m = [row[:] for row in matrix]
        value = 1
        for j in range(len(m)):
            i = next((i for i in range(j,len(m)) if m[i][j]%3),None)
            if i is None:
                return 0
            if i!=j:
                m[j],m[i] = m[i],m[j]
                value = -value
            pivot = m[j][j]%3
            value *= pivot
            for i in range(j+1,len(m)):
                coeff = m[i][j]*pivot % 3
                if coeff:
                    for k in range(j,len(m)):
                        m[i][k] = (m[i][k]-coeff*m[j][k])%3
        return value%3

    for n in (9,15,21,25,31):
        for a in (g for g in range(1,n) if gcd(g,n)==1):
            D = order(n,a)
            if D%2==0:
                continue
            matrix = [[int(i==j)+int(i==j*a%n) for j in range(n)] for i in range(n)]
            assert det3(matrix)==(-1)**n%3
            for e in range(2*D):
                i = pow(a,e,n)
                matrix[1][i] += 1
                assert (det3(matrix)==0)==((e%D)%2==0)
                matrix[1][i] -= 1

    orders = (1,3,5,9,15,21,25)
    for a,b in combinations(orders,2):
        m = lcm(a,b)
        agree = sum((-1)**(e%a)!=(-1)**(e%b) for e in range(m))
        assert Fraction(agree,m)==(1-Fraction(gcd(a,b)**2,a*b))/2

    threshold_checks = 0
    for n in (9,15,21,25,35,45,63,65,85,91,105,175):
        factors = primes(n)
        radical = prod(factors)
        for a in range(1,n):
            if gcd(a,n)!=1:
                continue
            g = pow(a,1<<n.bit_length(),n)
            D = order(n,g)
            for k in (0,1,2,7,25):
                direct = sum((-1)**j*pow(g,j*k,n) for j in range(D))*pow(2,-1,n)%n
                assert euler_moment(n,g,k)==direct
            local = {p:order(p,g%p) for p in factors}
            def oracle(_,__,e):
                # Only equality modulo each p is supplied, even for repeated factors.
                return sum((-1)**(e%d)*(radical//p)*pow(radical//p,-1,p)
                           for p,d in local.items()) + radical*(11+e)
            result = local_threshold(n,g,oracle)
            first = min(local.values())
            assert result == LocalThreshold(first,equal_prime_block(n,pow(g,first,n)-1))
            divisor = split_with_local_signs(n,a,oracle)
            if divisor:
                assert 1<divisor<n and n%divisor==0
            threshold_checks += 1
    print(f"{checks} finite-field Cauchy identities and sparsity bounds, "
          f"{threshold_checks} CRT thresholds, and all correlation/moment checks passed.")


if __name__=="__main__":
    _check()
