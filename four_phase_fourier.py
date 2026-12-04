"""Unmixing the four-phase order-trial kernel in OpenAI, section 3.1:
https://github.com/openai/math/blob/main/preprints/Exact-quantum-factoring-over-a-fixed-finite-gate-set-September-25-2026/main.pdf

For Q a power of two, Q>=4, let F[k,x]=exp(-2πikx/Q)/sqrt(Q). The paper's
successful branch has A[k,x]=g(kx/Q)/sqrt(Q), where g linearly interpolates
the four quarterly values of exp(-2πiz). Write P_d v(k)=v(dk mod Q).

At j/4 the derivative of g jumps by -8*(-i)^j. Its periodic mean is zero.
Taking Fourier coefficients of its second derivative shows that the
coefficient of exp(-2πihz) is 8/(π² h²) for h=1 mod 4 and zero otherwise.
Let d(n)=n for n=1 mod 4 and -n for n=3 mod 4. This indexes the surviving
frequencies by positive odd n, with d(mn)=d(m)d(n). Consequently

    A = (8/π²) sum_{odd n} P_d(n) F / n²,
    F = (π²/8) sum_{odd n} μ(n) P_d(n) A / n².

Absolute convergence permits multiplication of the series. The coefficient
of index t in their product is t^-2 times sum_{e|t} μ(e), which is zero
except at t=1. The sum of absolute inverse coefficients before grouping
identical permutations is L=(π²/8) product_{p odd prime}(1+p^-2)=3/2,
using ζ(2)/ζ(4) and removing the Euler factor at 2. For a finite grid,
the forward weight at h=1 mod 4, 0<h<Q, is 8/Q² csc²(πh/Q), by summing
over h+jQ. Other residues have zero weight.

For N=15, a=2, Q=16 the four order peaks k=0,4,8,12 each have ideal mass
1/4. At these k every kx/Q is a quarter-integer, so A and F agree on the
entire row. The four masses exhaust the successful branch: A is a contraction
because the forward coefficients are nonnegative, sum to one, and multiply
unitary row permutations of F.

Sample conversion. For a normalized input Ψ, possibly carrying an auxiliary
register, let p_F(k)=||(FΨ)(k)||² and p_A(k)=||(AΨ)(k)||², the latter being
the joint probability of success and bin k. Given a successful A output K,
draw an independent odd n with probability w_n=π² μ(n)²/(12 n²), then output
d(n)^(-1) K mod Q. Including failures, the output mass in bin k is

    R(k) = sum_n w_n p_A(d(n)k) >= p_F(k)/L² = (4/9) p_F(k).

This follows by weighted Cauchy-Schwarz on the inverse series, including
when each amplitude is a vector. Conditional on having received a success
sample, the output distribution is R(k)/sum_j p_A(j), also at least
(4/9)p_F(k). This transfers probability to every usable Fourier event.
The classical conversion requires an A-sample as input.

Exact distribution recovery from the accepted bins alone fails in general.
For Q=8, A F^(-1) mixes indices (1,5) and (3,7) in separate equal blocks
with diagonal (2+sqrt(2))/4 and off-diagonal (2-sqrt(2))/4. Their symmetric
and antisymmetric eigenvalues are 1 and 1/sqrt(2). On these four indices
take A outputs (1,1,1,-1)/sqrt(6), or interchange the two pairs. Both have
probability 1/6 in each odd bin and failure probability 1/3. The corresponding
ideal Fourier probabilities are (1/6,1/6,1/3,1/3) or the pair-swapped list,
so both inputs are normalized. This example concerns unrestricted inputs.

A direct reduction to signed integer counts. Let h(u)=+1 on the first
half of Z/Q and -1 on the second. H_s[k,x]=h(kx+s)/sqrt(Q). The four-step
function (1,-i,-1,i) equals ((1-i)h(u)+(1+i)h(u+Q/4))/2. Averaging it
on u,u+1,...,u+Q/4-1 gives g(u/Q). There is also a direct probability
identity. Write h(u)=sum_j a_j exp(-2πiju/Q). The geometric sum gives
a_j=0 for even j and |a_j|=2/(Q |sin(πj/Q)|) for odd j. Then

    H_s = sum_{j odd} a_j exp(-2πijs/Q) P_j F,
    E_s ||(H_s Ψ)(k)||² = sum_{j odd} |a_j|² p_F(jk).

Here s is uniform modulo Q. Each odd j permutes bins and sum |a_j|²=1
by Parseval, so E_s T_s=1 for T_s=||H_s Ψ||². For the real Shor input,
p_F(k)=p_F(-k), hence the j=±1 terms alone give at least (8/π²)p_F(k).
Explicitly, the normalized joint law on (s,k) is Q^-3 sum_v D(s,k,v)^2,
where D(s,k,v) sums h(kx+s) over all 0<=x<Q with a^x mod N=v. Its
s-marginal is T_s/Q, which can differ from the uniform distribution.

For real inputs the shift-averaged bin law B is also invertible at the
level of probabilities. In the harmonic identity substitute
|a_j|²=(4/π²) sum_{h=j mod Q} 1/h² and pair opposite h using p_F(-k)=p_F(k).
This gives B(k)=(8/π²) sum_{odd n>0} p_F(nk)/n². The same divisor
identity as above gives p_F(k)=(π²/8) sum_{odd n>0} μ(n) B(nk)/n².
Both series act on bins modulo Q. For any event E, draw K from B and n
independently from the odd squarefree law above. Then
(3/2) μ(n) [n^(-1) K mod Q belongs to E] is an unbiased estimator of
p_F(E) of absolute value at most 3/2. Its sampling cost depends on the
desired additive precision and the cost of a draw from B.

Even an oracle that samples k conditionally for a uniformly chosen s
suffices. Set q_s(k)=||(H_s Ψ)(k)||²/T_s when T_s>0, choosing any law
otherwise. Extracting harmonic 1 gives a_1(FΨ)(k)=E_s exp(2πis/Q)(H_s Ψ)(k).
Apply Cauchy-Schwarz, inserting sqrt(T_s) and its reciprocal on T_s>0:

    |a_1|² p_F(k) <= (E_s T_s)(E_s q_s(k)) = E_s q_s(k).

Thus this different sampling procedure retains at least 4/π² of every
ideal Fourier event, for arbitrary normalized inputs including ancillary
registers. For Shor inputs T_s>0 since bin k=0 has positive mass. These
reductions leave open how to sample the squared signed counts efficiently.
"""

from cmath import exp
from math import isclose, pi, sin, sqrt
from random import Random


def signed_index(n):
    return n if n % 4 == 1 else -n


def mobius_odd(n):
    """Compute μ for an odd positive integer by trial division."""
    sign = 1
    factor = 3
    while factor * factor <= n:
        if n % factor == 0:
            n //= factor
            if n % factor == 0:
                return 0
            sign = -sign
        factor += 2
    return sign if n == 1 else -sign


def draw_odd_squarefree(rng):
    """Draw n with weight proportional to μ(n)^2 / n² on positive odd n."""
    while True:
        j = 0
        while rng.getrandbits(1):
            j += 1
        n = (1 << j) + rng.getrandbits(j)
        if n % 2 and rng.randrange(n * n) < 1 << (2 * j) and mobius_odd(n):
            return n


def convert_success_bin(k, q, rng):
    """Use fresh random bits to convert a supplied successful four-phase bin."""
    n = draw_odd_squarefree(rng)
    return k * pow(signed_index(n), -1, q) % q


def mix(vector):
    q = len(vector)
    weights = [(h, 8 / (q * sin(pi * h / q))**2) for h in range(1, q, 4)]
    return [sum(w * vector[h * k % q] for h, w in weights) for k in range(q)]


def check_half_wave(columns):
    """Compare normalized and unnormalized mixtures with direct Fourier masses."""
    q = len(columns[0])
    frequencies = [j for j in range(1, q, 2)]
    ideal = [sum(abs(sum(x * exp(-2j*pi*k*t/q) for t, x in enumerate(column)))**2
                 for column in columns) / q for k in range(q)]
    assert isclose(sum(ideal), 1)
    joint_bins = [0.0] * q
    conditional_bins = [0.0] * q
    for s in range(q):
        masses = []
        for k in range(q):
            signs = [1 if (k*t+s) % q < q//2 else -1 for t in range(q)]
            masses.append(sum(abs(sum(x*h for x, h in zip(column, signs)))**2
                              for column in columns) / q)
        total = sum(masses)
        for k, mass in enumerate(masses):
            joint_bins[k] += mass / q
            conditional_bins[k] += (mass / total if total else 1/q) / q
    assert isclose(sum(joint_bins), 1) and isclose(sum(conditional_bins), 1)
    first_power = (2 / (q * sin(pi / q)))**2
    for k in range(q):
        mixed = sum((2 / (q*sin(pi*j/q)))**2 * ideal[j*k % q] for j in frequencies)
        assert abs(mixed - joint_bins[k]) < 1e-12
        assert joint_bins[k] + 1e-12 >= first_power * (ideal[k] + ideal[-k])
        assert conditional_bins[k] + 1e-12 >= first_power * ideal[k]
    if all(x.imag == 0 for column in columns for x in column):
        cutoff = 2047
        recovered = [0.0] * q
        for n in range(1, cutoff + 1, 2):
            coefficient = (pi*pi/8) * mobius_odd(n) / (n*n)
            for k in range(q):
                recovered[k] += coefficient * joint_bins[n*k % q]
        error_bound = (pi*pi/8) * max(joint_bins) / cutoff
        assert all(abs(x-y) <= error_bound + 1e-12 for x, y in zip(recovered, ideal))
    return joint_bins


def check():
    # The closed-form finite weights reproduce the piecewise linear kernel.
    for q in (4, 8, 16, 32, 64):
        exact_phase = [exp(-2j * pi * x / q) for x in range(q)]
        for x, observed in enumerate(mix(exact_phase)):
            corner, rem = divmod(4 * x, q)
            expected = (-1j)**corner * (1 - rem / q - 1j * rem / q)
            assert abs(observed - expected) < 1e-12

    q = 16
    ideal_masses = [0.0] * q
    observed_masses = [0.0] * q
    for label in (1, 2, 4, 8):
        orbit = [x for x in range(q) if pow(2, x, 15) == label]
        ideal = [sum(exp(-2j*pi*k*x/q) for x in orbit) / q for k in range(q)]
        for k, observed in enumerate(mix(ideal)):
            ideal_masses[k] += abs(ideal[k])**2
            observed_masses[k] += abs(observed)**2
    for k in range(q):
        expected = 0.25 if k % 4 == 0 else 0.0
        assert abs(ideal_masses[k] - expected) < 1e-12
        assert abs(observed_masses[k] - expected) < 1e-12

    # For period 4 all odd output permutations preserve the ideal peak set.
    columns = [[1/sqrt(q) if pow(2, x, 15) == label else 0 for x in range(q)]
               for label in (1, 2, 4, 8)]
    joint_bins = check_half_wave(columns)
    assert all(abs(left-right) < 1e-12 for left, right in zip(joint_bins, ideal_masses))
    rng = Random(17)
    real_vector = [rng.uniform(-1, 1) for _ in range(q)]
    norm = sqrt(sum(x*x for x in real_vector))
    check_half_wave([[x/norm for x in real_vector]])
    complex_vector = [x + 1j*rng.uniform(-1, 1) for x in real_vector]
    norm = sqrt(sum(abs(x)**2 for x in complex_vector))
    check_half_wave([[x/norm for x in complex_vector]])

    q = 8
    indices = [1, 5, 3, 7]
    for pair_signs in [(1, -1), (-1, 1)]:
        ideal = [0.0] * q
        for pair, sign in enumerate(pair_signs):
            u, v = indices[2 * pair:2 * pair + 2]
            ideal[u] = (1 if sign == 1 else sqrt(2)) / sqrt(6)
            ideal[v] = sign * ideal[u]
        observed = mix(ideal)
        assert isclose(sum(x*x for x in ideal), 1)
        assert all(isclose(observed[k]**2, 1/6) for k in indices)

        # Check the inverse and the randomized domination on this example.
        bound = 4095
        recovered = [0.0] * q
        converted = [0.0] * q
        for n in range(1, bound + 1, 2):
            mu = mobius_odd(n)
            for k in range(q):
                a = observed[signed_index(n) * k % q]
                recovered[k] += (pi*pi/8) * mu / (n*n) * a
                converted[k] += (pi*pi/12) * mu**2 / (n*n) * a*a
        max_a = max(map(abs, observed))
        for k in range(q):
            assert abs(recovered[k] - ideal[k]) <= (pi*pi/8) * max_a / bound
            assert (4/9) * ideal[k]**2 <= converted[k] + (pi*pi/12) * max_a**2 / bound

    # P(propose n)=2^(-2j-1) on [2^j,2^(j+1)); its acceptance coin leaves
    # probability 1/(2n²) per odd squarefree n. Success per proposal is 6/π².
    # At octave j, trial division costs O(2^(j/2) poly(j)), with proposal
    # probability 2^(-j-1). Thus the expected bit cost is finite before
    # the modular inverse, whose cost is polynomial in the input bit lengths.
    rng = Random(42)
    assert all(mobius_odd(draw_odd_squarefree(rng)) for _ in range(200))
    assert all(convert_success_bin(1, q, rng) in (1, 5) for _ in range(200))
    print("Quarter-phase kernels, inverse, half-wave mixtures, and sampler checks passed.")


if __name__ == "__main__":
    check()
