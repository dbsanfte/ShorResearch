"""Decode one hidden root of unity from dyadic cosine signs.

Let theta mod 1 have reduced denominator d<=N and beta=dist(theta,Z).
Put x=2*beta in [0,1]. Its successive states x_j=2*dist(2^j*theta,Z)
satisfy x_(j+1)=2*min(x_j,1-x_j). The cosine sign is positive left of
1/2, negative right of 1/2, and zero exactly at 1/2. On a fixed itinerary
x_j is affine from one dyadic interval onto [0,1]; taking its right branch
reverses orientation. A zero therefore reveals the midpoint exactly.
After L=bit_length(N^2) binary signs the remaining beta interval has width
2^(-L-1). Distinct reduced fractions of denominator <=N differ by >=1/N²,
so continued fractions recover beta uniquely from the midpoint. Conjugating
theta changes neither beta nor its denominator. The inputs are signs for
ONE shared phase, as opposed to signs of averaged Fourier marginal masses.

With independent uniform hidden J/r on each new preparation, decoded
denominators divide the true order r. Their lcm is verified by modular
powering. A prime power of r is missed after m phases with probability
at most 2^-m; there are <=b=bit_length(N) distinct primes to cover.

The raw Ramsey variant uses +/-1 observations with mean cos(2*pi*t*theta)
instead of an exact sign oracle. Repeats use the SAME hidden phase and are
conditionally independent. Starting at t=2^b removes the power of two from
r. The remaining phase is uniform on a grid of odd size m=oddpart(r). On
that grid the distance to either quarter turn is at least 1/(4m), hence
|cos|>=1/m. The two near-quarter arcs with |cos|<=tau have total length
<=tau by sin(2*pi*x)>=4*x for 0<=x<=1/4. They contain at most m*tau+2
grid points. For tau=1/T this gives probability <=3/T uniformly in m
(when m<T it is zero). Every subsequent dyadic power permutes this grid.

The robust algorithm permits each entire fresh word to be within TV delta
of the ideal joint Ramsey law, for any fixed delta<1/2. Fresh words must
be independent. Positions within a contaminated word may change together.
The ideal word consists of a single uniform hidden phase and a fixed table
of conditionally independent outcomes at the prescribed powers. An
adaptive stopping rule only reads part of this table.

Put gamma=(1-2*delta)/8 and choose T>=8*L/gamma for L positions.
The probability of any near-zero mean is <=3*gamma/8. For each sign,
after n=2^j repeats with sum S,
test |S|>sqrt(2*n*(A+j)). Hoeffding bounds any deviation beyond that
radius by 2 exp(-A-j) <= 2^(1-A-j). Across all stages and positions the
chance of such an error is <=4L*2^-A <=gamma/4. When all means exceed
1/T in absolute value the test decides by n>=32*T²*(A+j). Counting a
failed word as denominator 1, a fresh decoded value can thus be coupled
to a true eigenphase denominator with error probability <=delta+gamma.

Every prime power l^e exactly dividing m occurs in the clean denominator
with probability 1-1/l. For l>ceil(1/gamma), the observed probability is
at least 1-delta-2*gamma=1/2+2*gamma. Spurious prime powers can only occur
in erroneous words, whose probability is at most delta+gamma=1/2-3*gamma.
Take coordinatewise medians of all prime valuations by a sorting network
with comparators (gcd,lcm). No factorization is needed. Hoeffding and a
union bound over at most b true primes and ONE count of erroneous words
bound failure by (b+1)*exp(-8*K*gamma²) for K independent odd-sized samples.
On success the median divides m and contains its full large-prime part.
Add all small primes to a public multiple, verify it and trim their
redundant powers (including 2) by repeated modular power tests. The result
is exact with probability >=1-2^-f. On failure it is None or a verified
multiple. The number of bit operations and raw observations is polynomial
in b, f and 1/(1-2*delta). The reduction requires a shared-phase source.

For the eigenphase measurement model, see Kitaev,
https://arxiv.org/abs/quant-ph/9511026 . For concentration of independent
bounded samples, see Hoeffding, https://doi.org/10.1080/01621459.1963.10500830 .
"""

from fractions import Fraction
from math import ceil, gcd, lcm


class InconsistentSigns(ValueError):
    """The observed itinerary has no compatible rational of the given bound."""


def _rational_sign(numerator, denominator, multiplier):
    residue = multiplier*numerator % denominator
    four = 4*residue
    if four == denominator or four == 3*denominator:
        return 0
    return -1 if denominator < four < 3*denominator else 1


def decode_phase(bound, sign_at):
    """Return theta folded into [0,1/2] from exact {-1,0,1} signs at t=1,2,4,... ."""
    if not isinstance(bound,int) or bound < 1:
        raise ValueError("expected a positive integer denominator bound")
    prefix, reversed_branch = 0, False
    signs = []
    depth = (bound*bound).bit_length()
    for j in range(depth):
        sign = sign_at(1 << j)
        if sign not in (-1,0,1):
            raise ValueError("the sign oracle must return -1, 0 or 1")
        if sign == 0:
            candidate = Fraction(2*prefix+1, 1 << (j+2))
            if candidate.denominator > bound:
                raise InconsistentSigns("the reported exact tie exceeds the denominator bound")
            return candidate
        signs.append(sign)
        right = sign == -1
        prefix = 2*prefix + (right != reversed_branch)
        reversed_branch ^= right
    midpoint = Fraction(2*prefix+1, 1 << (depth+2))
    candidate = midpoint.limit_denominator(bound)
    if (candidate > Fraction(1,2) or
        any(_rational_sign(candidate.numerator,candidate.denominator,1 << j) != sign
            for j,sign in enumerate(signs))):
        raise InconsistentSigns("no bounded-denominator phase matches these signs")
    return candidate


def decode_denominator(bound, sign_at):
    """The reduced denominator is unchanged by folding theta and its conjugate."""
    return decode_phase(bound, sign_at).denominator


def _validate_order_inputs(modulus, base, failure_bits):
    if (not all(isinstance(x,int) for x in (modulus,base,failure_bits))
            or modulus < 2 or gcd(base,modulus) != 1 or failure_bits < 1):
        raise ValueError("expected a unit modulo N>=2 and a positive failure exponent")


def recover_order(modulus, base, fresh_sign_oracle, failure_bits=16):
    """With exact signs return a verified exact order, or None after the phase budget."""
    _validate_order_inputs(modulus,base,failure_bits)
    bits = modulus.bit_length()
    exponent = 1
    if base % modulus == 1:
        return 1
    for _ in range(failure_bits + (bits-1).bit_length()):
        divisor = decode_denominator(modulus,fresh_sign_oracle())
        exponent = lcm(exponent,divisor)
        if pow(base,exponent,modulus) == 1:
            return exponent
    return None


def _ramsey_sign(coin_at, multiplier, gap_denominator, confidence):
    total, count, stage = 0, 0, 0
    while True:
        target = 1 << stage
        for _ in range(target-count):
            coin = coin_at(multiplier)
            if coin not in (-1,1):
                raise ValueError("the Ramsey oracle must return -1 or 1")
            total += coin
        count = target
        if total*total > 2*count*(confidence+stage):
            return 1 if total > 0 else -1
        if count >= 32*gap_denominator**2*(confidence+stage):
            raise InconsistentSigns("the Ramsey mean remained too close to zero")
        stage += 1


def divisibility_median(values):
    """Return the median of the prime valuations without factoring any value."""
    sorted_values = []
    for carry in values:
        if not isinstance(carry,int) or carry < 1:
            raise ValueError("expected positive integers")
        for i, previous in enumerate(sorted_values):
            common = gcd(previous,carry)
            sorted_values[i], carry = common, (previous//common)*carry
        sorted_values.append(carry)
    if len(sorted_values) % 2 == 0:
        raise ValueError("the sample count must be odd")
    return sorted_values[len(sorted_values)//2]


def _ramsey_parameters(modulus, tv_tolerance):
    if not isinstance(modulus,int) or modulus < 2:
        raise ValueError("expected N>=2")
    tolerance = Fraction(tv_tolerance)
    if not 0 <= tolerance < Fraction(1,2):
        raise ValueError("expected whole-word TV tolerance in [0,1/2)")
    gamma = (1-2*tolerance)/8
    depth = (modulus*modulus).bit_length()
    return gamma, depth, ceil(8*depth/gamma), ceil(16*depth/gamma).bit_length()


def ramsey_word_schedule(modulus, tv_tolerance=Fraction(0)):
    """Return fixed (dyadic power, maximal repeat count) pairs for one fresh word.

    All controls can be prepared in this order before observing any results.
    The decoder may use only a prefix of each repeated power's outcomes.
    """
    _, depth, gap_denominator, confidence = _ramsey_parameters(modulus,tv_tolerance)
    stage = 0
    while (1 << stage) < 32*gap_denominator**2*(confidence+stage):
        stage += 1
    return tuple((1 << (modulus.bit_length()+j), 1 << stage) for j in range(depth))


def recover_ramsey_order(modulus, base, fresh_ramsey_oracle, failure_bits=8,
                         tv_tolerance=Fraction(0)):
    """Recover the order from independent fresh, possibly TV-contaminated Ramsey words.

    On the failure event the result is None or a modularly verified multiple.
    tv_tolerance bounds the law of the WHOLE potential word in a preparation.
    A bound just on each individual +/-1 marginal does not give this promise.
    """
    _validate_order_inputs(modulus,base,failure_bits)
    gamma, _, gap_denominator, confidence = _ramsey_parameters(modulus,tv_tolerance)
    if base % modulus == 1:
        return 1
    bits = modulus.bit_length()
    smooth_limit = min(modulus,ceil(1/gamma))
    samples = 2*ceil((failure_bits+bits.bit_length())/(16*gamma*gamma))+1
    decoded = []
    for _ in range(samples):
        coin_at = fresh_ramsey_oracle()
        def sign_at(multiplier):
            return _ramsey_sign(coin_at,multiplier << bits,gap_denominator,confidence)
        try:
            odd = decode_denominator(modulus,sign_at)
        except InconsistentSigns:
            odd = 1
        decoded.append(odd if odd % 2 else 1)
    smooth = 1
    for divisor in range(2,smooth_limit+1):
        smooth = lcm(smooth,divisor)
    multiple = divisibility_median(decoded)*smooth**bits
    if pow(base,multiple,modulus) != 1:
        return None
    for divisor in range(2,smooth_limit+1):
        while multiple % divisor == 0 and pow(base,multiple//divisor,modulus) == 1:
            multiple //= divisor
    return multiple


def _check():
    from functools import lru_cache
    from random import Random
    from interval_fourier_search import _Grid, _nearest

    decoded = tie_cases = 0
    for d in range(1,129):
        for j in range(d):
            if gcd(j,d) != 1:
                continue
            for bound in (d,193):
                queries = []
                def sign_at(multiplier):
                    sign = _rational_sign(j,d,multiplier)
                    queries.append((multiplier,sign))
                    return sign
                folded = decode_phase(bound,sign_at)
                assert folded == Fraction(min(j,d-j),d)
                assert [t for t,_ in queries] == [1 << i for i in range(len(queries))]
                assert len(queries) <= (bound*bound).bit_length()
                if any(s == 0 for _,s in queries):
                    assert queries[-1][1] == 0 and d & (d-1) == 0
                    tie_cases += 1
                decoded += 1

    # Order 12; neither supplied phase is primitive, but 3 and 4 suffice.
    fractions = iter(((1,3),(1,4)))
    def prepared():
        j,d = next(fractions)
        return lambda t: _rational_sign(j,d,t)
    assert recover_order(13,2,prepared) == 12

    # Actual conditionally independent raw Ramsey coins, with no trigonometric
    # approximation: after the dyadic offset, phases have denominator 1 or 3.
    rng = Random(893)
    coins = 0
    def fresh():
        j = rng.randrange(6)
        def coin(multiplier):
            nonlocal coins
            coins += 1
            residue = multiplier*j % 6
            assert residue in (0,2,4)
            if residue == 0:
                return 1
            return 1 if rng.randrange(4) == 0 else -1  # mean -1/2
        return coin
    assert recover_ramsey_order(7,3,fresh,4) == 6
    assert divisibility_median((12,20,45)) == 60

    # Independent whole-word corruption with probability 1/8, replacing the
    # entire table by deterministic signs from the unrelated denominator 17.
    # Modulo 53, the true odd order 13 is beyond the public cutoff of 11.
    # Honest coins below are exact via progressively refined cosine intervals.
    assert next(d for d in range(1,53) if pow(2,d,53) == 1) == 52
    @lru_cache(maxsize=None)
    def cosine_grid(scale):
        return _Grid(13,scale,1)
    @lru_cache(maxsize=None)
    def cosine_scaled(residue,scale):
        grid = cosine_grid(scale)
        return _nearest(grid.at(4*residue)[0]*scale,grid.r)
    def honest_coin(residue):
        if residue == 0:
            return 1
        prefix, scale = 0, 1
        while True:
            prefix = (prefix << 16) + rng.getrandbits(16)
            scale <<= 16
            value = cosine_scaled(residue,scale)
            if value-1 >= 2*(prefix+1)-scale:
                return 1
            if value+1 <= 2*prefix-scale:
                return -1
    dirty_words = preparations = 0
    schedule = dict(ramsey_word_schedule(53,Fraction(1,8)))
    def contaminated_word():
        nonlocal dirty_words, preparations
        preparations += 1
        dirty = rng.randrange(8) == 0
        dirty_words += dirty
        j = rng.randrange(52)
        calls = {}
        def coin(t):
            calls[t] = calls.get(t,0)+1
            assert calls[t] <= schedule[t]
            if dirty:
                return _rational_sign(1,17,t)
            residue = (t*j) % 52
            assert residue % 4 == 0
            return honest_coin(residue//4)
        return coin
    assert recover_ramsey_order(53,2,contaminated_word,3,Fraction(1,8)) == 52
    assert 0 < dirty_words < preparations
    print(f"Verified {decoded} exact folded phase decodings including {tie_cases} tie cases. "
          f"Recovered order 12 from two nonprimitive phases, order 6 from {coins} raw coins "
          f"and order 52 with {dirty_words}/{preparations} whole words replaced.")


if __name__ == "__main__":
    _check()
