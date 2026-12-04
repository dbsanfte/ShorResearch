"""Classical exact coins and unbiased interval estimates for QPE checksums.

Fix a unit a modulo N, of unknown order r. Multiple phase-estimation probes
of the SAME orbit use control sizes q_i>=1 and powers t_i (signed integers).
Their joint law draws one J uniform modulo r. Given J, independently draw
y_i on each q_i-grid with probabilities

    |sum_(0<=x<q_i) exp(2*pi*i*x*(t_i*J/r-y_i/q_i))/q_i|^2.

For L a common multiple of the q_i, and public integer weights c_i, compute
the law of a global checksum C=sum_i c_i*(L/q_i)*y_i mod L. The code
estimates interval probabilities without constructing the individual bins.

For frequency v, set nu_i=v*c_i mod q_i. Draw D_i=nu_i-q_i with probability
nu_i/q_i, and D_i=nu_i otherwise, independently. Let E=sum_i t_i D_i.
Then E[exp(2*pi*i*v*C/L)] = Pr[a^E=1 mod N], a real number. Indeed,
expanding each squared amplitude gives D_i=x_i-x'_i. Summing over each
bin enforces D_i=nu_i mod q_i. Exactly q_i-nu_i of the q_i remaining
pairs have difference nu_i. Averaging over J enforces r|E. For continuous
uniform J/r the same calculation enforces E=0 instead. In particular a
uniform frequency gives an EXACT classical coin for C=0 by orthogonality.
More generally, for rows b_ji of characters on the product of bin grids,
the indicator that every row phase sum_i b_ji*y_i/q_i is an integer equals
the average of the product characters over independent uniform row
multipliers modulo L. This gives an exact Bernoulli sample of their joint
zero event, even when some rows are redundant.

For a cyclic interval I, let fhat(v)=sum_(s in I) exp(-2*pi*i*v*s/L)/L.
The probability of I is sum_v Re fhat(v) Pr[r|E]. Choose uniformly one of
S=1+bit_length(floor(L/2)) frequency shells (zero, then positive circular
distances in dyadic bands), then a uniform member v of that shell of size m.
The geometric series gives |m*fhat(v)|<=1: at distance d>0 use
1/(L*sin(pi*d/L))<=1/(2d) and m<=2*2^floor(log2 d). The zero bound is
|I|/L. Given a hit, generate a signed coin of mean m*Re fhat(v). Multiplying
its outcome by S gives an integer estimator bounded by S with EXACT mean
Pr[C in I]. Each nonzero hit is a verified order multiple. If the interval
probability differs from that for a continuous shared phase by epsilon,
one shell trial returns a nonzero witness with probability >=epsilon/S.
One shell proposal works for every interval.

The signed coin compares a uniform random real against a successively
refined two-sided interval using only integer arithmetic. For scaling
V=2^b, _Grid.weight has error <=1/V after division by V, by its fixed-point
sine/cosine bounds (interval_fourier_search.py). The probability of an
undecided comparison is O(1/V). Thus expected bit complexity is polynomial
in the input bit lengths, including for data exactly at a dyadic tie.
Independent estimates have additive error eta with failure <=delta using
ceil(2*S^2*log(2/delta)/eta^2) trials by Hoeffding. The zero-checksum
coin and the witness test require no trigonometric computation.
"""

from fractions import Fraction
from math import gcd, lcm
from random import SystemRandom

from interval_fourier_search import _Grid, _shells


class SharedPhaseChecksum:
    """An additive checksum of arbitrary fixed QPE grids sharing one phase."""

    def __init__(self, modulus, base, grids, powers, weights, checksum_modulus=None):
        self.grids, self.powers, self.weights = tuple(grids), tuple(powers), tuple(weights)
        if not len(self.grids) == len(self.powers) == len(self.weights):
            raise ValueError("grids, powers and weights must have equal length")
        if (not all(isinstance(x, int) for x in
                    (modulus, base, *self.grids, *self.powers, *self.weights))
                or modulus < 2 or gcd(base, modulus) != 1 or any(q < 1 for q in self.grids)):
            raise ValueError("expected a modular unit, positive grids and integer parameters")
        if checksum_modulus is None:
            checksum_modulus = lcm(*self.grids)
        if (not isinstance(checksum_modulus, int) or checksum_modulus < 1
                or any(checksum_modulus % q for q in self.grids)):
            raise ValueError("the checksum modulus must be a positive common multiple")
        self.modulus, self.base = modulus, base % modulus
        self.period = checksum_modulus
        self.shells = _shells(self.period)

    def character_trial(self, frequency, rng=None):
        """Return (Boolean character estimate, verified nonzero multiple or None)."""
        if not isinstance(frequency, int):
            raise ValueError("expected an integer frequency")
        residues = [frequency*weight % q for weight,q in zip(self.weights,self.grids)]
        return self.residue_trial(residues, rng)

    def residue_trial(self, frequencies, rng=None):
        """An exact character coin at any frequency vector on the product of bin grids."""
        frequencies = tuple(frequencies)
        if len(frequencies) != len(self.grids) or not all(isinstance(v,int) for v in frequencies):
            raise ValueError("expected one integer frequency per grid")
        rng = SystemRandom() if rng is None else rng
        exponent = 0
        for q, power, frequency in zip(self.grids, self.powers, frequencies):
            lag = frequency % q
            if lag and rng.randrange(q) < lag:
                lag -= q
            exponent += power*lag
        if exponent == 0:
            return True, None
        multiple = abs(exponent)
        if pow(self.base, multiple, self.modulus) == 1:
            return True, multiple
        return False, None

    def zero_trial(self, rng=None):
        """An exact Bernoulli sample of the event C=0, with any available witness."""
        rng = SystemRandom() if rng is None else rng
        return self.character_trial(rng.randrange(self.period), rng)

    def joint_zero_trial(self, rows, rng=None):
        """An exact coin that every row b satisfies sum_i b_i*y_i/q_i = 0 mod 1."""
        rng = SystemRandom() if rng is None else rng
        frequencies = [0]*len(self.grids)
        for row in rows:
            row = tuple(row)
            if len(row) != len(self.grids) or not all(isinstance(v,int) for v in row):
                raise ValueError("expected one integer weight per grid in each row")
            multiplier = rng.randrange(self.period)
            for i,(value,q) in enumerate(zip(row,self.grids)):
                frequencies[i] = (frequencies[i] + multiplier*value) % q
        return self.residue_trial(frequencies,rng)

    def _draw_shell(self, rng):
        low, high, size = rng.choice(self.shells)
        index = rng.randrange(size)
        positive = high - low + 1
        frequency = low + index if index < positive else self.period - (low + index - positive)
        return frequency, size

    def witness_trial(self, rng=None):
        """Return an order witness with probability >= any interval bias divided by S."""
        rng = SystemRandom() if rng is None else rng
        frequency, _ = self._draw_shell(rng)
        return self.character_trial(frequency, rng)[1]

    def _interval_sign(self, start, length, frequency, size, rng):
        if frequency == 0:
            return 1 if rng.randrange(2*self.period) < self.period+length else -1
        prefix = 0
        scale = 1
        while True:
            prefix = (prefix << 4) + rng.getrandbits(4)
            scale <<= 4
            grid = _Grid(self.period, scale, 1)
            weight = grid.weight(start, start+length, frequency, size)
            if weight-1 >= 2*(prefix+1)-scale:
                return 1
            if weight+1 <= 2*prefix-scale:
                return -1

    def interval_trial(self, start, length, rng=None):
        """Return (unbiased signed integer for Pr[C in [start,start+length)), witness)."""
        if not isinstance(start, int) or not isinstance(length, int) or not 0 <= length <= self.period:
            raise ValueError("expected integer start and interval length between zero and the modulus")
        if length == 0 or length == self.period:
            return int(length == self.period), None
        rng = SystemRandom() if rng is None else rng
        frequency, size = self._draw_shell(rng)
        hit, witness = self.character_trial(frequency, rng)
        if not hit:
            return 0, None
        sign = self._interval_sign(start % self.period, length, frequency, size, rng)
        return len(self.shells)*sign, witness

    def estimate_interval(self, start, length, trials, rng=None):
        """Return the unclipped rational sample mean and the first verified witness."""
        if not isinstance(trials, int) or trials < 1:
            raise ValueError("expected a positive integer number of trials")
        rng = SystemRandom() if rng is None else rng
        total, first = 0, None
        for _ in range(trials):
            signed, witness = self.interval_trial(start, length, rng)
            total += signed
            if first is None:
                first = witness
        return Fraction(total, trials), first


def _check():
    from cmath import exp
    from itertools import product
    from math import pi, prod
    from random import Random

    def phase(turns):
        return exp(2j*pi*turns)

    # Verify every characteristic using direct full-grid QPE probabilities
    # on these examples, including negative powers, grid one, base of order
    # one, non-surjective checksum and nonminimal common modulus.
    checks = 0
    for n, a, grids, powers, weights, period in (
        (11,3,(5,5),(1,1),(1,-1),5),
        (11,3,(3,4),(1,2),(2,-1),12),
        (15,2,(2,3,4),(-1,0,3),(3,-2,4),24),
        (9,1,(1,3),(4,2),(4,2),3),
        (5,2,(),(),(),1),
    ):
        readout = SharedPhaseChecksum(n,a,grids,powers,weights,period)
        order = next(r for r in range(1,n) if pow(a,r,n) == 1)
        bins = [0.0]*period
        for j in range(order):
            for ys in product(*(range(q) for q in grids)):
                probability = 1/order
                for q,t,y in zip(grids,powers,ys):
                    probability *= abs(sum(phase(x*(t*j/order-y/q)) for x in range(q))/q)**2
                idx = sum(c*(period//q)*y for c,q,y in zip(weights,grids,ys)) % period
                bins[idx] += probability
        assert abs(sum(bins)-1) < 1e-10
        characters = []
        for v in range(period):
            nus = [v*c%q for c,q in zip(weights,grids)]
            exact = Fraction()
            for wrap in product((0,1), repeat=len(grids)):
                exponent = sum(t*(nu-w*q) for t,nu,w,q in zip(powers,nus,wrap,grids))
                if pow(a,abs(exponent),n) == 1:
                    exact += prod(Fraction(nu if w else q-nu,q)
                                  for nu,w,q in zip(nus,wrap,grids))
            observed = sum(probability*phase(v*y/period) for y,probability in enumerate(bins))
            assert abs(observed-float(exact)) < 1e-10
            characters.append(exact)
            checks += 1
        assert abs(float(sum(characters)/period)-bins[0]) < 1e-10
        for start in range(period):
            for length in range(period+1):
                interval = [(start+s)%period for s in range(length)]
                reconstructed = sum(float(characters[v])*sum(phase(-v*y/period).real
                                    for y in interval)/period for v in range(period))
                assert abs(reconstructed-sum(bins[y] for y in interval)) < 1e-9

    # For shared J/5 measured twice on five bins, exact cancellation gives
    # C=Y1-Y2=0 always. Independent phases would agree only one time in five.
    repeated = SharedPhaseChecksum(11,3,(5,5),(1,1),(1,-1))
    rng = Random(1707)
    hits = [repeated.zero_trial(rng) for _ in range(100)]
    assert all(hit for hit, _ in hits) and any(witness == 5 for _, witness in hits)
    assert all(repeated.joint_zero_trial(((1,-1),(2,-2)),rng)[0] for _ in range(100))
    assert repeated.joint_zero_trial([],rng) == (True,None)
    estimate, witness = repeated.estimate_interval(4,2,5000,rng)
    assert abs(estimate-1) < Fraction(1,10) and witness == 5
    print(f"Verified {checks} full-grid character identities and all cyclic intervals on five "
          f"examples. All 100 exact equality trials succeeded on the correlated pair. "
          f"The signed interval estimate was {estimate}, with verified order multiple {witness}.")


if __name__ == "__main__":
    _check()
