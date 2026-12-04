"""Learn a surrogate order for adaptive questions about one shared phase.

The true period r=ord_N(a) is hidden. Grid q_i and multiplier t_i define
an ordinary phase-estimation bin Y_i at t_i*j/r + beta_i. All probes use
the SAME uniform j mod r; given j their bin noises are independent.
Offsets beta_i can be supplied after training. Each binary question tests
whether a whole system of affine congruences on the raw bin record holds.
A row (c,z) asks sum_i c_i*(L/q_i)*Y_i = z modulo L=lcm(q_i). The next
system can depend on previous yes/no answers. Its rows, grids and number
of raw output bits can be large. The reader must be defined on all binary
histories it requests, deterministic, and stop after k questions.

For one leaf Fourier-expand each true system indicator by assigning
independent uniform multipliers mod L to its rows. For a false answer
use 1-I: choose either the constant or minus the indicator equally often
and multiply the weight by two. Products of characters are characters.
At combined frequency v_i modulo q_i each grid contributes a lag D_i:
v_i with probability 1-v_i/q_i and v_i-q_i otherwise. On averaging j,
the resulting term is a unit phase (from targets, offsets and signs)
times [r divides E], where E=sum_i t_i D_i. Thus the absolute discrepancy
of this leaf from period G, a multiple of r, is at most 2^f times the
chance of r|E but G not dividing E on its proposal, f its false answers.
For G=0 use the convention [0|E]=[E=0] (a continuous phase).

Propose true with probability 1/3 and false with probability 2/3 at
each node, independently of the phase. A leaf's proposal mass is
2^f/3^depth. Writing p_G for the total probability of the above missed
return, summing over leaves gives TV <= 3^k p_G/2, simultaneously over
all probe offsets. The tree may query a huge number of distinct rows,
while only the rows on the sampled path enter one proposal.

Training uses integer arithmetic only. Take the gcd G of all the nonzero
verified returns in independent proposals, or zero if none. Every trial
is consistent with the resulting G. Since |E|<=B=sum |t_i|(q_i-1),
there are at most B+1 possible gcds. For a fixed G with p_G>eta the
probability of consistency for T trials is at most exp(-eta*T); a union
bound handles selecting G after seeing the trials. One final phase j/G,
or j/(B+1) for G=0, generates the requested joint transcript. B+1 agrees
with continuous phase on the entire frequency box. No factorization of
G or N is used. This is a guarantee on reported answers; other raw-bin
queries can distinguish the surrogate.

For inverse error H and failure exponent f, O(3^k H(log(B+1)+f)) trials
suffice. Each uses one modular power and work polynomial in the listed
input sizes and query cost. Conditioned on successful training, each
simulated transcript is within 1/H in total variation; at most 2^-f
training runs fail that guarantee. Any nonzero trained gcd is itself a
verified order multiple. With k=O(log b), b=bit length of N, all costs
are polynomial for polynomial-size settings, H and f.
"""

from fractions import Fraction
from math import gcd
from random import SystemRandom

from known_phase import sample_phase_grid
from shared_phase_checksum import SharedPhaseChecksum


class PhasePredicates:
    """Train once, then sample binary answers jointly for the supplied reader."""

    def __init__(self, n, a, grids, powers, reader, max_questions,
                 inverse_error=8, failure_bits=12, rng=None):
        grids = tuple(grids)
        self.law = SharedPhaseChecksum(n,a,grids,powers,(0,)*len(grids))
        if (not all(isinstance(v,int) for v in (max_questions,inverse_error,failure_bits))
                or min(max_questions,failure_bits) < 0 or inverse_error < 1):
            raise ValueError("expected nonnegative depth and failure bits, positive inverse error")
        self.reader = reader
        self.depth = max_questions
        self.rng = SystemRandom() if rng is None else rng
        bound = sum(abs(t)*(q-1) for q,t in zip(grids,self.law.powers))
        # eta=1/(H*3^k) reserves half the TV budget for sampling.
        self.trials = (3**max_questions)*inverse_error*((bound+1).bit_length()+failure_bits)
        self.order_multiple = 0
        if bound and max_questions:
            for _ in range(self.trials):
                hit = self._proposal()
                if hit is not None:
                    self.order_multiple = gcd(self.order_multiple,hit)
                    if self.order_multiple == 1:
                        break
        self.period = self.order_multiple or bound+1
        self.precision = max(1,(2*max(1,len(grids))*inverse_error).bit_length())

    def _question(self, history):
        if len(history) >= self.depth:
            return None
        system = self.reader(tuple(history))
        if system is None:
            return None
        rows = []
        for coefficients, target in system:
            row = tuple(coefficients)
            if (len(row) != len(self.law.grids) or not isinstance(target,int)
                    or not all(isinstance(c,int) for c in row)):
                raise ValueError("expected an integer target and one integer per grid")
            rows.append((row,target))
        return rows

    def _proposal(self):
        freqs = [0]*len(self.law.grids)
        history = []
        while (system := self._question(history)) is not None:
            yes = self.rng.randrange(3) == 0
            history.append(yes)
            if yes or self.rng.getrandbits(1):
                for row,_ in system:
                    multiplier = self.rng.randrange(self.law.period)
                    for i,(q,c) in enumerate(zip(self.law.grids,row)):
                        freqs[i] = (freqs[i]+multiplier*c) % q
        return self.law.residue_trial(freqs,self.rng)[1]

    def transcript(self, bins):
        if len(bins) != len(self.law.grids):
            raise ValueError("expected one bin per control")
        L = self.law.period
        values = [(L//q)*y for q,y in zip(self.law.grids,bins)]
        history = []
        while (system := self._question(history)) is not None:
            history.append(all((sum(c*y for c,y in zip(row,values))-z)%L == 0
                               for row,z in system))
        return tuple(history)

    def sample(self, offsets=None):
        offsets = (0,)*len(self.law.grids) if offsets is None else tuple(offsets)
        if len(offsets) != len(self.law.grids):
            raise ValueError("expected one rational offset per grid")
        theta = Fraction(self.rng.randrange(self.period),self.period)
        bins = []
        for q,t,beta in zip(self.law.grids,self.law.powers,offsets):
            phase = t*theta+Fraction(beta)
            bins.append(sample_phase_grid(phase.numerator,phase.denominator,q,
                                          self.precision,self.rng))
        return self.transcript(bins)


if __name__ == "__main__":
    from cmath import exp
    from itertools import product
    from math import tau
    from random import Random

    def equality(_):
        return [((1,-1),0)]

    # Both controls see 3*j/5. Returns are +-15, so at period 15
    # the surrogate matches even the raw readouts without learning r=5.
    example = PhasePredicates(11,3,(5,5),(3,3),equality,1,rng=Random(12))
    assert example.order_multiple == 15
    assert all(example.sample() == (True,) for _ in range(80))

    def reader(history):
        if not history:
            return [((1,2,-1),0)]
        if history == (True,):
            return [((0,1,0),2), ((1,0,0),0)]
        return [((0,1,1),3)]

    grids, times = (3,4,6), (1,-3,5)
    model = PhasePredicates(35,3,grids,times,reader,2,rng=Random(14))
    order = next(d for d in range(1,35) if pow(3,d,35)==1)
    def distribution(period, offsets):
        out = {}
        for j in range(period):
            probs = [[abs(sum(exp(1j*tau*x*(t*j/period+beta-y/q))
                              for x in range(q))/q)**2 for y in range(q)]
                     for q,t,beta in zip(grids,times,offsets)]
            for y in product(*(range(q) for q in grids)):
                leaf = model.transcript(y)
                probability = probs[0][y[0]]*probs[1][y[1]]*probs[2][y[2]]/period
                out[leaf] = out.get(leaf,0)+probability
        return out

    for offsets in [(0,0,0),(Fraction(1,7),Fraction(-3,11),Fraction(4,9))]:
        target, actual = distribution(order,offsets), distribution(model.period,offsets)
        assert sum(abs(target[s]-actual[s]) for s in target)/2 < 1e-10
        assert model.sample(offsets) in target
    print(f"Verified adaptive affine tests at two phase settings and surrogate period {example.period} for true order 5.")
