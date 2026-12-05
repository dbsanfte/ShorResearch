# Shor’s algorithm and classical order finding

Shor’s factoring algorithm uses interference to learn the **order** of a number $a$ modulo $N$ — the smallest positive $r$ for which $a^r \equiv 1 \pmod N$. This repository asks whether a classical computer can extract the same information from a compact formula in time polynomial in the number of bits of $N$.

The Lean proofs establish identities that encode the order. The Python experiments show how to recover it given particular measurements and what those measurements cost to compute. Finding an efficient classical way to obtain them for arbitrary inputs remains open.

## See the interference for 15

The powers of 2 modulo 15 repeat as $1,2,4,8,1,\ldots$. Among the exponents from 0 through 15, the ones that give remainder 1 are **0, 4, 8, and 12**. Open the demo locally and switch between **1/16** and **1/4** turn per exponent step. At 1/16, the four arrows point in four directions and cancel. At 1/4, each four-step gap is a full turn, so all four arrows line up. [Interactive demo](fourier-interference.html)

You can write that sum of arrows compactly. At frequency $k/16$, set $z=e^{2\pi i k/16}$. The unnormalized sum is

$$
1+z^4+z^8+z^{12}=(1+z^4)(1+z^8).
$$

On this grid the only surviving bins are $k=0,4,8,12$. A sample at $k=4$ gives $4/16=1/4$, whose denominator reveals the period. That supplies both factors, since $\gcd(2^2-1,15)=3$ and $\gcd(2^2+1,15)=5$. The demo starts with the four repeating positions already selected. The research question is how to produce an informative sample when those positions are unknown.

## What the experiments establish

**A single coefficient can encode the order.** Over a finite field of size $Q$ coprime to $N$, consider $Y-tY^Q=X$ modulo $X^N-1$. For a scalar $t$ giving a unique solution, the coefficient of $X$ in $Y$ is $1/(1-t^r)$, where $r$ is the order of $Q$ modulo $N$. The reduction reads that same coefficient position for several fields and scalars to recover an order and factor integers. Its reference evaluator walks the modular orbit. A classical polynomial-time evaluator for those queries would give a randomized polynomial-time factoring algorithm. [Coefficient experiment](first_coefficient_order.py) · [Lean proof of the inverse on a cycle](ShorResearch/TwistedCycleInverse.lean)

**Local periods can be cheaper to find.** For an odd $N$ and a base $a$ coprime to $N$, the block search tests many exponents together to find the first $s>0$ with $\gcd(a^s-1,N)>1$. For $a=4$ and $N=404797$, it finds period 281 modulo 563. Repeating on the remaining factor, 719, gives period 359. Their least common multiple is the global period, 100879. The search starts from $N$ and $a$ alone. Its cost still grows with the local periods. [Block search](interval_projection.py) · [Lean proof of the block test](ShorResearch/IntervalProjection.lean)

For repeated prime factors, the search returns a divisor $D$ containing the full prime powers whose primes have local period $s$. The odd-prime lifting formula gives their combined period as $sD/\gcd(D,a^s-1)$. Removing each such divisor and taking the least common multiple combines the results.

**Classical barriers formalized in Lean.** Beyond the positive encodings and reductions, the 69 modules imported by [ShorResearch.lean](ShorResearch.lean) prove structural obstructions across classical routes to order finding and factoring—including $\Omega(\sqrt{n})$ sum-of-squares and NPA hierarchy lower bounds ([SqrtDegreeSosAndNpaBarriers.lean](ShorResearch/SqrtDegreeSosAndNpaBarriers.lean)), sub-$10m$ and sub-$6n$ multiplication/factoring wire-count ceilings alongside linear lower bounds ([SubTenWireAndPermanentSignBarriers.lean](ShorResearch/SubTenWireAndPermanentSignBarriers.lean)), scattered QFT readout phase transitions ([ReadoutPhaseTransition.lean](ShorResearch/ReadoutPhaseTransition.lean)), stabilizer-rank and Gowers $U^3$-norm quantum magic identities ([QuantumMagicAndXorEnergyBarriers.lean](ShorResearch/QuantumMagicAndXorEnergyBarriers.lean)), DQC1/IQP trace-twist and Parseval–$\ell^1$ barriers ([Dqc1TraceTwistAndParsevalBarriers.lean](ShorResearch/Dqc1TraceTwistAndParsevalBarriers.lean)), and class-group/Selmer obstructions ([ClassGroupAndSelmerBarriers.lean](ShorResearch/ClassGroupAndSelmerBarriers.lean)).

## Run the experiments

From the repository root, run these self-checks with Python 3.10 or newer.

```sh
python3 odd_cycle_resolvent.py             # Check how the sign of a trace reveals an odd period
python3 first_coefficient_order.py         # Recover orders using the reference coefficient evaluator
python3 interval_projection.py             # Find local orders and verify the resulting factors
python3 wave11_and_12_classical_barriers.py # Verify barrier identities from Waves 11–12
python3 wave13_and_14_classical_barriers.py # Verify barrier identities from Waves 13–14
```

These commands use only the Python standard library. The separate interval-product experiment can use `python-flint` for faster polynomial arithmetic. [Interval-product implementation](block_factorial.py)

## Build the Lean proofs

With Elan installed, run the following from the repository root. The first command downloads prebuilt Mathlib imports. The remaining commands build every module in `ShorResearch/` with warnings as errors, run the linters and axiom audit, and re-verify the umbrella module at kernel trust level 0. [Elan installation](https://lean-lang.org/install/)

```sh
awk '/^import Mathlib/ { print $2 }' ShorResearch.lean ShorResearch/*.lean | sort -u | xargs lake exe cache get
lake build --wfail
lake lint
lake test
lake env lean --trust=0 -DwarningAsError=true ShorResearch.lean
```

The repository pins Lean and Mathlib. GitHub Actions runs the same build and audit on pushes and pull requests. [Lean toolchain](lean-toolchain) · [Dependency revisions](lake-manifest.json) · [CI runs](https://github.com/dbsanfte/ShorResearch/actions/workflows/lean.yml)
