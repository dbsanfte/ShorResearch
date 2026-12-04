# Shor explainer

This repository explores whether a classical algorithm can efficiently extract period information from the compact expressions behind Shor’s algorithm. The Lean modules prove individual mathematical identities. The Python experiments implement candidate methods and test conditional reductions. A polynomial-time classical algorithm for general integer factorization remains an open goal.

## Build the Lean proofs

With [Elan](https://lean-lang.org/install/) installed, run the following from the repository root.

```sh
awk '/^import Mathlib/ { print $2 }' ShorResearch/*.lean | sort -u | xargs lake exe cache get
lake build
```

The first command downloads prebuilt Mathlib dependencies. The default Lake target builds every proof module under `ShorResearch/`. Lean and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`. GitHub Actions runs the build on pushes and pull requests.

## Explore the experiments

- Open [fourier-interference.html](fourier-interference.html) in a browser to explore interference in the factoring example.
- Run `python3 odd_cycle_resolvent.py` to check how the sign of a trace encodes an odd period. The related Lean lemmas are in [OddCycleResolvent.lean](ShorResearch/OddCycleResolvent.lean).
- Run `python3 first_coefficient_order.py` to see how a single coefficient can encode a modular order. Its reference evaluator walks the orbit, so its cost grows with the period.
- Run `python3 interval_projection.py` for a classical search that tests blocks of exponents together to find a period modulo a prime divisor.

The Python experiments use Python 3.10 or newer. The optional `python-flint` package accelerates `block_factorial.py`.

## Where the period search stands

The first coefficient studied in `first_coefficient_order.py` equals $1/(1-t^r)$ for a nonsingular twist $t$, where $r$ is the modular order. This gives a compact formula. Evaluating it efficiently when $r$ is unknown is the unresolved step.

One route uses the block search in `interval_projection.py`. For an odd modulus $N$ and a unit $a$, it finds the least $s>0$ with $\gcd(a^s-1,N)>1$. It also returns the divisor $D$ containing the full prime powers of $N$ whose primes have local period $s$. Those prime powers together have period $s\,D/\gcd(D,a^s-1)$ by the odd-prime lifting formula. Repeating on $N/D$ and taking the least common multiple recovers the global period. For $a=4$ and $N=404797$, the two searches find periods 281 and 359, giving global period 100879. The search cost still depends on the sizes of the local periods, which can be large relative to the input bit length.
