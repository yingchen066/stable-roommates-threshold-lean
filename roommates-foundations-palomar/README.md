# Foundational Lean lemmas for approximate stable roommates

This independent Palomar project packages ten declarations from [Formal Conjectures PR #8616](https://github.com/google-deepmind/formal-conjectures/pull/8616), using its [exact source snapshot](https://github.com/yingchen066/formal-conjectures/blob/60653d1dc7a8f352ec716cf631b7035a105cd41d/FormalConjecturesForMathlib/Combinatorics/Roommates.lean). It does not change the companion research record PALOMAR-2026-11-29-000018.

- Monotonicity of the universal threshold and the complete-market ceil-half upper bound.
- Existence of a stable matching at threshold k for finite acceptability graphs when neighbor ranks are positive and self ranks are at most 2k.
- Individual exact values K(0) = 1, K(3) = K(4) = 2, and K(5) = K(6) = 3.
- A general lower bound from a profile with no k-stable matching, and a concrete five-agent profile with no 2-stable matching.

The matching and rank-improvement definitions and the complete-market upper bound and small thresholds are based on Angelo Fanelli and Luca Moscardelli, [*Approximately Stable Matching*](https://doi.org/10.3233/FAIA251234), ECAI 2025. The positive-neighbor-rank hypothesis and rank bound in the general-graph result are explicit, and no broader threshold formula is claimed.

`Solution.lean` adapts the pinned PR proof file and preserves its Apache-2.0 notice, with one mechanical Lean v4.36.0 migration (`dif_neg` → `dite_eq_right`). To make the statement independent of proof bodies, both modules define the threshold by a conditional `Nat.find`. Solution proves this equals the source definition for every market size. The compared hypotheses and conclusions are preserved. The standalone verifier pins Lean/Mathlib v4.36.0 for Palomar's current comparator requirement. `Challenge.lean` does not import the solution; it reproduces the relevant definitions and signatures and leaves holes only in the ten targets. The theorem inventory is in `comparator.json`.

## Local checks

```sh
lake exe cache get
lake --wfail build Solution
lake build Challenge       # ten expected “uses sorry” warnings
lake env lean Audit.lean   # the compared proof dependencies
```

Palomar's separate comparator and registration status must be checked before citing this package as a registered result.
