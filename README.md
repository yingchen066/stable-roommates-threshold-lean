# Phase Transition and Tight Asymptotic Bounds for Approximate Stable Roommates

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.34.0--rc2-blue)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-verified-brightgreen)](https://github.com/leanprover-community/mathlib4)
[![License](https://img.shields.io/badge/License-Apache_2.0-lightgrey.svg)](LICENSE)

**Author:** Ying Chen (Independent Researcher, Wuhan, China; ORCID: [0009-0006-1483-7524](https://orcid.org/0009-0006-1483-7524))

This repository contains the complete, `sorry`-free **Lean 4 / Mathlib** formalization (~3,640 lines) and companion manuscript resolving open problems on universal rank-improvement stability thresholds in the **Approximate Stable Roommates Problem**, posed by A. Fanelli and L. Moscardelli (*"Approximately Stable Matching"*, ECAI 2025, `doi:10.3233/FAIA251234`, Section 5, p. 3589) and formalized in Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjecturesForMathlib/Combinatorics/Roommates.lean`).

---

## Main Formally Verified Results

Let $K(N)$ (`Roommates.stabilityThreshold N`) denote the minimum positive integer $k \ge 1$ such that every complete strict preference profile on $N$ agents admits a $k$-stable matching (where a pair $\{i, j\}$ is $k$-blocking for $\mu$ if both agents improve their 1-based partner ranks by at least $k$, with being single ranked $N$). Every core definition in [`StableRoommatesThreshold/Basic.lean`](StableRoommatesThreshold/Basic.lean) matches `FormalConjecturesForMathlib/Combinatorics/Roommates.lean` verbatim.

1. **Universal Monotonicity (`Roommates.stabilityThreshold_mono`)**:
   $$\forall\, 0 \le m \le n,\qquad K(m) \le K(n),$$
   proved via a universal-bottom dummy-agent embedding (`CompleteProfile.appendDummy`) and single-redirected involutive matching projection (`Matching.restrictDummy`).

2. **General Graph Degree Bound & Complete-Market Upper Bound (`Roommates.exists_isKStable_of_self_rank_le`, `Roommates.stabilityThreshold_le_ceil_half`)**:
   On any finite acceptability graph $G$, if every single agent $i$ has self-rank $\operatorname{rank}_i(i) \le 2k$, a static maximal matching in the mutual top-$k$ subgraph is $k$-stable. In particular, $K(N) \le \lceil N/2 \rceil = \lfloor (N+1)/2 \rfloor$ for all $N \ge 1$.

3. **Closing the $\Omega(\sqrt{N})$ Gap: Optimal $\frac{N}{2} + O(1)$ Sandwich (`Roommates.not_isKStable_circulantTournamentProfile`, `Roommates.stabilityThreshold_sandwich_of_seven_le`)**:
   Fanelli and Moscardelli constructed profiles without $k$-stable matchings of quadratic size $2k^2 - k$ (for odd $k$) and $6k^2 - 4k$ (for even $k$), leaving a wide gap between $\Omega(\sqrt{N})$ and $\lceil N/2 \rceil$. We construct an explicit circulant-tournament-plus-three-cycle profile (`circulantTournamentProfile k`) on $N = 2k + 3$ agents for **every** integer $k \ge 2$ admitting no $k$-stable matching. Combined with monotonicity, this establishes for **all** $N \ge 7$:
   $$\left\lfloor \frac{N - 1}{2} \right\rfloor \le K(N) \le \left\lfloor \frac{N + 1}{2} \right\rfloor, \qquad \lim_{N \to \infty} \frac{K(N)}{N} = \frac{1}{2}.$$

4. **Phase Transition at $N = 7$ Disproving Universal $\lceil N/2 \rceil$ Tightness (`Roommates.exists_threeStable_seven`, `Roommates.stabilityThreshold_seven`, `Roommates.not_forall_three_le_stabilityThreshold_eq_ceil_half`)**:
   Exhaustive search up to $N = 6$ gives $K(1..6) = 1, 1, 2, 2, 3, 3 = \lceil N/2 \rceil$. Without brute-force enumeration of the $(6!)^7 \approx 1.0 \times 10^{20}$ profiles on $7$ agents, we give a pure structural five-move surgical proof that **every** $7$-agent profile admits a $3$-stable matching:
   $$K(7) = 3 < 4 = \lceil 7/2 \rceil,$$
   exhibiting an unexpected plateau $K(5) = K(6) = K(7) = 3$ (`Roommates.stabilityThreshold_exact_le_seven`) and disproving universal tightness $K(N) = \lceil N/2 \rceil$ ($N \ge 3$) at the first unexplored market size.

5. **Strict Separation of Static Existence vs. Dynamic Convergence (`Roommates.exists_cyclic_kDynamics`, `Roommates.separation_existence_vs_convergence_seven`)**:
   For every $N \ge 5$, there exists an $N$-agent profile admitting a periodic $3$-cycle $m_0 \to m_1 \to m_2 \to m_0$ of $\lfloor (N - 1)/2 \rfloor$-blocking moves. At $(N, k) = (7, 3)$, static $3$-stable matchings always exist whereas $3$-blocking dynamics can cycle indefinitely.

6. **Exact Universal Threshold on Odd Cycles (`Roommates.oddCycle_universal_threshold_two`)**:
   On every odd cycle acceptability graph $C_{2m+1}$ ($m \ge 1$), every neighbor ranking admits a $2$-stable matching while the strict cyclic ranking (`cyclicCycleRank`) admits no $1$-stable matching, proving $K(C_{2m+1}) = 2$.

---

## Repository Structure

| File | Lines | Contents |
|---|---:|---|
| `StableRoommatesThreshold/Basic.lean` | 298 | Core definitions verbatim-compatible with `formal-conjectures` (`Matching`, `IsKStable`, `CompleteProfile`, `stabilityThreshold`) and foundational lemmas |
| `StableRoommatesThreshold/Monotonicity.lean` | 369 | Dummy-agent embedding, `stabilityThreshold_mono`, `exists_isKStable_of_self_rank_le`, `stabilityThreshold_le_ceil_half`, exact values $K(0..6)$ |
| `StableRoommatesThreshold/CirculantLowerBound.lean` | 529 | `circulantTournamentProfile`, `not_isKStable_circulantTournamentProfile`, `stabilityThreshold_ge_of_seven_le` |
| `StableRoommatesThreshold/UpperBoundSeven.lean` | 1,945 | Symbolic-dimension `SevenCounterexampleCtx`, five-move surgical proof of `exists_threeStable_seven` and `stabilityThreshold_seven` |
| `StableRoommatesThreshold/DynamicsAndTopology.lean` | 331 | `Matching.blockingMove`, `exists_cyclic_kDynamics`, `cycleGraph_exists_twoStable`, `oddCycle_not_oneStable` |
| `StableRoommatesThreshold/MainTheorem.lean` | 126 | Master theorem interfaces (`stabilityThreshold_exact_le_seven`, `stabilityThreshold_sandwich_of_seven_le`, `separation_existence_vs_convergence_seven`, `oddCycle_universal_threshold_two`) |
| `StableRoommatesThreshold/AxiomAudit.lean` | 28 | `#print axioms` verification for all 13 flagship theorems |
| `AXIOM_AUDIT.log` | 15 | Output of `lake env lean StableRoommatesThreshold/AxiomAudit.lean` |
| `paper/main.tex`, `paper/main.pdf` | — | Self-contained manuscript (LaTeX source and compiled PDF) |

---

## Building and Auditing the Proofs

Prerequisites: [`elan`](https://github.com/leanprover/elan) with Lean toolchain `leanprover/lean4:v4.34.0-rc2`.

```bash
lake exe cache get   # optional: download precompiled Mathlib oleans
lake build
lake env lean StableRoommatesThreshold/AxiomAudit.lean
```

Every main theorem depends exclusively on Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`, with **zero** `sorryAx`, **zero** custom axioms, and **zero** `Lean.ofReduceBool` (`native_decide`).

---

## Citation & Archival Record

- **GitHub Repository:** <https://github.com/yingchen066/stable-roommates-threshold-lean>
- **Zenodo Permanent Archive:** [10.5281/zenodo.24593322](https://doi.org/10.5281/zenodo.24593322)
- **License:** Apache License 2.0 (see [`LICENSE`](LICENSE))
