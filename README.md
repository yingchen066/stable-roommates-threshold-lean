# Phase Transition and Tight Asymptotic Bounds for Approximate Stable Roommates

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0-blue)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-brightgreen)](https://github.com/leanprover-community/mathlib4)
[![License](https://img.shields.io/badge/License-Apache_2.0-lightgrey.svg)](LICENSE)

**Author:** Ying Chen (Independent Researcher, Wuhan, China; ORCID: [0009-0006-1483-7524](https://orcid.org/0009-0006-1483-7524))

This repository contains the complete, `sorry`-free **Lean 4 / Mathlib** formalization (~8,640 lines) and updated `v1.1` companion manuscript (`paper/main.pdf`, extending the initial `v1.0` $N \le 7$ Zenodo release [`10.5281/zenodo.24593322`](https://doi.org/10.5281/zenodo.24593322) through $N = 10$) resolving open problems on universal rank-improvement stability thresholds in the **Approximate Stable Roommates Problem**, posed by A. Fanelli and L. Moscardelli (*"Approximately Stable Matching"*, ECAI 2025, `doi:10.3233/FAIA251234`, Section 5, p. 3589) and formalized in Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjecturesForMathlib/Combinatorics/Roommates.lean`).

---

## Main Formally Verified Results

Let $K(N)$ (`Roommates.stabilityThreshold N`) denote the minimum positive integer $k \ge 1$ such that every complete strict preference profile on $N$ agents admits a $k$-stable matching (where a pair $\{i, j\}$ is $k$-blocking for $\mu$ if both agents improve their 1-based partner ranks by at least $k$, with being single ranked $N$). Every core definition in [`StableRoommatesThreshold/Basic.lean`](StableRoommatesThreshold/Basic.lean) matches `FormalConjecturesForMathlib/Combinatorics/Roommates.lean` verbatim, and [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) expose a standalone Mathlib-only Palomar verification surface.

1. **Universal Monotonicity (`Roommates.stabilityThreshold_mono`)**:
   $$\forall\, 0 \le m \le n,\qquad K(m) \le K(n),$$
   proved via a universal-bottom dummy-agent embedding (`CompleteProfile.appendDummy`) and single-redirected involutive matching projection (`Matching.restrictDummy`).

2. **General Graph Degree Bound & Complete-Market Upper Bound (`Roommates.exists_isKStable_of_self_rank_le`, `Roommates.stabilityThreshold_le_ceil_half`)**:
   On any finite acceptability graph $G$, if every single agent $i$ has self-rank $\operatorname{rank}_i(i) \le 2k$, a static maximal matching in the mutual top-$k$ subgraph is $k$-stable. In particular, $K(N) \le \lceil N/2 \rceil = \lfloor (N+1)/2 \rfloor$ for all $N \ge 1$.

3. **Closing the $\Omega(\sqrt{N})$ Gap: Optimal $\frac{N}{2} + O(1)$ Sandwich (`Roommates.not_isKStable_circulantTournamentProfile`, `Roommates.stabilityThreshold_sandwich_of_seven_le`)**:
   Fanelli and Moscardelli constructed profiles without $k$-stable matchings of quadratic size $2k^2 - k$ (for odd $k$) and $6k^2 - 4k$ (for even $k$), leaving a wide gap between $\Omega(\sqrt{N})$ and $\lceil N/2 \rceil$. We construct an explicit circulant-tournament-plus-three-cycle profile (`circulantTournamentProfile k`) on $N = 2k + 3$ agents for **every** integer $k \ge 2$ admitting no $k$-stable matching. Combined with monotonicity, this establishes for **all** $N \ge 7$:
   $$\left\lfloor \frac{N - 1}{2} \right\rfloor \le K(N) \le \left\lfloor \frac{N + 1}{2} \right\rfloor, \qquad \lim_{N \to \infty} \frac{K(N)}{N} = \frac{1}{2}.$$

4. **Exact Thresholds up to $N = 10$ & Disproof of Universal $\lceil N/2 \rceil$ Tightness (`Roommates.stabilityThreshold_exact_le_ten`, `Roommates.not_forall_three_le_stabilityThreshold_eq_ceil_half`)**:
   Exhaustive search up to $N = 6$ gives $K(1..6) = 1, 1, 2, 2, 3, 3 = \lceil N/2 \rceil$. Without brute-force enumeration, we give pure structural surgical proofs establishing:
   $$K(0..10) = 1,\, 1,\, 1,\, 2,\, 2,\, 3,\, 3,\, 3,\, 3,\, 4,\, 4,$$
   including both the odd phase transition $K(7) = 3 < 4 = \lceil 7/2 \rceil$, the **first post-$N=7$ even threshold $K(8) = 3 < 4 = \lceil 8/2 \rceil$** (completing the four-market plateau $K(5)=K(6)=K(7)=K(8)=3$), and the next plateau $K(9) = K(10) = 4 < 5 = \lceil 9/2 \rceil = \lceil 10/2 \rceil$ via universal pariah-pinned `g`-path surgery, two-edge obstructions, and mutual cross-graph degree elimination.

5. **Strict Separation of Static Existence vs. Dynamic Convergence (`Roommates.exists_cyclic_kDynamics`, `Roommates.separation_existence_vs_convergence_seven`)**:
   For every $N \ge 5$, there exists an $N$-agent profile admitting a periodic $3$-cycle $m_0 \to m_1 \to m_2 \to m_0$ of $\lfloor (N - 1)/2 \rfloor$-blocking moves. At $(N, k) = (7, 3)$, static $3$-stable matchings always exist whereas $3$-blocking dynamics can cycle indefinitely.

6. **Exact Universal Threshold on Odd Cycles (`Roommates.oddCycle_universal_threshold_two`)**:
   On every odd cycle acceptability graph $C_{2m+1}$ ($m \ge 1$), every neighbor ranking admits a $2$-stable matching while the strict cyclic ranking (`cyclicCycleRank`) admits no $1$-stable matching, proving $K(C_{2m+1}) = 2$.

---

## Repository Structure

| File | Lines | Contents |
|---|---:|---|
| `Challenge.lean` | 216 | Standalone Mathlib-only Palomar challenge surface (`RoommatesChallenge`) |
| `Solution.lean` | 209 | Verified solution module discharging all 7 challenge theorems |
| `StableRoommatesThreshold/Basic.lean` | 304 | Core definitions verbatim-compatible with `formal-conjectures` |
| `StableRoommatesThreshold/Monotonicity.lean` | 375 | Dummy-agent embedding, `stabilityThreshold_mono`, `exists_isKStable_of_self_rank_le`, $K(0..6)$ |
| `StableRoommatesThreshold/CirculantLowerBound.lean` | 535 | `circulantTournamentProfile`, `not_isKStable_circulantTournamentProfile`, `stabilityThreshold_ge_of_seven_le` |
| `StableRoommatesThreshold/UpperBoundSeven.lean` | 1,951 | Five-move surgical proof of `exists_threeStable_seven` and `stabilityThreshold_seven` |
| `StableRoommatesThreshold/EvenBasic.lean` | 1,160 | Symbolic even-market `EvenCounterexampleCtx n m` ($n = 2m$, $m \ge 4$) and `S0`–`S2` moves |
| `StableRoommatesThreshold/EvenStructure.lean` | 726 | Pariah isolation, `|U| = n` elimination, and canonical `g`-path split matching (`|U| = 4, 6`) |
| `StableRoommatesThreshold/EvenMid.lean` | 690 | Symbolic elimination of `(m, |U|) = (5, 8)` and `(6, 8)` via `S3` triple relocation |
| `StableRoommatesThreshold/EvenSmallMarkets.lean` | 1,945 | Unified one/two-edge `g`-path obstructions, `P_3` degree bound, and proofs of $K(8)=3$, $K(9)=K(10)=4$ |
| `StableRoommatesThreshold/DynamicsAndTopology.lean` | 337 | `Matching.blockingMove`, `exists_cyclic_kDynamics`, `oddCycle_universal_threshold_two` |
| `StableRoommatesThreshold/MainTheorem.lean` | 157 | Master theorem interfaces (`stabilityThreshold_exact_le_ten`, `stabilityThreshold_sandwich_of_seven_le`, etc.) |
| `StableRoommatesThreshold/AxiomAudit.lean` | 41 | `#print axioms` verification for all 20 flagship theorems |
| `paper/main.tex`, `paper/main.pdf` | — | Updated `v1.1` companion manuscript covering $N \le 10$ (LaTeX source and compiled PDF) |

---

## Building and Auditing the Proofs

Prerequisites: [`elan`](https://github.com/leanprover/elan) with Lean toolchain `leanprover/lean4:v4.36.0`.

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
