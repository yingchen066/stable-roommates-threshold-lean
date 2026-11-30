/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Find

/-!
# Challenge Surface: Phase Transition and Tight Asymptotic Bounds for Approximate Stable Roommates

In the Roommates problem on a finite agent set $\alpha$ with acceptability graph $G$, a matching is
an involution $\mu \in \operatorname{Perm}(\alpha)$ (with fixed points $\mu(i) = i$ representing
single agents), and a pair $\{i, j\} \in E(G)$ is **$k$-blocking** ($k \ge 1$) under 1-based rank
function $\operatorname{rank}_i$ if $\mu(i) \neq j$ and both agents improve their assigned partner
ranks by at least $k$ positions:
$$\operatorname{rank}_i(j) + k \le \operatorname{rank}_i(\mu(i)) \quad\text{and}\quad
  \operatorname{rank}_j(i) + k \le \operatorname{rank}_j(\mu(j)).$$
For complete strict preference profiles on $N$ agents (with being single ranked $N$), let
$K(N) = \operatorname{stabilityThreshold}(N)$ denote the least integer $k \ge 1$ for which every
complete profile admits a $k$-stable matching.

Fanelli and Moscardelli (*Approximately Stable Matching*, ECAI 2025, `doi:10.3233/FAIA251234`,
Section 5; formalized in `google-deepmind/formal-conjectures`,
`FormalConjecturesForMathlib/Combinatorics/Roommates.lean`) proved $K(N) \le \lceil N/2 \rceil$,
verified $K(N) = \lceil N/2 \rceil$ for $N \le 6$, constructed quadratic-size lower-bound instances
giving $K(N) = \Omega(\sqrt{N})$, and posed open problems on (i) closing the gap between
$\Omega(\sqrt{N})$ and $\lceil N/2 \rceil$ and testing whether $K(N) = \lceil N/2 \rceil$ holds for
all $N \ge 3$, (ii) characterizing non-complete acceptability topologies, and (iii) comparing static
existence with decentralized $k$-blocking dynamics.

This `Challenge` module states the nine headline theorems proved unconditionally in `Solution.lean`:
1. `stabilityThreshold_mono`: universal monotonicity $K(m) \le K(n)$ for all $m \le n$.
2. `exists_isKStable_of_self_rank_le`: general graph degree upper bound on arbitrary finite
   acceptability graphs $G$ whenever $\operatorname{rank}_i(i) \le 2k$.
3. `stabilityThreshold_exact_le_ten`: exact values $K(0..10) = 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4$,
   establishing the four-market plateau $K(5) = K(6) = K(7) = K(8) = 3$ (including both the odd
   breakthrough $K(7) = 3 < 4$ and the first post-$N=7$ even threshold $K(8) = 3 < 4$) as well as
   the next plateau $K(9) = K(10) = 4 < 5$.
4. `not_forall_three_le_stabilityThreshold_eq_ceil_half`: refutation of universal
   $K(N) = \lceil N/2 \rceil$ tightness for $N \ge 3$.
5. `stabilityThreshold_odd`: exact threshold $K(2k + 1) = k$ for every odd market $2k + 1 \ge 7$
   ($k \ge 3$).
6. `not_stability_threshold_tight`: unconditional disproof of the eventual tightness conjecture
   $\exists N_0 \ge 3,\; \forall N \ge N_0,\; K(N) = \lceil N/2 \rceil$
   (`FanelliMoscardelli.stability_threshold_tight` in `google-deepmind/formal-conjectures`).
7. `stabilityThreshold_sandwich_of_seven_le`: optimal $\Theta(N)$ sandwich
   $\lfloor (N - 1)/2 \rfloor \le K(N) \le \lfloor (N + 1)/2 \rfloor$ for all $N \ge 7$, closing the
   $\Omega(\sqrt{N})$ vs. $O(N)$ gap to at most two consecutive integers.
8. `separation_existence_vs_convergence_seven`: strict separation at $(N, k) = (7, 3)$ between
   universal static $3$-stable existence and periodic cycling of $3$-blocking dynamics.
9. `oddCycle_universal_threshold_two`: exact universal threshold $2$ on every odd cycle $C_{2m+1}$
   ($m \ge 1$).
-/

@[expose] public section

namespace RoommatesChallenge

section Definitions

/-- A possibly partial matching on `α`: an involutive permutation, with fixed points representing
single agents. -/
abbrev Matching (α : Type*) := {μ : Equiv.Perm α // Function.Involutive μ}

/-- The matching in which every agent is single. -/
def emptyMatching (α : Type*) : Matching α := ⟨Equiv.refl α, fun _ ↦ rfl⟩

/-- Every matched pair must be an edge of the acceptability graph `G`. -/
def IsAcceptable {α : Type*} (G : SimpleGraph α) (μ : Matching α) : Prop :=
  ∀ i, μ.val i = i ∨ G.Adj i (μ.val i)

/-- An acceptable pair blocks when both endpoints strictly prefer each other to their assignments. -/
def IsBlockingPair {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (μ : Matching α) (i j : α) : Prop :=
  G.Adj i j ∧ μ.val i ≠ j ∧ rank i j < rank i (μ.val i) ∧ rank j i < rank j (μ.val j)

/-- A stable matching is acceptable and admits no blocking pair. -/
def IsStable {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∀ i j, ¬ IsBlockingPair G rank μ i j

/-- An acceptable pair $k$-blocks if both endpoints gain at least $k$ rank positions. -/
def IsKBlockingPair {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (k : ℕ) (μ : Matching α) (i j : α) : Prop :=
  G.Adj i j ∧ μ.val i ≠ j ∧
    rank i j + k ≤ rank i (μ.val i) ∧ rank j i + k ≤ rank j (μ.val j)

/-- A $k$-stable matching is acceptable and admits no $k$-blocking pair. -/
def IsKStable {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (k : ℕ) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∀ i j, ¬ IsKBlockingPair G rank k μ i j

/-- Complete strict preference profiles on `Fin n`: zero-based rank permutations assigning each
agent's own index to the last position `n - 1` (`1`-based rank `n`). -/
abbrev CompleteProfile (n : ℕ) :=
  {r : Fin n → Equiv.Perm (Fin n) // ∀ i, (r i i).val + 1 = n}

/-- One-based partner rank under a complete preference profile, assigning rank `n` to being single. -/
def CompleteProfile.partnerRank {n : ℕ} (p : CompleteProfile n) (i j : Fin n) : ℕ :=
  (p.val i j).val + 1

/-- The least positive integer `k` for which every complete profile on `n` agents admits a
$k$-stable matching. -/
noncomputable def stabilityThreshold (n : ℕ) : ℕ :=
  @dite ℕ
    (∃ k : ℕ, 0 < k ∧ ∀ p : CompleteProfile n,
      ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank k μ)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h)
    (fun _ ↦ 0)

/-- Execution of a decentralized move by `{i, j}` ($i \neq j$) from `μ` to `μ'` (ECAI 2025, §2). -/
def IsBlockingMove {α : Type*} [DecidableEq α] (μ μ' : Matching α) (i j : α) : Prop :=
  i ≠ j ∧ ∀ x : α,
    μ'.val x =
      if x = i then j
      else if x = j then i
      else if μ.val x = i ∨ μ.val x = j then x
      else μ.val x

/-- One step `μ → μ'` of decentralized $k$-blocking dynamics on `G`. -/
def IsKBlockingStep {α : Type*} [DecidableEq α] (G : SimpleGraph α) (rank : α → α → ℕ)
    (k : ℕ) (μ μ' : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∃ i j : α, IsKBlockingPair G rank k μ i j ∧ IsBlockingMove μ μ' i j

/-- The undirected cycle acceptability graph $C_n$ on `Fin n`. -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (j.val = (i.val + 1) % n ∨ i.val = (j.val + 1) % n) ∧ i ≠ j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

end Definitions

section MainTheorems

/-- **Main Theorem 1 (Universal Monotonicity)**:
For all $0 \le m \le n$, $\operatorname{stabilityThreshold}(m) \le \operatorname{stabilityThreshold}(n)$. -/
theorem stabilityThreshold_mono {m n : ℕ} (hmn : m ≤ n) :
    stabilityThreshold m ≤ stabilityThreshold n := by
  sorry

/-- **Main Theorem 2 (General Acceptability Graph Degree Bound)**:
On any finite acceptability graph $G$, if every adjacent pair has positive rank and every single
agent $i$ has self-rank $\operatorname{rank}_i(i) \le 2k$, a $k$-stable matching exists. -/
theorem exists_isKStable_of_self_rank_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ)
    (hpos : ∀ i j, G.Adj i j → 1 ≤ rank i j)
    (hself : ∀ i, rank i i ≤ 2 * k) :
    ∃ μ : Matching α, IsKStable G rank k μ := by
  sorry

/-- **Main Theorem 3 (Exact Threshold Table up to $N = 10$, Including Even $N = 8, 10$)**:
Establishes $K(0..10) = 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4$, proving both the four-market plateau
$K(5) = K(6) = K(7) = K(8) = 3$ and the next plateau $K(9) = K(10) = 4$. -/
theorem stabilityThreshold_exact_le_ten :
    stabilityThreshold 0 = 1 ∧
    stabilityThreshold 1 = 1 ∧
    stabilityThreshold 2 = 1 ∧
    stabilityThreshold 3 = 2 ∧
    stabilityThreshold 4 = 2 ∧
    stabilityThreshold 5 = 3 ∧
    stabilityThreshold 6 = 3 ∧
    stabilityThreshold 7 = 3 ∧
    stabilityThreshold 8 = 3 ∧
    stabilityThreshold 9 = 4 ∧
    stabilityThreshold 10 = 4 := by
  sorry

/-- **Main Theorem 4 (Disproof of Universal $\lceil N/2 \rceil$ Tightness)**:
Refutes the hypothesis that $\operatorname{stabilityThreshold}(N) = \lceil N/2 \rceil$ holds for all
$N \ge 3$. -/
theorem not_forall_three_le_stabilityThreshold_eq_ceil_half :
    ¬ (∀ N ≥ 3, stabilityThreshold N = (N + 1) / 2) := by
  sorry

/-- **Main Theorem 5 (Exact Threshold $K(2k + 1) = k$ for All Odd Markets $2k + 1 \ge 7$)**:
For every integer $k \ge 3$, $\operatorname{stabilityThreshold}(2k + 1) = k$. -/
theorem stabilityThreshold_odd {k : ℕ} (hk : 3 ≤ k) :
    stabilityThreshold (2 * k + 1) = k := by
  sorry

/-- **Main Theorem 6 (Complete Disproof of Eventual $\lceil N/2 \rceil$ Tightness)**:
Refutes `FanelliMoscardelli.stability_threshold_tight`: there is no $N_0 \ge 3$ such that
$\operatorname{stabilityThreshold}(N) = \lfloor (N + 1)/2 \rfloor$ holds for all $N \ge N_0$. -/
theorem not_stability_threshold_tight :
    ¬ (∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, stabilityThreshold N = (N + 1) / 2) := by
  sorry

/-- **Main Theorem 7 (Optimal $\Theta(N)$ Asymptotic Sandwich Closing the $\Omega(\sqrt{N})$ Gap)**:
For every market size $N \ge 7$,
$\lfloor (N - 1)/2 \rfloor \le \operatorname{stabilityThreshold}(N) \le \lfloor (N + 1)/2 \rfloor$. -/
theorem stabilityThreshold_sandwich_of_seven_le {N : ℕ} (hN : 7 ≤ N) :
    (N - 1) / 2 ≤ stabilityThreshold N ∧ stabilityThreshold N ≤ (N + 1) / 2 := by
  sorry

/-- **Main Theorem 8 (Strict Separation of Static Existence and Dynamic Convergence at $(7, 3)$)**:
Every $7$-agent complete preference profile admits a static $3$-stable matching, yet there exist a
$7$-agent complete preference profile and three pairwise distinct matchings forming a periodic
$3$-blocking cycle $m_0 \to m_1 \to m_2 \to m_0$. -/
theorem separation_existence_vs_convergence_seven :
    (∀ p : CompleteProfile 7, ∃ μ : Matching (Fin 7), IsKStable ⊤ p.partnerRank 3 μ) ∧
    (∃ (p : CompleteProfile 7) (m₀ m₁ m₂ : Matching (Fin 7)),
      m₀ ≠ m₁ ∧ m₁ ≠ m₂ ∧ m₂ ≠ m₀ ∧
      IsKBlockingStep ⊤ p.partnerRank 3 m₀ m₁ ∧
      IsKBlockingStep ⊤ p.partnerRank 3 m₁ m₂ ∧
      IsKBlockingStep ⊤ p.partnerRank 3 m₂ m₀) := by
  sorry

/-- **Main Theorem 9 (Exact Universal Threshold $2$ on Odd Cycles $C_{2m+1}$)**:
For every $m \ge 1$, every neighbor ranking on $C_{2m+1}$ (`1 ≤ rank i j` on edges, `rank i i ≤ 3`)
admits a $2$-stable matching, whereas there exists a strict neighbor-preference bijection into
`{1, 2}` with `rank i i = 3` admitting no $1$-stable matching. -/
theorem oddCycle_universal_threshold_two {m : ℕ} (hm : 1 ≤ m) :
    (∀ rank : Fin (2 * m + 1) → Fin (2 * m + 1) → ℕ,
      (∀ i j, (cycleGraph (2 * m + 1)).Adj i j → 1 ≤ rank i j) →
      (∀ i, rank i i ≤ 3) →
      ∃ μ : Matching (Fin (2 * m + 1)),
        IsKStable (cycleGraph (2 * m + 1)) rank 2 μ) ∧
    (∃ rank : Fin (2 * m + 1) → Fin (2 * m + 1) → ℕ,
      (∀ i j, (cycleGraph (2 * m + 1)).Adj i j → rank i j = 1 ∨ rank i j = 2) ∧
      (∀ i j₁ j₂, (cycleGraph (2 * m + 1)).Adj i j₁ →
        (cycleGraph (2 * m + 1)).Adj i j₂ → rank i j₁ = rank i j₂ → j₁ = j₂) ∧
      (∀ i, rank i i = 3) ∧
      ∀ μ : Matching (Fin (2 * m + 1)),
        ¬ IsKStable (cycleGraph (2 * m + 1)) rank 1 μ) := by
  sorry

end MainTheorems

end RoommatesChallenge
