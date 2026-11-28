/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen

Note: Core definitions in `namespace Roommates` (`Matching`, `emptyMatching`, `IsAcceptable`,
`IsBlockingPair`, `IsStable`, `IsKBlockingPair`, `IsKStable`, `CompleteProfile`,
`CompleteProfile.partnerRank`, `exists_stabilityThreshold`, `stabilityThreshold`) match
verbatim the Apache-2.0 formalization in Google DeepMind's `formal-conjectures` repository
(`FormalConjecturesForMathlib/Combinatorics/Roommates.lean`, Copyright 2026 The Formal
Conjectures Authors) to guarantee exact definitional compatibility with
`FanelliMoscardelli.stability_threshold_tight`.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# Roommates Matchings and Rank-Improvement Stability

This file defines the Roommates matching model and $k$-stability (rank-improvement stability)
introduced by A. Fanelli and L. Moscardelli (*Approximately Stable Matching*, ECAI 2025,
`doi:10.3233/FAIA251234`), matching verbatim the definitions in `google-deepmind/formal-conjectures`,
together with foundational structural lemmas on involutive matchings and rank functions.
-/

namespace Roommates

/-- A possibly partial matching, with fixed points representing single agents. -/
abbrev Matching (α : Type*) := {μ : Equiv.Perm α // Function.Involutive μ}

/-- Matchings form a finite type when the agents do. -/
instance {α : Type*} [Fintype α] [DecidableEq α] : Fintype (Matching α) := by
  letI : DecidablePred (fun μ : Equiv.Perm α ↦ Function.Involutive μ) := fun μ ↦ by
    unfold Function.Involutive
    infer_instance
  exact Subtype.fintype _

/-- Construct a `Matching α` directly from any involutive function `f : α → α`. -/
def Matching.ofInvolutive {α : Type*} (f : α → α) (hf : Function.Involutive f) : Matching α :=
  ⟨⟨f, f, hf, hf⟩, hf⟩

@[simp]
theorem Matching.ofInvolutive_apply {α : Type*} (f : α → α) (hf : Function.Involutive f) (x : α) :
    (Matching.ofInvolutive f hf).val x = f x :=
  rfl

/-- The matching in which every agent is single. -/
def emptyMatching (α : Type*) : Matching α := ⟨Equiv.refl α, fun _ ↦ rfl⟩

/-- Every matched pair must be an edge of the acceptability graph. -/
def IsAcceptable {α : Type*} (G : SimpleGraph α) (μ : Matching α) : Prop :=
  ∀ i, μ.val i = i ∨ G.Adj i (μ.val i)

/-- An acceptable pair blocks when both endpoints strictly prefer it to their assignments. -/
def IsBlockingPair {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (μ : Matching α) (i j : α) : Prop :=
  G.Adj i j ∧ μ.val i ≠ j ∧ rank i j < rank i (μ.val i) ∧ rank j i < rank j (μ.val j)

/-- A stable matching is acceptable and has no blocking pair. -/
def IsStable {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∀ i j, ¬ IsBlockingPair G rank μ i j

/-- An acceptable pair $k$-blocks if both agents gain at least $k$ rank positions. -/
def IsKBlockingPair {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (k : ℕ) (μ : Matching α) (i j : α) : Prop :=
  G.Adj i j ∧ μ.val i ≠ j ∧
    rank i j + k ≤ rank i (μ.val i) ∧ rank j i + k ≤ rank j (μ.val j)

/-- A $k$-stable matching is acceptable and has no $k$-blocking pair. -/
def IsKStable {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (k : ℕ) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∀ i j, ¬ IsKBlockingPair G rank k μ i j

/-- The matching with all agents single is acceptable. -/
theorem isAcceptable_emptyMatching {α : Type*} (G : SimpleGraph α) :
    IsAcceptable G (emptyMatching α) := fun _ ↦ Or.inl rfl

/-- On the complete acceptability graph `⊤`, every matching is acceptable. -/
theorem isAcceptable_top {α : Type*} (μ : Matching α) :
    IsAcceptable (⊤ : SimpleGraph α) μ := by
  intro i
  by_cases h : μ.val i = i
  · exact Or.inl h
  · exact Or.inr ((SimpleGraph.top_adj _ _).2 (Ne.symm h))

/-- Improvement by one position is ordinary strict improvement. -/
@[simp] theorem isKBlockingPair_one {α : Type*} (G : SimpleGraph α)
    (rank : α → α → ℕ) (μ : Matching α) (i j : α) :
    IsKBlockingPair G rank 1 μ i j ↔ IsBlockingPair G rank μ i j := by
  simp [IsKBlockingPair, IsBlockingPair, Nat.add_one_le_iff]

/-- One-stability is ordinary stability. -/
@[simp] theorem isKStable_one {α : Type*} (G : SimpleGraph α)
    (rank : α → α → ℕ) (μ : Matching α) :
    IsKStable G rank 1 μ ↔ IsStable G rank μ := by
  simp [IsKStable, IsStable]

/-- Monotonicity of $k$-stability in the threshold $k$. -/
theorem IsKStable.mono {α : Type*} {G : SimpleGraph α} {rank : α → α → ℕ}
    {k₁ k₂ : ℕ} {μ : Matching α} (hk : k₁ ≤ k₂) (h : IsKStable G rank k₁ μ) :
    IsKStable G rank k₂ μ := by
  refine ⟨h.1, fun i j hblock ↦ h.2 i j ?_⟩
  rcases hblock with ⟨hadj, hne, hi, hj⟩
  exact ⟨hadj, hne, by omega, by omega⟩

/-- Symmetry of $k$-blocking pairs. -/
theorem IsKBlockingPair.symm {α : Type*} {G : SimpleGraph α} {rank : α → α → ℕ}
    {k : ℕ} {μ : Matching α} {i j : α} (h : IsKBlockingPair G rank k μ i j) :
    IsKBlockingPair G rank k μ j i := by
  rcases h with ⟨hadj, hne, hi, hj⟩
  refine ⟨hadj.symm, ?_, hj, hi⟩
  intro hji
  apply hne
  have := congrArg μ.val hji
  simpa [μ.prop j] using this.symm

/-- Complete strict preferences, with the agent's own name ranked last. -/
structure CompleteProfile (n : ℕ) where
  /-- Permutations map candidate labels to zero-based ranks. -/
  rank : Fin n → Equiv.Perm (Fin n)
  /-- Being single is worse than every other assignment. -/
  self_last : ∀ i, (rank i i).val + 1 = n

/-- A complete profile exists at every size, by swapping each agent's own label to last. -/
def CompleteProfile.canonical (n : ℕ) : CompleteProfile n where
  rank i := Equiv.swap i ⟨n - 1, by have := i.isLt; omega⟩
  self_last i := by
    have hi := i.isLt
    simp only [Equiv.swap_apply_left]
    omega

/-- One-based ranks, assigning rank $n$ to being single. -/
def CompleteProfile.partnerRank {n : ℕ} (p : CompleteProfile n) (i j : Fin n) : ℕ :=
  (p.rank i j).val + 1

/-- Being single has rank equal to the number of agents. -/
@[simp] theorem CompleteProfile.partnerRank_self {n : ℕ} (p : CompleteProfile n) (i : Fin n) :
    p.partnerRank i i = n := p.self_last i

/-- All assigned ranks are positive (`1 ≤ partnerRank i j`). -/
theorem CompleteProfile.partnerRank_pos {n : ℕ} (p : CompleteProfile n) (i j : Fin n) :
    0 < p.partnerRank i j := Nat.zero_lt_succ _

/-- All assigned ranks are at most the number of agents. -/
theorem CompleteProfile.partnerRank_le {n : ℕ} (p : CompleteProfile n) (i j : Fin n) :
    p.partnerRank i j ≤ n := (p.rank i j).isLt

/-- For each agent `i`, `partnerRank i` is injective. -/
theorem CompleteProfile.partnerRank_injective {n : ℕ} (p : CompleteProfile n) (i : Fin n) :
    Function.Injective (p.partnerRank i) := by
  intro j₁ j₂ h
  unfold partnerRank at h
  have hval : (p.rank i j₁).val = (p.rank i j₂).val := by omega
  exact (p.rank i).injective (Fin.ext hval)

/-- `partnerRank i j = n` if and only if `j = i`. -/
@[simp] theorem CompleteProfile.partnerRank_eq_card_iff {n : ℕ}
    (p : CompleteProfile n) (i j : Fin n) :
    p.partnerRank i j = n ↔ j = i := by
  constructor
  · intro h
    exact p.partnerRank_injective i (h.trans (p.partnerRank_self i).symm)
  · rintro rfl
    exact p.partnerRank_self j

/-- Every distinct candidate `j ≠ i` has rank strictly less than `n` (so `≤ n - 1`). -/
theorem CompleteProfile.partnerRank_lt_card_of_ne {n : ℕ}
    (p : CompleteProfile n) {i j : Fin n} (hne : j ≠ i) :
    p.partnerRank i j < n := by
  have hle := p.partnerRank_le i j
  have hne_rk : p.partnerRank i j ≠ n := mt (p.partnerRank_eq_card_iff i j).mp hne
  omega

/-- Every rank `r ∈ {1, ..., n}` is attained by a unique candidate `j : Fin n`. -/
theorem CompleteProfile.exists_partnerRank_eq {n : ℕ}
    (p : CompleteProfile n) (i : Fin n) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ∃ j : Fin n, p.partnerRank i j = r := by
  refine ⟨(p.rank i).symm ⟨r - 1, by omega⟩, ?_⟩
  unfold partnerRank
  simp
  omega

/-- Band-1 Immunity Lemma: if `partnerRank i (μ i) ≤ k`, agent `i` cannot participate in any
$k$-blocking pair. -/
theorem CompleteProfile.not_isKBlockingPair_of_le {n k : ℕ}
    (p : CompleteProfile n) (μ : Matching (Fin n)) {i : Fin n}
    (hi : p.partnerRank i (μ.val i) ≤ k) (j : Fin n) :
    ¬ IsKBlockingPair ⊤ p.partnerRank k μ i j := by
  rintro ⟨_, _, hgain, _⟩
  have hpos := p.partnerRank_pos i j
  omega

/-- A gain of $n$ positions is impossible with one-based ranks in a market of size $n$. -/
theorem CompleteProfile.not_isKBlockingPair_card {n : ℕ} (p : CompleteProfile n)
    (μ : Matching (Fin n)) (i j : Fin n) :
    ¬ IsKBlockingPair ⊤ p.partnerRank n μ i j := by
  rintro ⟨_, _, hi, _⟩
  have hbound := p.partnerRank_le i (μ.val i)
  have hpositive : 0 < p.partnerRank i j := Nat.zero_lt_succ _
  omega

/-- Every complete preference profile admits a positive stability threshold. -/
theorem exists_stabilityThreshold (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : CompleteProfile n,
      ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank k μ := by
  refine ⟨n + 1, Nat.zero_lt_succ _, fun p ↦ ⟨emptyMatching _, ?_⟩⟩
  refine ⟨isAcceptable_emptyMatching _, fun i j h ↦ ?_⟩
  have hbound := p.partnerRank_le i ((emptyMatching (Fin n)).val i)
  have hpositive : 0 < p.partnerRank i j := Nat.zero_lt_succ _
  rcases h with ⟨_, _, hi, _⟩
  omega

open scoped Classical in
/-- The least positive $k$ for which every complete profile has a $k$-stable matching. -/
noncomputable def stabilityThreshold (n : ℕ) : ℕ :=
  Nat.find (exists_stabilityThreshold n)

/-- The threshold is positive and guarantees existence for every complete profile. -/
theorem stabilityThreshold_spec (n : ℕ) :
    0 < stabilityThreshold n ∧ ∀ p : CompleteProfile n,
      ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank (stabilityThreshold n) μ := by
  classical
  exact Nat.find_spec (exists_stabilityThreshold n)

/-- Any positive universal existence bound is at least the threshold. -/
theorem stabilityThreshold_le {n k : ℕ} (hk : 0 < k)
    (h : ∀ p : CompleteProfile n, ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank k μ) :
    stabilityThreshold n ≤ k := by
  classical
  exact Nat.find_min' (exists_stabilityThreshold n) ⟨hk, h⟩

/-- Witness lower bound: if some profile `p` has no $k$-stable matching, then
`k + 1 ≤ stabilityThreshold n`. -/
theorem le_stabilityThreshold_of_witness {n k : ℕ} (p : CompleteProfile n)
    (h : ∀ μ : Matching (Fin n), ¬ IsKStable ⊤ p.partnerRank k μ) :
    k + 1 ≤ stabilityThreshold n := by
  by_contra hlt
  have hle : stabilityThreshold n ≤ k := by omega
  obtain ⟨μ, hμ⟩ := (stabilityThreshold_spec n).2 p
  exact h μ (hμ.mono hle)

/-- In a nonempty market, a gain of the full market size is a universal existence bound. -/
theorem stabilityThreshold_le_card {n : ℕ} (hn : 0 < n) : stabilityThreshold n ≤ n := by
  apply stabilityThreshold_le hn
  intro p
  exact ⟨emptyMatching _, isAcceptable_emptyMatching _, p.not_isKBlockingPair_card _⟩

/-- Zero agents vacuously have stability threshold `1`. -/
theorem stabilityThreshold_zero : stabilityThreshold 0 = 1 := by
  apply Nat.le_antisymm
  · apply stabilityThreshold_le (by decide)
    intro p
    exact ⟨emptyMatching _, isAcceptable_emptyMatching _, fun i ↦ Fin.elim0 i⟩
  · exact (stabilityThreshold_spec 0).1

/-- A single agent has no possible blocking pair. -/
theorem stabilityThreshold_one : stabilityThreshold 1 = 1 := by
  apply Nat.le_antisymm
  · apply stabilityThreshold_le (by decide)
    intro p
    refine ⟨emptyMatching _, isAcceptable_emptyMatching _, ?_⟩
    intro i j h
    have hij : i = j := Subsingleton.elim _ _
    subst j
    exact h.2.1 rfl
  · exact (stabilityThreshold_spec 1).1

/-- Two agents can always be matched to each other. -/
theorem stabilityThreshold_two : stabilityThreshold 2 = 1 := by
  apply Nat.le_antisymm
  · apply stabilityThreshold_le (by decide)
    intro p
    let μ : Matching (Fin 2) := ⟨Equiv.swap 0 1, Equiv.swap_apply_self 0 1⟩
    refine ⟨μ, isAcceptable_top μ, ?_⟩
    intro i j h
    have hswap : ∀ i j : Fin 2, i ≠ j → Equiv.swap 0 1 i = j := by decide
    exact h.2.1 (hswap i j ((SimpleGraph.top_adj _ _).1 h.1))
  · exact (stabilityThreshold_spec 2).1

/-- Three agents whose first choices form a directed cycle. -/
def CompleteProfile.cyclicThree : CompleteProfile 3 where
  rank := ![
    ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩,
    ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩,
    ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩
  ]
  self_last := by decide

/-- The cyclic three-agent profile has no stable matching, even when singles are allowed. -/
theorem CompleteProfile.not_isStable_cyclicThree :
    ∀ μ : Matching (Fin 3), ¬ IsStable ⊤ CompleteProfile.cyclicThree.partnerRank μ := by
  unfold IsStable IsAcceptable IsBlockingPair
  decide

end Roommates

end
