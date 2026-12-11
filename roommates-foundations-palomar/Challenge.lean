/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Find

/-!
# Foundational results for approximate stable roommates

This independent challenge keeps the exact definitions and theorem signatures
of the archived source snapshot. Only the selected theorem proofs are omitted.
-/

@[expose] public section

namespace Roommates

/-- A possibly partial matching, with fixed points representing single agents. -/
abbrev Matching (α : Type*) := {μ : Equiv.Perm α // Function.Involutive μ}

/-- Matchings form a finite type when the agents do. -/
instance {α : Type*} [Fintype α] [DecidableEq α] : Fintype (Matching α) := by
  letI : DecidablePred (fun μ : Equiv.Perm α ↦ Function.Involutive μ) := fun μ ↦ by
    unfold Function.Involutive
    infer_instance
  exact Subtype.fintype _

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
  refine ⟨h.1, fun i j ⟨hadj, hne, hi, hj⟩ ↦ h.2 i j ⟨hadj, hne, ?_, ?_⟩⟩ <;> omega

/-- Construct a `Matching α` from an involutive function `f : α → α`. -/
def Matching.ofInvolutive {α : Type*} (f : α → α) (hf : Function.Involutive f) : Matching α :=
  ⟨⟨f, f, hf, hf⟩, hf⟩

@[simp] theorem Matching.ofInvolutive_apply {α : Type*} (f : α → α)
    (hf : Function.Involutive f) (x : α) :
    (Matching.ofInvolutive f hf).val x = f x :=
  rfl

/-- On the complete acceptability graph `⊤`, every matching is acceptable. -/
theorem isAcceptable_top {α : Type*} (μ : Matching α) :
    IsAcceptable (⊤ : SimpleGraph α) μ := by
  intro i
  by_cases h : μ.val i = i
  · exact Or.inl h
  · exact Or.inr ((SimpleGraph.top_adj _ _).2 (Ne.symm h))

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
    simp only [Equiv.swap_apply_left]
    have := i.isLt
    omega

/-- One-based ranks, assigning rank $n$ to being single. -/
def CompleteProfile.partnerRank {n : ℕ} (p : CompleteProfile n) (i j : Fin n) : ℕ :=
  (p.rank i j).val + 1

/-- Being single has rank equal to the number of agents. -/
@[simp] theorem CompleteProfile.partnerRank_self {n : ℕ} (p : CompleteProfile n) (i : Fin n) :
    p.partnerRank i i = n := p.self_last i

/-- All assigned ranks are positive. -/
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
  exact (p.rank i).injective (Fin.ext (by omega))

/-- Every distinct candidate `j ≠ i` has rank strictly less than `n`. -/
theorem CompleteProfile.partnerRank_lt_card_of_ne {n : ℕ}
    (p : CompleteProfile n) {i j : Fin n} (hne : j ≠ i) :
    p.partnerRank i j < n := by
  have hle := p.partnerRank_le i j
  have hne_rk : p.partnerRank i j ≠ n := fun h ↦
    hne (p.partnerRank_injective i (h.trans (p.partnerRank_self i).symm))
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
  @dite ℕ
    (∃ k : ℕ, 0 < k ∧ ∀ p : CompleteProfile n,
      ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank k μ)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h)
    (fun _ ↦ 0)

/-- Five-agent complete preference profile admitting no $2$-stable matching. -/
def CompleteProfile.fiveWitness : CompleteProfile 5 where
  rank := ![
    ⟨![4, 0, 1, 2, 3], ![1, 2, 3, 4, 0], by decide, by decide⟩,
    ⟨![0, 4, 2, 1, 3], ![0, 3, 2, 4, 1], by decide, by decide⟩,
    ⟨![3, 1, 4, 0, 2], ![3, 1, 4, 0, 2], by decide, by decide⟩,
    ⟨![1, 3, 2, 4, 0], ![4, 0, 2, 1, 3], by decide, by decide⟩,
    ⟨![3, 1, 0, 2, 4], ![2, 1, 3, 0, 4], by decide, by decide⟩
  ]
  self_last := by decide

theorem stabilityThreshold_mono : Monotone stabilityThreshold := by
  sorry

theorem exists_isKStable_of_self_rank_le {α : Type*} [Finite α]
    (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ)
    (hpos : ∀ i j, G.Adj i j → 1 ≤ rank i j)
    (hself : ∀ i, rank i i ≤ 2 * k) :
    ∃ μ : Matching α, IsKStable G rank k μ := by
  sorry

theorem stabilityThreshold_le_ceil_half {n : ℕ} (hn : 1 ≤ n) :
    stabilityThreshold n ≤ (n + 1) / 2 := by
  sorry

theorem stabilityThreshold_zero : stabilityThreshold 0 = 1 := by
  sorry

theorem stabilityThreshold_three : stabilityThreshold 3 = 2 := by
  sorry

theorem stabilityThreshold_four : stabilityThreshold 4 = 2 := by
  sorry

theorem stabilityThreshold_five : stabilityThreshold 5 = 3 := by
  sorry

theorem stabilityThreshold_six : stabilityThreshold 6 = 3 := by
  sorry

theorem CompleteProfile.not_isTwoStable_fiveWitness :
    ∀ μ : Matching (Fin 5), ¬ IsKStable ⊤ CompleteProfile.fiveWitness.partnerRank 2 μ := by
  sorry

theorem le_stabilityThreshold_of_witness {n k : ℕ} (p : CompleteProfile n)
    (h : ∀ μ : Matching (Fin n), ¬ IsKStable ⊤ p.partnerRank k μ) :
    k + 1 ≤ stabilityThreshold n := by
  sorry

end Roommates
