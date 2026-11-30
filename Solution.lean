/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Find
public import StableRoommatesThreshold

/-!
# Verified Solution for `Challenge.lean`

Discharges all nine headline theorems in `Challenge.lean` from `StableRoommatesThreshold` using
exclusively Lean's three foundational axioms `[propext, Quot.sound, Classical.choice]`.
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

section Bridge

private def toRoommatesProfile {n : ℕ} (p : CompleteProfile n) : Roommates.CompleteProfile n :=
  ⟨p.val, p.prop⟩

private def ofRoommatesProfile {n : ℕ} (p : Roommates.CompleteProfile n) : CompleteProfile n :=
  ⟨p.rank, p.self_last⟩

private lemma exists_challenge_threshold (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : CompleteProfile n,
      ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank k μ := by
  obtain ⟨hk, hspec⟩ := Roommates.stabilityThreshold_spec n
  exact ⟨Roommates.stabilityThreshold n, hk, fun p ↦ hspec (toRoommatesProfile p)⟩

private lemma stabilityThreshold_eq (n : ℕ) :
    stabilityThreshold n = Roommates.stabilityThreshold n := by
  have hex := exists_challenge_threshold n
  have hdef : stabilityThreshold n = @Nat.find _ (Classical.decPred _) hex := by
    unfold stabilityThreshold
    simp only [hex, ↓reduceDIte]
  rw [hdef]
  apply Nat.le_antisymm
  · obtain ⟨hk, hspec⟩ := Roommates.stabilityThreshold_spec n
    exact @Nat.find_min' _ (Classical.decPred _) hex _
      ⟨hk, fun p ↦ hspec (toRoommatesProfile p)⟩
  · have hspec : 0 < @Nat.find _ (Classical.decPred _) hex ∧ ∀ p : CompleteProfile n,
        ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank (@Nat.find _ (Classical.decPred _) hex) μ :=
      @Nat.find_spec _ (Classical.decPred _) hex
    exact Roommates.stabilityThreshold_le hspec.1 (fun q ↦ hspec.2 (ofRoommatesProfile q))

private lemma isKBlockingStep_of_roommates {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} {μ μ' : Matching α}
    (h : Roommates.IsKBlockingStep G rank k μ μ') :
    IsKBlockingStep G rank k μ μ' := by
  rcases h with ⟨hacc, i, j, hij, hbp, rfl⟩
  exact ⟨hacc, i, j, hbp, hij, fun x ↦ rfl⟩

end Bridge

section MainTheorems

theorem stabilityThreshold_mono {m n : ℕ} (hmn : m ≤ n) :
    stabilityThreshold m ≤ stabilityThreshold n := by
  rw [stabilityThreshold_eq, stabilityThreshold_eq]
  exact Roommates.stabilityThreshold_mono hmn

theorem exists_isKStable_of_self_rank_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ)
    (hpos : ∀ i j, G.Adj i j → 1 ≤ rank i j)
    (hself : ∀ i, rank i i ≤ 2 * k) :
    ∃ μ : Matching α, IsKStable G rank k μ :=
  Roommates.exists_isKStable_of_self_rank_le G rank k hpos hself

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
  simp only [stabilityThreshold_eq]
  exact Roommates.stabilityThreshold_exact_le_ten

theorem not_forall_three_le_stabilityThreshold_eq_ceil_half :
    ¬ (∀ N ≥ 3, stabilityThreshold N = (N + 1) / 2) := by
  simp_rw [stabilityThreshold_eq]
  exact Roommates.not_forall_three_le_stabilityThreshold_eq_ceil_half

theorem stabilityThreshold_odd {k : ℕ} (hk : 3 ≤ k) :
    stabilityThreshold (2 * k + 1) = k := by
  rw [stabilityThreshold_eq]
  exact Roommates.stabilityThreshold_odd hk

theorem not_stability_threshold_tight :
    ¬ (∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, stabilityThreshold N = (N + 1) / 2) := by
  simp_rw [stabilityThreshold_eq]
  exact Roommates.not_stability_threshold_tight

theorem stabilityThreshold_sandwich_of_seven_le {N : ℕ} (hN : 7 ≤ N) :
    (N - 1) / 2 ≤ stabilityThreshold N ∧ stabilityThreshold N ≤ (N + 1) / 2 := by
  rw [stabilityThreshold_eq]
  exact Roommates.stabilityThreshold_sandwich_of_seven_le hN

theorem separation_existence_vs_convergence_seven :
    (∀ p : CompleteProfile 7, ∃ μ : Matching (Fin 7), IsKStable ⊤ p.partnerRank 3 μ) ∧
    (∃ (p : CompleteProfile 7) (m₀ m₁ m₂ : Matching (Fin 7)),
      m₀ ≠ m₁ ∧ m₁ ≠ m₂ ∧ m₂ ≠ m₀ ∧
      IsKBlockingStep ⊤ p.partnerRank 3 m₀ m₁ ∧
      IsKBlockingStep ⊤ p.partnerRank 3 m₁ m₂ ∧
      IsKBlockingStep ⊤ p.partnerRank 3 m₂ m₀) := by
  obtain ⟨hex, q, m₀, m₁, m₂, h01, h12, h20, hs0, hs1, hs2⟩ :=
    Roommates.separation_existence_vs_convergence_seven
  exact ⟨fun p ↦ hex (toRoommatesProfile p),
    ofRoommatesProfile q, m₀, m₁, m₂, h01, h12, h20,
    isKBlockingStep_of_roommates hs0,
    isKBlockingStep_of_roommates hs1,
    isKBlockingStep_of_roommates hs2⟩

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
        ¬ IsKStable (cycleGraph (2 * m + 1)) rank 1 μ) :=
  Roommates.oddCycle_universal_threshold_two hm

end MainTheorems

end RoommatesChallenge
