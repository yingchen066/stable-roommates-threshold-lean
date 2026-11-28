/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import StableRoommatesThreshold.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Monotonicity, General Degree Upper Bound, and Exact Small-Market Thresholds ($N \le 6$)

This module establishes:
1. **Universal Monotonicity (`stabilityThreshold_mono`)**: For all $0 \le m \le n$,
   $K(m) \le K(n)$, proved via a universal-bottom dummy-agent embedding `appendDummy` and
   involutive matching projection `restrictDummy`.
2. **General Graph Degree Bound (`exists_isKStable_of_self_rank_le`) & Complete Market Upper Bound
   (`stabilityThreshold_le_ceil_half`)**: A static maximal-matching proof of Fanelli and
   Moscardelli's Theorem 1 ($K(N) \le \lceil N/2 \rceil = \lfloor (N+1)/2 \rfloor$).
3. **Exact Small-Market Thresholds ($N = 1, \dots, 6$)**:
   $K(1) = 1$, $K(2) = 1$, $K(3) = 2$, $K(4) = 2$, $K(5) = 3$, and $K(6) = 3$.
-/

namespace Roommates

/-! ### 1. Universal Monotonicity $K(n) \le K(n + 1)$ -/

/-- Lift a permutation on `Fin n` to `Fin (n + 1)` by fixing `Fin.last n`. -/
def liftPermLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun j ↦ Fin.castSucc (σ j))
  invFun := Fin.lastCases (Fin.last n) (fun j ↦ Fin.castSucc (σ.symm j))
  left_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro j; simp
  right_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro j; simp

@[simp] theorem liftPermLast_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftPermLast σ (Fin.last n) = Fin.last n := by
  simp [liftPermLast]

@[simp] theorem liftPermLast_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    liftPermLast σ (Fin.castSucc j) = Fin.castSucc (σ j) := by
  simp [liftPermLast]

/-- Embed a `CompleteProfile n` ($n \ge 1$) into `CompleteProfile (n + 1)` by appending a dummy
agent `Fin.last n` whom every original agent ranks at position `n` (immediately before being
single at position `n + 1`). -/
def CompleteProfile.appendDummy {n : ℕ} (hn : 1 ≤ n) (p : CompleteProfile n) :
    CompleteProfile (n + 1) where
  rank := Fin.lastCases (Equiv.refl (Fin (n + 1))) (fun i ↦
    (liftPermLast (p.rank i)).trans (Equiv.swap ⟨n - 1, by omega⟩ (Fin.last n)))
  self_last x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i
      simp only [Fin.lastCases_castSucc, Equiv.trans_apply, liftPermLast_castSucc]
      have hself : (p.rank i i).val = n - 1 := by
        have := p.self_last i
        omega
      have hfin : Fin.castSucc (p.rank i i) = (⟨n - 1, by omega⟩ : Fin (n + 1)) := by
        ext; exact hself
      rw [hfin, Equiv.swap_apply_left]
      simp

/-- Partner rank of `appendDummy` on two original agents `i ≠ j` equals their original rank. -/
theorem CompleteProfile.appendDummy_partnerRank_castSucc_ne {n : ℕ} (hn : 1 ≤ n)
    (p : CompleteProfile n) {i j : Fin n} (hne : j ≠ i) :
    (p.appendDummy hn).partnerRank (Fin.castSucc i) (Fin.castSucc j) = p.partnerRank i j := by
  unfold partnerRank appendDummy
  simp only [Fin.lastCases_castSucc, Equiv.trans_apply, liftPermLast_castSucc]
  have hlt : p.partnerRank i j < n := p.partnerRank_lt_card_of_ne hne
  have hval : (p.rank i j).val ≠ n - 1 := by
    unfold partnerRank at hlt
    omega
  have hne1 : Fin.castSucc (p.rank i j) ≠ (⟨n - 1, by omega⟩ : Fin (n + 1)) := by
    intro h; exact hval (congrArg Fin.val h)
  have hne2 : Fin.castSucc (p.rank i j) ≠ Fin.last n := Fin.castSucc_ne_last _
  rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  rfl

/-- Partner rank of `appendDummy` on the dummy agent `Fin.last n` is `n` for every original `i`. -/
theorem CompleteProfile.appendDummy_partnerRank_last {n : ℕ} (hn : 1 ≤ n)
    (p : CompleteProfile n) (i : Fin n) :
    (p.appendDummy hn).partnerRank (Fin.castSucc i) (Fin.last n) = n := by
  unfold partnerRank appendDummy
  simp only [Fin.lastCases_castSucc, Equiv.trans_apply, liftPermLast_last, Equiv.swap_apply_right]
  omega

/-- Restrict a matching on `Fin (n + 1)` to `Fin n` by turning any agent matched with `Fin.last n`
into a single agent. -/
def Matching.restrictDummy {n : ℕ} (μ : Matching (Fin (n + 1))) : Matching (Fin n) :=
  Matching.ofInvolutive
    (fun i ↦
      if h : μ.val (Fin.castSucc i) = Fin.last n then i
      else (μ.val (Fin.castSucc i)).castPred h)
    (by
      intro i
      by_cases h1 : μ.val (Fin.castSucc i) = Fin.last n
      · simp [h1]
      · have hcast : Fin.castSucc ((μ.val (Fin.castSucc i)).castPred h1) =
            μ.val (Fin.castSucc i) := Fin.castSucc_castPred _ h1
        have h2 : μ.val (Fin.castSucc ((μ.val (Fin.castSucc i)).castPred h1)) =
            Fin.castSucc i := by
          rw [hcast]
          exact μ.prop (Fin.castSucc i)
        have hne_last : μ.val (Fin.castSucc ((μ.val (Fin.castSucc i)).castPred h1)) ≠
            Fin.last n := by
          rw [h2]; exact Fin.castSucc_ne_last i
        simp only [h1, hne_last, ↓reduceDIte]
        ext
        simpa [hcast] using congrArg Fin.val (μ.prop (Fin.castSucc i)))

@[simp] theorem Matching.restrictDummy_apply {n : ℕ} (μ : Matching (Fin (n + 1))) (i : Fin n) :
    (Matching.restrictDummy μ).val i =
      if h : μ.val (Fin.castSucc i) = Fin.last n then i
      else (μ.val (Fin.castSucc i)).castPred h :=
  rfl

/-- Key rank monotonicity under `restrictDummy`: every original agent receives a partner in the
restricted matching whose original rank is at most its assigned rank in `appendDummy`. -/
theorem CompleteProfile.partnerRank_restrictDummy_le {n : ℕ} (hn : 1 ≤ n)
    (p : CompleteProfile n) (μ : Matching (Fin (n + 1))) (i : Fin n) :
    p.partnerRank i ((Matching.restrictDummy μ).val i) ≤
      (p.appendDummy hn).partnerRank (Fin.castSucc i) (μ.val (Fin.castSucc i)) := by
  rw [Matching.restrictDummy_apply]
  by_cases hlast : μ.val (Fin.castSucc i) = Fin.last n
  · simp only [hlast, ↓reduceDIte, p.partnerRank_self,
      p.appendDummy_partnerRank_last hn i, le_refl]
  · simp only [hlast, ↓reduceDIte]
    set j := (μ.val (Fin.castSucc i)).castPred hlast
    have hj : Fin.castSucc j = μ.val (Fin.castSucc i) := Fin.castSucc_castPred _ hlast
    rw [← hj]
    by_cases hji : j = i
    · rw [hji]
      simp
    · rw [p.appendDummy_partnerRank_castSucc_ne hn hji]

/-- Restricting a $k$-stable matching of `appendDummy` yields a $k$-stable matching of `p`. -/
theorem IsKStable.restrictDummy {n k : ℕ} (hn : 1 ≤ n) {p : CompleteProfile n}
    {μ : Matching (Fin (n + 1))}
    (hμ : IsKStable ⊤ (p.appendDummy hn).partnerRank k μ) :
    IsKStable ⊤ p.partnerRank k (Matching.restrictDummy μ) := by
  refine ⟨isAcceptable_top _, fun i j hblock ↦ ?_⟩
  rcases hblock with ⟨hadj, hne_mu, hi, hj⟩
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hadj
  have hmu_ne : μ.val (Fin.castSucc i) ≠ Fin.castSucc j := by
    intro heq
    apply hne_mu
    have hnot_last : μ.val (Fin.castSucc i) ≠ Fin.last n := heq ▸ Fin.castSucc_ne_last j
    rw [Matching.restrictDummy_apply]
    simp only [hnot_last, ↓reduceDIte]
    ext
    simp [heq]
  apply hμ.2 (Fin.castSucc i) (Fin.castSucc j)
  refine ⟨(SimpleGraph.top_adj _ _).2 (Fin.castSucc_injective _ |>.ne hij), hmu_ne, ?_, ?_⟩
  · rw [p.appendDummy_partnerRank_castSucc_ne hn hij.symm]
    exact le_trans hi (p.partnerRank_restrictDummy_le hn μ i)
  · rw [p.appendDummy_partnerRank_castSucc_ne hn hij]
    exact le_trans hj (p.partnerRank_restrictDummy_le hn μ j)

/-- Stepwise monotonicity: `stabilityThreshold n ≤ stabilityThreshold (n + 1)` for `1 ≤ n`. -/
theorem stabilityThreshold_le_succ {n : ℕ} (hn : 1 ≤ n) :
    stabilityThreshold n ≤ stabilityThreshold (n + 1) := by
  obtain ⟨hk, hspec⟩ := stabilityThreshold_spec (n + 1)
  apply stabilityThreshold_le hk
  intro p
  obtain ⟨μ, hμ⟩ := hspec (p.appendDummy hn)
  exact ⟨Matching.restrictDummy μ, hμ.restrictDummy hn⟩

/-- **Theorem 1 (Universal Monotonicity)**: For all `0 ≤ m ≤ n`,
`stabilityThreshold m ≤ stabilityThreshold n`. -/
theorem stabilityThreshold_mono {m n : ℕ} (hmn : m ≤ n) :
    stabilityThreshold m ≤ stabilityThreshold n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [stabilityThreshold_zero]
    exact (stabilityThreshold_spec n).1
  · induction hmn with
    | refl => exact le_rfl
    | @step b hmb ih => exact le_trans ih (stabilityThreshold_le_succ (le_trans hm hmb))

/-! ### 2. Static Maximal-Matching Proof of the General Degree & $\lceil N/2 \rceil$ Upper Bound -/

/-- Updating a matching `μ` by pairing two distinct single vertices `u ≠ v` yields a valid
involutive matching. -/
def Matching.pairSingles {α : Type*} [DecidableEq α] (μ : Matching α) {u v : α}
    (huv : u ≠ v) (hu : μ.val u = u) (hv : μ.val v = v) : Matching α :=
  ⟨μ.val.trans (Equiv.swap u v), by
    intro x
    simp only [Equiv.trans_apply]
    by_cases hxu : μ.val x = u
    · have hx : x = u := by
        have := congrArg μ.val hxu
        simpa [μ.prop x, hu] using this
      subst hx
      rw [hu, Equiv.swap_apply_left, hv, Equiv.swap_apply_right]
    · by_cases hxv : μ.val x = v
      · have hx : x = v := by
          have := congrArg μ.val hxv
          simpa [μ.prop x, hv] using this
        subst hx
        rw [hv, Equiv.swap_apply_right, hu, Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
        have hxx : μ.val (μ.val x) = x := μ.prop x
        have hne1 : x ≠ u := fun h ↦ hxu (h ▸ hu)
        have hne2 : x ≠ v := fun h ↦ hxv (h ▸ hv)
        rw [hxx, Equiv.swap_apply_of_ne_of_ne hne1 hne2]⟩

@[simp] theorem Matching.pairSingles_left {α : Type*} [DecidableEq α] (μ : Matching α) {u v : α}
    (huv : u ≠ v) (hu : μ.val u = u) (hv : μ.val v = v) :
    (μ.pairSingles huv hu hv).val u = v := by
  simp [Matching.pairSingles, hu]

@[simp] theorem Matching.pairSingles_right {α : Type*} [DecidableEq α] (μ : Matching α) {u v : α}
    (huv : u ≠ v) (hu : μ.val u = u) (hv : μ.val v = v) :
    (μ.pairSingles huv hu hv).val v = u := by
  simp [Matching.pairSingles, hv]

theorem Matching.pairSingles_of_ne {α : Type*} [DecidableEq α] (μ : Matching α) {u v x : α}
    (huv : u ≠ v) (hu : μ.val u = u) (hv : μ.val v = v) (hxu : x ≠ u) (hxv : x ≠ v) :
    (μ.pairSingles huv hu hv).val x = μ.val x := by
  simp only [Matching.pairSingles, Equiv.trans_apply]
  have h1 : μ.val x ≠ u := fun h ↦ hxu (by simpa [μ.prop x, hu] using congrArg μ.val h)
  have h2 : μ.val x ≠ v := fun h ↦ hxv (by simpa [μ.prop x, hv] using congrArg μ.val h)
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

/-- Number of matched (non-fixed) agents in a matching `μ`. -/
def Matching.matchedCard {α : Type*} [Fintype α] [DecidableEq α] (μ : Matching α) : ℕ :=
  (Finset.univ.filter (fun x : α ↦ μ.val x ≠ x)).card

theorem Matching.matchedCard_lt_pairSingles {α : Type*} [Fintype α] [DecidableEq α]
    (μ : Matching α) {u v : α} (huv : u ≠ v) (hu : μ.val u = u) (hv : μ.val v = v) :
    μ.matchedCard < (μ.pairSingles huv hu hv).matchedCard := by
  unfold Matching.matchedCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨u, ?_, by simp [hu]⟩
    simp [Matching.pairSingles_left, huv.symm]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hxu : x ≠ u := fun h ↦ hx (h ▸ hu)
    have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
    rwa [Matching.pairSingles_of_ne μ huv hu hv hxu hxv]

/-- **General Graph Degree Bound (Static Maximal-Matching Proof of Fanelli–Moscardelli Theorem 1)**:
On any finite acceptability graph `G`, if every neighbor has positive rank, every single agent `i`
has `rank i i ≤ d_i + 1`, and `d_i + 1 ≤ 2 * k` for all `i`, then a $k$-stable matching exists. -/
theorem exists_isKStable_of_self_rank_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ)
    (hpos : ∀ i j, G.Adj i j → 1 ≤ rank i j)
    (hself : ∀ i, rank i i ≤ 2 * k) :
    ∃ μ : Matching α, IsKStable G rank k μ := by
  classical
  let Good : Finset (Matching α) :=
    Finset.univ.filter (fun μ : Matching α ↦
      IsAcceptable G μ ∧ ∀ i, μ.val i ≠ i → rank i (μ.val i) ≤ k)
  have hGood_ne : Good.Nonempty := by
    refine ⟨emptyMatching α, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isAcceptable_emptyMatching G, fun i hi ↦ (hi rfl).elim⟩⟩
  obtain ⟨μ, hμ_mem, hμ_max⟩ := Good.exists_max_image Matching.matchedCard hGood_ne
  rcases (Finset.mem_filter.mp hμ_mem).2 with ⟨hacc, hband⟩
  refine ⟨μ, hacc, fun i j hblock ↦ ?_⟩
  rcases hblock with ⟨hadj, hne_mu, hi, hj⟩
  have hij : i ≠ j := G.ne_of_adj hadj
  have hpos_ij := hpos i j hadj
  have hpos_ji := hpos j i hadj.symm
  have hui : μ.val i = i := by
    by_contra hni
    have := hband i hni
    omega
  have huj : μ.val j = j := by
    by_contra hnj
    have := hband j hnj
    omega
  have hsi := hself i
  have hsj := hself j
  have hri : rank i j ≤ k := by rw [hui] at hi; omega
  have hrj : rank j i ≤ k := by rw [huj] at hj; omega
  let μ' := μ.pairSingles hij hui huj
  have hμ'_mem : μ' ∈ Good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro x
      by_cases hxi : x = i
      · subst hxi; exact Or.inr (by simpa [μ'] using hadj)
      · by_cases hxj : x = j
        · subst hxj; exact Or.inr (by simpa [μ'] using hadj.symm)
        · rw [Matching.pairSingles_of_ne μ hij hui huj hxi hxj]
          exact hacc x
    · intro x hx
      by_cases hxi : x = i
      · subst hxi; simpa [μ'] using hri
      · by_cases hxj : x = j
        · subst hxj; simpa [μ'] using hrj
        · rw [Matching.pairSingles_of_ne μ hij hui huj hxi hxj] at hx ⊢
          exact hband x hx
  have hle := hμ_max μ' hμ'_mem
  exact absurd (μ.matchedCard_lt_pairSingles hij hui huj) (not_lt_of_ge hle)

/-- **Fanelli–Moscardelli Complete-Graph Upper Bound**: For every `n ≥ 1`,
`stabilityThreshold n ≤ (n + 1) / 2`. -/
theorem stabilityThreshold_le_ceil_half {n : ℕ} (hn : 1 ≤ n) :
    stabilityThreshold n ≤ (n + 1) / 2 := by
  apply stabilityThreshold_le (by omega)
  intro p
  apply exists_isKStable_of_self_rank_le ⊤ p.partnerRank ((n + 1) / 2)
  · intro i j _; exact p.partnerRank_pos i j
  · intro i; rw [p.partnerRank_self]; omega

/-! ### 3. Exact Small-Market Thresholds ($N = 3, 4, 5, 6$) -/

/-- `stabilityThreshold 3 = 2`. -/
theorem stabilityThreshold_three : stabilityThreshold 3 = 2 := by
  apply Nat.le_antisymm
  · exact stabilityThreshold_le_ceil_half (by decide)
  · have h := le_stabilityThreshold_of_witness CompleteProfile.cyclicThree (fun μ ↦ by
      rw [isKStable_one]
      exact CompleteProfile.not_isStable_cyclicThree μ)
    exact h

/-- `stabilityThreshold 4 = 2`. -/
theorem stabilityThreshold_four : stabilityThreshold 4 = 2 := by
  apply Nat.le_antisymm
  · exact stabilityThreshold_le_ceil_half (by decide)
  · have h := stabilityThreshold_mono (m := 3) (n := 4) (by decide)
    rw [stabilityThreshold_three] at h
    exact h

/-- Explicit 5-agent complete profile with no 2-stable matching (`K(5) ≥ 3`).
Zero-based ranks (one-based minus 1):
- Agent 0: `[4, 0, 1, 2, 3]` (partnerRanks `[5, 1, 2, 3, 4]`)
- Agent 1: `[0, 4, 2, 1, 3]` (partnerRanks `[1, 5, 3, 2, 4]`)
- Agent 2: `[3, 1, 4, 0, 2]` (partnerRanks `[4, 2, 5, 1, 3]`)
- Agent 3: `[1, 3, 2, 4, 0]` (partnerRanks `[2, 4, 3, 5, 1]`)
- Agent 4: `[3, 1, 0, 2, 4]` (partnerRanks `[4, 2, 1, 3, 5]`) -/
def CompleteProfile.fiveWitness : CompleteProfile 5 where
  rank := ![
    ⟨![4, 0, 1, 2, 3], ![1, 2, 3, 4, 0], by decide, by decide⟩,
    ⟨![0, 4, 2, 1, 3], ![0, 3, 2, 4, 1], by decide, by decide⟩,
    ⟨![3, 1, 4, 0, 2], ![3, 1, 4, 0, 2], by decide, by decide⟩,
    ⟨![1, 3, 2, 4, 0], ![4, 0, 2, 1, 3], by decide, by decide⟩,
    ⟨![3, 1, 0, 2, 4], ![2, 1, 3, 0, 4], by decide, by decide⟩
  ]
  self_last := by decide

/-- No matching on 5 agents is 2-stable for `fiveWitness`. -/
theorem CompleteProfile.not_isTwoStable_fiveWitness :
    ∀ μ : Matching (Fin 5), ¬ IsKStable ⊤ CompleteProfile.fiveWitness.partnerRank 2 μ := by
  unfold IsKStable IsAcceptable IsKBlockingPair
  decide

/-- `stabilityThreshold 5 = 3`. -/
theorem stabilityThreshold_five : stabilityThreshold 5 = 3 := by
  apply Nat.le_antisymm
  · exact stabilityThreshold_le_ceil_half (by decide)
  · exact le_stabilityThreshold_of_witness CompleteProfile.fiveWitness
      CompleteProfile.not_isTwoStable_fiveWitness

/-- `stabilityThreshold 6 = 3`. -/
theorem stabilityThreshold_six : stabilityThreshold 6 = 3 := by
  apply Nat.le_antisymm
  · exact stabilityThreshold_le_ceil_half (by decide)
  · have h := stabilityThreshold_mono (m := 5) (n := 6) (by decide)
    rw [stabilityThreshold_five] at h
    exact h

end Roommates

end
