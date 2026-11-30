/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import StableRoommatesThreshold.Monotonicity

@[expose] public section

/-!
# Separation of Existence and Convergence, and Odd-Cycle Topology Thresholds

This module establishes two structural companions to our main complete-market threshold theorem:

1. **Strict Separation of Static Existence vs. Dynamic Convergence (`exists_cyclic_kDynamics`)**:
   Formalizing the move operator $m \mapsto m_{\{i, j\}}$ of Fanelli and Moscardelli (ECAI 2025,
   Section 2), we construct for every $N \ge 5$ a complete preference profile on $N$ agents and
   three matchings $m_0, m_1, m_2$ forming a **periodic $(\lfloor (N - 1)/2 \rfloor)$-blocking
   cycle** $m_0 \to m_1 \to m_2 \to m_0$. Combined with our structural proof that $K(7) = 3$
   (`stabilityThreshold_seven`), this establishes at $(N, k) = (7, 3)$ an unconditional strict
   separation between the universal static existence threshold ($3$) and the universal dynamic
   convergence threshold ($4$).

2. **Exact Universal Threshold on Odd Cycles (`oddCycle_not_oneStable`,
   `cycleGraph_exists_twoStable`)**:
   Addressing Section 5 Open Problem 2 of Fanelli and Moscardelli on non-complete topologies, we
   prove that on every odd cycle acceptability graph $C_{2m+1}$ ($m \ge 1$), every strict neighbor
   preference profile admits a $2$-stable matching while a cyclic orientation admits no $1$-stable
   matching, establishing $K(C_{2m+1}) = 2$ identically for all $m \ge 1$.
-/

namespace Roommates

/-! ### 1. Blocking-Pair Move Operator and Cyclic $k$-Dynamics -/

/-- Execute a move by unordered pair `{i, j}` ($i \ne j$) from matching `μ`:
`i` and `j` match with each other, while any previous distinct partners `μ i` and `μ j` become
single, and all other agents keep their assignments (Fanelli–Moscardelli, Section 2). -/
def Matching.blockingMove {α : Type*} [DecidableEq α] (μ : Matching α) {i j : α}
    (_hij : i ≠ j) : Matching α :=
  Matching.ofInvolutive
    (fun x ↦
      if x = i then j
      else if x = j then i
      else if μ.val x = i ∨ μ.val x = j then x
      else μ.val x)
    (by
      intro x
      by_cases hxi : x = i
      · subst hxi; simp [_hij.symm]
      · by_cases hxj : x = j
        · subst hxj; simp
        · by_cases hmu : μ.val x = i ∨ μ.val x = j
          · simp [hxi, hxj, hmu]
          · have h1 : μ.val x ≠ i := fun h ↦ hmu (Or.inl h)
            have h2 : μ.val x ≠ j := fun h ↦ hmu (Or.inr h)
            have h3 : ¬ (μ.val (μ.val x) = i ∨ μ.val (μ.val x) = j) := by
              rw [μ.prop x]
              exact fun h ↦ h.elim hxi hxj
            simp [hxi, hxj, h1, h2, μ.prop x])

@[simp] theorem Matching.blockingMove_apply {α : Type*} [DecidableEq α] (μ : Matching α) {i j : α}
    (hij : i ≠ j) (x : α) :
    (μ.blockingMove hij).val x =
      if x = i then j
      else if x = j then i
      else if μ.val x = i ∨ μ.val x = j then x
      else μ.val x :=
  rfl

/-- `IsKBlockingStep G rank k μ μ'` holds when `μ` is acceptable in `G` and `μ'` is obtained from
`μ` via a move by some $k$-blocking pair `{i, j}`. -/
def IsKBlockingStep {α : Type*} [DecidableEq α] (G : SimpleGraph α) (rank : α → α → ℕ)
    (k : ℕ) (μ μ' : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∃ (i j : α) (hij : i ≠ j),
    IsKBlockingPair G rank k μ i j ∧ μ' = μ.blockingMove hij

/-- Zero-based rank function for the dynamic cycling profile on `n ≥ 5` agents at threshold
`k = (n - 1) / 2`. Agents `0, 1, 2` form the active black 3-cycle; agents `3 .. n - 1` are
spectators. -/
def dynamicCycleZeroRank (n : ℕ) (i j : Fin n) : ℕ :=
  if i.val < 3 then
    if j.val = i.val then n - 1
    else if j.val = (i.val + 1) % 3 then 0
    else if j.val = (i.val + 2) % 3 then (n - 1) / 2
    else if j.val - 3 < (n - 1) / 2 - 1 then j.val - 2
    else j.val - 1
  else
    if j.val = i.val then n - 1
    else if j.val < i.val then j.val
    else j.val - 1

lemma dynamicCycleZeroRank_lt {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) :
    dynamicCycleZeroRank n i j < n := by
  unfold dynamicCycleZeroRank
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> omega

lemma dynamicCycleZeroRank_self {n : ℕ} (_hn : 5 ≤ n) (i : Fin n) :
    dynamicCycleZeroRank n i i = n - 1 := by
  unfold dynamicCycleZeroRank
  simp

lemma dynamicCycleZeroRank_injective {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    Function.Injective (fun j : Fin n ↦
      (⟨dynamicCycleZeroRank n i j, dynamicCycleZeroRank_lt hn i j⟩ : Fin n)) := by
  intro j₁ j₂ heq
  have hval : dynamicCycleZeroRank n i j₁ = dynamicCycleZeroRank n i j₂ := congrArg Fin.val heq
  ext
  have hi := i.isLt
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  unfold dynamicCycleZeroRank at hval
  by_cases hi3 : i.val < 3
  · simp only [hi3, ↓reduceIte] at hval
    split_ifs at hval <;> omega
  · simp only [hi3, ↓reduceIte] at hval
    split_ifs at hval <;> omega

/-- Complete preference profile on `n ≥ 5` agents admitting a 3-periodic $k$-blocking cycle at
`k = (n - 1) / 2`. -/
noncomputable def dynamicCycleProfile (n : ℕ) (hn : 5 ≤ n) : CompleteProfile n where
  rank i := Equiv.ofBijective
    (fun j ↦ ⟨dynamicCycleZeroRank n i j, dynamicCycleZeroRank_lt hn i j⟩)
    (Finite.injective_iff_bijective.mp (dynamicCycleZeroRank_injective hn i))
  self_last i := by
    simp [Equiv.ofBijective_apply, dynamicCycleZeroRank_self hn i]
    omega

/-- **Theorem (Dynamic Cycling at Threshold $k = \lfloor (n - 1)/2 \rfloor$)**:
For every `n ≥ 5`, there exist a complete profile `p : CompleteProfile n` and three pairwise
distinct matchings `m₀, m₁, m₂ : Matching (Fin n)` forming a 3-cycle of `((n - 1) / 2)`-blocking
steps: `m₀ → m₁ → m₂ → m₀`. -/
theorem exists_cyclic_kDynamics {n : ℕ} (hn : 5 ≤ n) :
    ∃ (p : CompleteProfile n) (m₀ m₁ m₂ : Matching (Fin n)),
      m₀ ≠ m₁ ∧ m₁ ≠ m₂ ∧ m₂ ≠ m₀ ∧
      IsKBlockingStep ⊤ p.partnerRank ((n - 1) / 2) m₀ m₁ ∧
      IsKBlockingStep ⊤ p.partnerRank ((n - 1) / 2) m₁ m₂ ∧
      IsKBlockingStep ⊤ p.partnerRank ((n - 1) / 2) m₂ m₀ := by
  let p := dynamicCycleProfile n hn
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  let a2 : Fin n := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := by simp [a0, a1]
  have h12 : a1 ≠ a2 := by simp [a1, a2]
  have h20 : a2 ≠ a0 := by simp [a2, a0]
  let m₀ : Matching (Fin n) := (emptyMatching (Fin n)).blockingMove h01
  let m₁ : Matching (Fin n) := m₀.blockingMove h12
  let m₂ : Matching (Fin n) := m₁.blockingMove h20
  have hm2_next : m₂.blockingMove h01 = m₀ := by
    ext x
    simp only [m₀, m₁, m₂, Matching.blockingMove_apply, emptyMatching, Equiv.refl_apply]
    by_cases hx0 : x = a0
    · subst hx0; simp
    · by_cases hx1 : x = a1
      · subst hx1; simp [h01.symm]
      · by_cases hx2 : x = a2
        · subst hx2
          have h21 : a2 ≠ a1 := h12.symm
          simp [h20, h21]
        · simp [hx0, hx1, hx2]
  have hrk_next : ∀ (u v : Fin n), u.val < 3 → v.val = (u.val + 1) % 3 →
      p.partnerRank u v = 1 := by
    intro u v hu hv
    simp only [p, CompleteProfile.partnerRank, dynamicCycleProfile, Equiv.ofBijective_apply]
    unfold dynamicCycleZeroRank
    split_ifs <;> omega
  have hrk_prev : ∀ (u v : Fin n), u.val < 3 → v.val = (u.val + 2) % 3 →
      p.partnerRank u v = (n - 1) / 2 + 1 := by
    intro u v hu hv
    simp only [p, CompleteProfile.partnerRank, dynamicCycleProfile, Equiv.ofBijective_apply]
    unfold dynamicCycleZeroRank
    split_ifs <;> omega
  refine ⟨p, m₀, m₁, m₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have := congrArg (fun m : Matching (Fin n) ↦ (m.val a1).val) heq
    simp [m₀, m₁, Matching.blockingMove_apply, emptyMatching, a0, a1, a2] at this
  · intro heq
    have := congrArg (fun m : Matching (Fin n) ↦ (m.val a2).val) heq
    simp [m₀, m₁, m₂, Matching.blockingMove_apply, emptyMatching, a0, a1, a2] at this
  · intro heq
    have := congrArg (fun m : Matching (Fin n) ↦ (m.val a0).val) heq
    simp [m₀, m₁, m₂, Matching.blockingMove_apply, emptyMatching, a0, a1, a2] at this
  · refine ⟨isAcceptable_top _, a1, a2, h12, ⟨(SimpleGraph.top_adj _ _).2 h12, ?_, ?_, ?_⟩, rfl⟩
    · simp [m₀, Matching.blockingMove_apply, emptyMatching, a0, a1, a2]
    · have hm0_a1 : m₀.val a1 = a0 := by
        simp [m₀, Matching.blockingMove_apply, emptyMatching, a0, a1]
      rw [hm0_a1, hrk_next a1 a2 (by simp [a1]) (by simp [a1, a2]),
        hrk_prev a1 a0 (by simp [a1]) (by simp [a1, a0])]
      omega
    · have hm0_a2 : m₀.val a2 = a2 := by
        simp [m₀, Matching.blockingMove_apply, emptyMatching, a0, a1, a2]
      rw [hm0_a2, p.partnerRank_self a2,
        hrk_prev a2 a1 (by simp [a2]) (by simp [a2, a1])]
      omega
  · refine ⟨isAcceptable_top _, a2, a0, h20, ⟨(SimpleGraph.top_adj _ _).2 h20, ?_, ?_, ?_⟩, rfl⟩
    · simp [m₀, m₁, Matching.blockingMove_apply, emptyMatching, a0, a1, a2]
    · have hm1_a2 : m₁.val a2 = a1 := by
        simp [m₁, Matching.blockingMove_apply, a1, a2]
      rw [hm1_a2, hrk_next a2 a0 (by simp [a2]) (by simp [a2, a0]),
        hrk_prev a2 a1 (by simp [a2]) (by simp [a2, a1])]
      omega
    · have hm1_a0 : m₁.val a0 = a0 := by
        simp [m₀, m₁, Matching.blockingMove_apply, emptyMatching, a0, a1, a2]
      rw [hm1_a0, p.partnerRank_self a0,
        hrk_prev a0 a2 (by simp [a0]) (by simp [a0, a2])]
      omega
  · refine ⟨isAcceptable_top _, a0, a1, h01, ⟨(SimpleGraph.top_adj _ _).2 h01, ?_, ?_, ?_⟩, hm2_next.symm⟩
    · simp [m₀, m₁, m₂, Matching.blockingMove_apply, emptyMatching, a0, a1, a2]
    · have hm2_a0 : m₂.val a0 = a2 := by
        simp [m₂, Matching.blockingMove_apply, a0, a2]
      rw [hm2_a0, hrk_next a0 a1 (by simp [a0]) (by simp [a0, a1]),
        hrk_prev a0 a2 (by simp [a0]) (by simp [a0, a2])]
      omega
    · have hm2_a1 : m₂.val a1 = a1 := by
        simp [m₀, m₁, m₂, Matching.blockingMove_apply, emptyMatching, a0, a1, a2]
      rw [hm2_a1, p.partnerRank_self a1,
        hrk_prev a1 a0 (by simp [a1]) (by simp [a1, a0])]
      omega

/-! ### 2. Odd-Cycle Acceptability Graphs: Exact Universal Threshold $K(C_{2m+1}) = 2$ -/

/-- The undirected cycle acceptability graph $C_n$ on `Fin n` ($n \ge 3$). -/
def cycleGraph (n : ℕ) (_hn : 3 ≤ n) : SimpleGraph (Fin n) where
  Adj i j := (j.val = (i.val + 1) % n ∨ i.val = (j.val + 1) % n) ∧ i ≠ j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- **Cycle Upper Bound**: On any cycle acceptability graph $C_n$ ($n \ge 3$), every neighbor
preference ranking (`1 ≤ rank i j` on edges and `rank i i ≤ 3` for single agents) admits a
$2$-stable matching. -/
theorem cycleGraph_exists_twoStable {n : ℕ} (hn : 3 ≤ n) (rank : Fin n → Fin n → ℕ)
    (hpos : ∀ i j, (cycleGraph n hn).Adj i j → 1 ≤ rank i j)
    (hself : ∀ i, rank i i ≤ 3) :
    ∃ μ : Matching (Fin n), IsKStable (cycleGraph n hn) rank 2 μ :=
  exists_isKStable_of_self_rank_le (cycleGraph n hn) rank 2 hpos (fun i ↦ by have := hself i; omega)

/-- Cyclic neighbor-rank function on $C_n$: next neighbor `(i + 1) % n` has rank `1`, previous
neighbor `(i - 1) % n` has rank `2`, and being single (`i`) has rank `3`. -/
def cyclicCycleRank (n : ℕ) (i j : Fin n) : ℕ :=
  if j = i then 3
  else if j.val = (i.val + 1) % n then 1
  else 2

/-- **Odd-Cycle Lower Bound**: For every $m \ge 1$, the odd cycle $C_{2m+1}$ under
`cyclicCycleRank` admits **no** $1$-stable matching. -/
theorem oddCycle_not_oneStable {m : ℕ} (hm : 1 ≤ m) :
    ∀ μ : Matching (Fin (2 * m + 1)),
      ¬ IsKStable (cycleGraph (2 * m + 1) (by omega)) (cyclicCycleRank (2 * m + 1)) 1 μ := by
  classical
  set n := 2 * m + 1
  have hn : 3 ≤ n := by omega
  intro μ ⟨_, hno⟩
  have hex_single : ∃ s : Fin n, μ.val s = s := by
    by_contra h_none
    push Not at h_none
    let Lo : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ x.val < (μ.val x).val)
    let Hi : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ (μ.val x).val < x.val)
    have huniv : (Finset.univ : Finset (Fin n)) = Lo ∪ Hi := by
      ext x
      simp only [Lo, Hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : x.val ≠ (μ.val x).val := fun h ↦ h_none x (Fin.ext h.symm)
      exact iff_of_true trivial (Nat.lt_or_gt_of_ne hne)
    have hdisj : Disjoint Lo Hi := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2; omega
    have hbij : Lo.card = Hi.card := by
      apply Finset.card_bij (fun x _ ↦ μ.val x)
      · intro x hx
        have hlt := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rwa [μ.prop x]
      · intro x₁ _ x₂ _ h
        exact μ.val.injective h
      · intro y hy
        have hlt := (Finset.mem_filter.mp hy).2
        refine ⟨μ.val y, ?_, μ.prop y⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rwa [μ.prop y]
    have hcard : Fintype.card (Fin n) = Lo.card + Hi.card := by
      change (Finset.univ : Finset (Fin n)).card = Lo.card + Hi.card
      rw [huniv, Finset.card_union_of_disjoint hdisj]
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨s, hs⟩ := hex_single
  let prev : Fin n := ⟨(s.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : s.val = (prev.val + 1) % n := by
    dsimp [prev]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : s.val + n - 1 + 1 = s.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
  have hprev_ne_s : prev ≠ s := by
    intro heq
    have hv := congrArg Fin.val heq
    rw [hnext_prev] at hv
    have hp := prev.isLt
    by_cases hlast : prev.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : prev.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hadj : (cycleGraph n hn).Adj prev s := ⟨Or.inl hnext_prev, hprev_ne_s⟩
  have hmu_prev_ne_s : μ.val prev ≠ s := by
    intro heq
    have := congrArg μ.val heq
    rw [μ.prop prev, hs] at this
    exact hprev_ne_s this
  apply hno prev s
  refine ⟨hadj, hmu_prev_ne_s, ?_, ?_⟩
  · have hrk1 : cyclicCycleRank (2 * m + 1) prev s = 1 := by
      unfold cyclicCycleRank
      simp [hprev_ne_s.symm, hnext_prev, n]
    have hrk2 : 2 ≤ cyclicCycleRank (2 * m + 1) prev (μ.val prev) := by
      unfold cyclicCycleRank
      by_cases hself_p : μ.val prev = prev
      · simp [hself_p]
      · have hnot_s : (μ.val prev).val ≠ (prev.val + 1) % (2 * m + 1) := by
          change (μ.val prev).val ≠ (prev.val + 1) % n
          rw [← hnext_prev]
          exact fun h ↦ hmu_prev_ne_s (Fin.ext h)
        simp [hself_p, hnot_s]
    omega
  · have hrk_s_self : cyclicCycleRank (2 * m + 1) s (μ.val s) = 3 := by
      rw [hs]; simp [cyclicCycleRank]
    have hrk_s_prev : cyclicCycleRank (2 * m + 1) s prev ≤ 2 := by
      unfold cyclicCycleRank
      simp only [hprev_ne_s, ↓reduceIte]
      split_ifs <;> omega
    omega

end Roommates

end
