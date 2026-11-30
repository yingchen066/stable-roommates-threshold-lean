/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import StableRoommatesThreshold.EvenStructure

@[expose] public section

/-!
# Surgical Combinators, Pariah Rank Exclusion, and Odd-Cycle Path Splits ($N = 2m,\; m \ge 4$)

Building on `EvenStructure`, this module establishes:
1. Reusable `1`-edge (`surgeryOneEdge`) and `2`-edge (`surgeryTwoEdge`) surgical matching
   constructors on `EvenCounterexampleCtx n m`;
2. **Universal Pariah Rank Exclusion (`not_rank_pariah_le_k`)**: every matched agent `b ∈ c.R`
   satisfies `m ≤ c.p.partnerRank b c.pariah`;
3. **Improved Core Cardinality Bound (`card_U_le_m_add_one`)**: `c.U.card ≤ m + 1` for all `m ≥ 4`,
   immediately eliminating `(m = 4, |U| = 6)` and `(m = 6, |U| = 8)`;
4. **Canonical `g`-Path Splits (`IsGPathSplit`)** on `c.U'.erase u₁` for `c.U.card ∈ {4, 6}`.
-/

namespace Roommates

namespace EvenCounterexampleCtx

variable {n m : ℕ} (c : EvenCounterexampleCtx n m)

/-! ### 1. Reusable 1-Edge Surgical Matching `surgeryOneEdge` -/

/-- One-edge surgical matching on `c`: pairs `u ↔ a`, `c.pariah ↔ c.μ₁ a`, applies `μ_S` on
`c.U'.erase u`, and keeps `c.μ₁` on `c.R \ {a, c.μ₁ a}`. -/
noncomputable def surgeryOneEdge {u a : Fin n} (hu : u ∈ c.U') (ha : a ∈ c.R)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u, μ_S.val x = x) : Matching (Fin n) :=
  let b := c.μ₁.val a
  have hbR : b ∈ c.R := c.closed_R ha
  have hab : a ≠ b := fun h ↦ (c.mem_R_iff.mp ha) h.symm
  have huU : u ∈ c.U := (c.mem_U'_iff.mp hu).2
  have hup : u ≠ c.pariah := (c.mem_U'_iff.mp hu).1
  have hinv : ∀ x, x ∉ ({a, b} : Finset (Fin n)) → c.μ₁.val x ∉ ({a, b} : Finset (Fin n)) := by
    intro x hx hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hmem
    rcases hmem with h1 | h2
    · exact hx (Or.inr (by have := congrArg c.μ₁.val h1; rwa [c.μ₁.prop x] at this))
    · exact hx (Or.inl (by
        have := congrArg c.μ₁.val h2; dsimp [b] at this; rwa [c.μ₁.prop x, c.μ₁.prop a] at this))
  let μ_clear := Matching.clearOn ({a, b} : Finset (Fin n)) c.μ₁ hinv
  have hclear_fix : ∀ x ∈ c.U'.erase u, μ_clear.val x = x := by
    intro x hx
    have hxU : x ∈ c.U := (c.mem_U'_iff.mp (Finset.mem_of_mem_erase hx)).2
    rw [Matching.clearOn_apply_not_mem _ _ _ (by simp [c.ne_of_U_R hxU ha, c.ne_of_U_R hxU hbR])]
    exact c.fix_U hxU
  let μ_base := Matching.disjointComp (c.U'.erase u) μ_clear μ_S hclear_fix hfixS
  have hfix4 : ∀ z, (z = u ∨ z = a ∨ z = c.pariah ∨ z = b) → μ_base.val z = z := by
    intro z hz
    rcases hz with hz | hz | hz | hz <;> rw [hz]
    · rw [Matching.disjointComp_apply_not_mem _ _ _ _ _ (Finset.notMem_erase u _),
        Matching.clearOn_apply_not_mem _ _ _ (by simp [c.ne_of_U_R huU ha, c.ne_of_U_R huU hbR])]
      exact c.fix_U huU
    · have ha_not : a ∉ c.U'.erase u := fun h ↦
        c.ne_of_U_R (c.mem_U'_iff.mp (Finset.mem_of_mem_erase h)).2 ha rfl
      rw [Matching.disjointComp_apply_not_mem _ _ _ _ _ ha_not]
      exact Matching.clearOn_apply_mem _ _ _ (by simp)
    · have hp_not : c.pariah ∉ c.U'.erase u := fun h ↦
        c.pariah_not_mem_U' (Finset.mem_of_mem_erase h)
      rw [Matching.disjointComp_apply_not_mem _ _ _ _ _ hp_not,
        Matching.clearOn_apply_not_mem _ _ _
          (by simp [c.ne_of_U_R c.pariah_mem ha, c.ne_of_U_R c.pariah_mem hbR])]
      exact c.fix_U c.pariah_mem
    · have hb_not : b ∉ c.U'.erase u := fun h ↦
        c.ne_of_U_R (c.mem_U'_iff.mp (Finset.mem_of_mem_erase h)).2 hbR rfl
      rw [Matching.disjointComp_apply_not_mem _ _ _ _ _ hb_not]
      exact Matching.clearOn_apply_mem _ _ _ (by simp)
  Matching.addTwoPairs u a c.pariah b μ_base
    (c.ne_of_U_R huU ha) (c.ne_of_U_R c.pariah_mem hbR)
    hup (c.ne_of_U_R huU hbR) (c.ne_of_U_R c.pariah_mem ha).symm hab hfix4

lemma surgeryOneEdge_apply_u {u a : Fin n} (hu : u ∈ c.U') (ha : a ∈ c.R)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u, μ_S.val x = x) :
    (c.surgeryOneEdge hu ha μ_S hfixS).val u = a := by
  unfold surgeryOneEdge
  dsimp only
  rw [Matching.addTwoPairs_apply]
  simp

lemma surgeryOneEdge_apply_a {u a : Fin n} (hu : u ∈ c.U') (ha : a ∈ c.R)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u, μ_S.val x = x) :
    (c.surgeryOneEdge hu ha μ_S hfixS).val a = u := by
  have huU : u ∈ c.U := (c.mem_U'_iff.mp hu).2
  unfold surgeryOneEdge
  dsimp only
  rw [Matching.addTwoPairs_apply]
  simp [(c.ne_of_U_R huU ha).symm]

lemma surgeryOneEdge_apply_pariah {u a : Fin n} (hu : u ∈ c.U') (ha : a ∈ c.R)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u, μ_S.val x = x) :
    (c.surgeryOneEdge hu ha μ_S hfixS).val c.pariah = c.μ₁.val a := by
  have hup : u ≠ c.pariah := (c.mem_U'_iff.mp hu).1
  unfold surgeryOneEdge
  dsimp only
  rw [Matching.addTwoPairs_apply]
  simp [hup.symm, c.ne_of_U_R c.pariah_mem ha]

lemma surgeryOneEdge_apply_mate {u a : Fin n} (hu : u ∈ c.U') (ha : a ∈ c.R)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u, μ_S.val x = x) :
    (c.surgeryOneEdge hu ha μ_S hfixS).val (c.μ₁.val a) = c.pariah := by
  have hbR : c.μ₁.val a ∈ c.R := c.closed_R ha
  have hab : a ≠ c.μ₁.val a := fun h ↦ (c.mem_R_iff.mp ha) h.symm
  have huU : u ∈ c.U := (c.mem_U'_iff.mp hu).2
  unfold surgeryOneEdge
  dsimp only
  rw [Matching.addTwoPairs_apply]
  simp [(c.ne_of_U_R huU hbR).symm, hab.symm, (c.ne_of_U_R c.pariah_mem hbR).symm]

lemma surgeryOneEdge_apply_mem_erase {u a : Fin n} (hu : u ∈ c.U') (ha : a ∈ c.R)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u, μ_S.val x = x)
    {x : Fin n} (hx : x ∈ c.U'.erase u) :
    (c.surgeryOneEdge hu ha μ_S hfixS).val x = μ_S.val x := by
  have hxu : x ≠ u := Finset.ne_of_mem_erase hx
  have hxU' : x ∈ c.U' := Finset.mem_of_mem_erase hx
  have hxp : x ≠ c.pariah := (c.mem_U'_iff.mp hxU').1
  have hxU : x ∈ c.U := (c.mem_U'_iff.mp hxU').2
  have hbR : c.μ₁.val a ∈ c.R := c.closed_R ha
  unfold surgeryOneEdge
  dsimp only
  rw [Matching.addTwoPairs_apply]
  simp only [hxu, c.ne_of_U_R hxU ha, hxp, c.ne_of_U_R hxU hbR, ↓reduceIte]
  exact Matching.disjointComp_apply_mem _ _ _ _ _ hx

lemma surgeryOneEdge_apply_R_other {u a : Fin n} (hu : u ∈ c.U') (ha : a ∈ c.R)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u, μ_S.val x = x)
    {x : Fin n} (hxR : x ∈ c.R) (hxa : x ≠ a) (hxb : x ≠ c.μ₁.val a) :
    (c.surgeryOneEdge hu ha μ_S hfixS).val x = c.μ₁.val x := by
  have huU : u ∈ c.U := (c.mem_U'_iff.mp hu).2
  have hx_not : x ∉ c.U'.erase u := fun h ↦
    c.ne_of_U_R (c.mem_U'_iff.mp (Finset.mem_of_mem_erase h)).2 hxR rfl
  unfold surgeryOneEdge
  dsimp only
  rw [Matching.addTwoPairs_apply]
  simp only [(c.ne_of_U_R huU hxR).symm, hxa, (c.ne_of_U_R c.pariah_mem hxR).symm, hxb, ↓reduceIte]
  rw [Matching.disjointComp_apply_not_mem _ _ _ _ _ hx_not]
  exact Matching.clearOn_apply_not_mem _ _ _ (by simp [hxa, hxb])

attribute [irreducible] surgeryOneEdge

/-! ### 2. Reusable 2-Edge Surgical Matching `surgeryTwoEdge` -/

/-- Two-edge surgical matching on `c`: for two distinct `M₁`-edges `{a₁, μ₁ a₁}` and `{a₂, μ₁ a₂}`,
pairs `u₁ ↔ a₂`, `c.pariah ↔ a₁`, `c.μ₁ a₁ ↔ c.μ₁ a₂`, applies `μ_S` on `c.U'.erase u₁`, and keeps
`c.μ₁` on `c.R \ {a₁, μ₁ a₁, a₂, μ₁ a₂}`. -/
noncomputable def surgeryTwoEdge {u₁ a₁ a₂ : Fin n}
    (hu₁ : u₁ ∈ c.U') (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u₁, μ_S.val x = x) : Matching (Fin n) :=
  let b₁ := c.μ₁.val a₁
  let b₂ := c.μ₁.val a₂
  have hb₁R : b₁ ∈ c.R := c.closed_R ha₁
  have hb₂R : b₂ ∈ c.R := c.closed_R ha₂
  have hab₁ : a₁ ≠ b₁ := fun h ↦ (c.mem_R_iff.mp ha₁) h.symm
  have hab₂ : a₂ ≠ b₂ := fun h ↦ (c.mem_R_iff.mp ha₂) h.symm
  have hb₁a₂ : b₁ ≠ a₂ := fun h ↦ hne_m (by have := congrArg c.μ₁.val h; rwa [c.μ₁.prop a₁] at this)
  have hb₁b₂ : b₁ ≠ b₂ := fun h ↦ hne_a (c.μ₁.val.injective h)
  have hu₁U : u₁ ∈ c.U := (c.mem_U'_iff.mp hu₁).2
  have hu₁p : u₁ ≠ c.pariah := (c.mem_U'_iff.mp hu₁).1
  let Q : Finset (Fin n) := {a₁, b₁, a₂, b₂}
  have hinvQ : ∀ x, x ∉ Q → c.μ₁.val x ∉ Q := by
    intro x hx hmem
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx hmem
    rcases hmem with h | h | h | h
    · exact hx (Or.inr (Or.inl (by have := congrArg c.μ₁.val h; rwa [c.μ₁.prop x] at this)))
    · exact hx (Or.inl (by
        have := congrArg c.μ₁.val h; dsimp [b₁] at this; rwa [c.μ₁.prop x, c.μ₁.prop a₁] at this))
    · exact hx (Or.inr (Or.inr (Or.inr (by have := congrArg c.μ₁.val h; rwa [c.μ₁.prop x] at this))))
    · exact hx (Or.inr (Or.inr (Or.inl (by
        have := congrArg c.μ₁.val h; dsimp [b₂] at this; rwa [c.μ₁.prop x, c.μ₁.prop a₂] at this))))
  let μ_clear := Matching.clearOn Q c.μ₁ hinvQ
  have hclear_fix : ∀ x ∈ c.U'.erase u₁, μ_clear.val x = x := by
    intro x hx
    have hxU : x ∈ c.U := (c.mem_U'_iff.mp (Finset.mem_of_mem_erase hx)).2
    rw [Matching.clearOn_apply_not_mem _ _ _ (by
      simp [Q, c.ne_of_U_R hxU ha₁, c.ne_of_U_R hxU hb₁R, c.ne_of_U_R hxU ha₂, c.ne_of_U_R hxU hb₂R])]
    exact c.fix_U hxU
  let μ_comp := Matching.disjointComp (c.U'.erase u₁) μ_clear μ_S hclear_fix hfixS
  have hb₁_not : b₁ ∉ c.U'.erase u₁ := fun h ↦
    c.ne_of_U_R (c.mem_U'_iff.mp (Finset.mem_of_mem_erase h)).2 hb₁R rfl
  have hb₂_not : b₂ ∉ c.U'.erase u₁ := fun h ↦
    c.ne_of_U_R (c.mem_U'_iff.mp (Finset.mem_of_mem_erase h)).2 hb₂R rfl
  have hfix_b₁ : μ_comp.val b₁ = b₁ := by
    rw [Matching.disjointComp_apply_not_mem _ _ _ _ _ hb₁_not]
    exact Matching.clearOn_apply_mem _ _ _ (by simp [Q])
  have hfix_b₂ : μ_comp.val b₂ = b₂ := by
    rw [Matching.disjointComp_apply_not_mem _ _ _ _ _ hb₂_not]
    exact Matching.clearOn_apply_mem _ _ _ (by simp [Q])
  let μ_b := μ_comp.pairSingles hb₁b₂ hfix_b₁ hfix_b₂
  have hfix4 : ∀ z, (z = u₁ ∨ z = a₂ ∨ z = c.pariah ∨ z = a₁) → μ_b.val z = z := by
    intro z hz
    rcases hz with hz | hz | hz | hz <;> rw [hz]
    · rw [Matching.pairSingles_of_ne _ hb₁b₂ hfix_b₁ hfix_b₂
          (c.ne_of_U_R hu₁U hb₁R) (c.ne_of_U_R hu₁U hb₂R),
        Matching.disjointComp_apply_not_mem _ _ _ _ _ (Finset.notMem_erase u₁ _),
        Matching.clearOn_apply_not_mem _ _ _ (by
          simp [Q, c.ne_of_U_R hu₁U ha₁, c.ne_of_U_R hu₁U hb₁R,
            c.ne_of_U_R hu₁U ha₂, c.ne_of_U_R hu₁U hb₂R])]
      exact c.fix_U hu₁U
    · have ha₂_not : a₂ ∉ c.U'.erase u₁ := fun h ↦
        c.ne_of_U_R (c.mem_U'_iff.mp (Finset.mem_of_mem_erase h)).2 ha₂ rfl
      rw [Matching.pairSingles_of_ne _ hb₁b₂ hfix_b₁ hfix_b₂ hb₁a₂.symm hab₂,
        Matching.disjointComp_apply_not_mem _ _ _ _ _ ha₂_not]
      exact Matching.clearOn_apply_mem _ _ _ (by simp [Q])
    · have hp_not : c.pariah ∉ c.U'.erase u₁ := fun h ↦
        c.pariah_not_mem_U' (Finset.mem_of_mem_erase h)
      rw [Matching.pairSingles_of_ne _ hb₁b₂ hfix_b₁ hfix_b₂
          (c.ne_of_U_R c.pariah_mem hb₁R) (c.ne_of_U_R c.pariah_mem hb₂R),
        Matching.disjointComp_apply_not_mem _ _ _ _ _ hp_not,
        Matching.clearOn_apply_not_mem _ _ _ (by
          simp [Q, c.ne_of_U_R c.pariah_mem ha₁, c.ne_of_U_R c.pariah_mem hb₁R,
            c.ne_of_U_R c.pariah_mem ha₂, c.ne_of_U_R c.pariah_mem hb₂R])]
      exact c.fix_U c.pariah_mem
    · have ha₁_not : a₁ ∉ c.U'.erase u₁ := fun h ↦
        c.ne_of_U_R (c.mem_U'_iff.mp (Finset.mem_of_mem_erase h)).2 ha₁ rfl
      rw [Matching.pairSingles_of_ne _ hb₁b₂ hfix_b₁ hfix_b₂ hab₁ hne_m,
        Matching.disjointComp_apply_not_mem _ _ _ _ _ ha₁_not]
      exact Matching.clearOn_apply_mem _ _ _ (by simp [Q])
  Matching.addTwoPairs u₁ a₂ c.pariah a₁ μ_b
    (c.ne_of_U_R hu₁U ha₂) (c.ne_of_U_R c.pariah_mem ha₁)
    hu₁p (c.ne_of_U_R hu₁U ha₁) (c.ne_of_U_R c.pariah_mem ha₂).symm hne_a.symm hfix4

lemma surgeryTwoEdge_apply_u₁ {u₁ a₁ a₂ : Fin n}
    (hu₁ : u₁ ∈ c.U') (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u₁, μ_S.val x = x) :
    (c.surgeryTwoEdge hu₁ ha₁ ha₂ hne_a hne_m μ_S hfixS).val u₁ = a₂ := by
  unfold surgeryTwoEdge; dsimp only; rw [Matching.addTwoPairs_apply]; simp

lemma surgeryTwoEdge_apply_a₂ {u₁ a₁ a₂ : Fin n}
    (hu₁ : u₁ ∈ c.U') (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u₁, μ_S.val x = x) :
    (c.surgeryTwoEdge hu₁ ha₁ ha₂ hne_a hne_m μ_S hfixS).val a₂ = u₁ := by
  have hu₁U : u₁ ∈ c.U := (c.mem_U'_iff.mp hu₁).2
  unfold surgeryTwoEdge; dsimp only; rw [Matching.addTwoPairs_apply]
  simp [(c.ne_of_U_R hu₁U ha₂).symm]

lemma surgeryTwoEdge_apply_pariah {u₁ a₁ a₂ : Fin n}
    (hu₁ : u₁ ∈ c.U') (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u₁, μ_S.val x = x) :
    (c.surgeryTwoEdge hu₁ ha₁ ha₂ hne_a hne_m μ_S hfixS).val c.pariah = a₁ := by
  have hu₁p : u₁ ≠ c.pariah := (c.mem_U'_iff.mp hu₁).1
  unfold surgeryTwoEdge; dsimp only; rw [Matching.addTwoPairs_apply]
  simp [hu₁p.symm, c.ne_of_U_R c.pariah_mem ha₂]

lemma surgeryTwoEdge_apply_a₁ {u₁ a₁ a₂ : Fin n}
    (hu₁ : u₁ ∈ c.U') (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u₁, μ_S.val x = x) :
    (c.surgeryTwoEdge hu₁ ha₁ ha₂ hne_a hne_m μ_S hfixS).val a₁ = c.pariah := by
  have hu₁U : u₁ ∈ c.U := (c.mem_U'_iff.mp hu₁).2
  unfold surgeryTwoEdge; dsimp only; rw [Matching.addTwoPairs_apply]
  simp [(c.ne_of_U_R hu₁U ha₁).symm, hne_a, (c.ne_of_U_R c.pariah_mem ha₁).symm]

lemma surgeryTwoEdge_apply_mate₁ {u₁ a₁ a₂ : Fin n}
    (hu₁ : u₁ ∈ c.U') (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u₁, μ_S.val x = x) :
    (c.surgeryTwoEdge hu₁ ha₁ ha₂ hne_a hne_m μ_S hfixS).val (c.μ₁.val a₁) = c.μ₁.val a₂ := by
  have hb₁R : c.μ₁.val a₁ ∈ c.R := c.closed_R ha₁
  have hab₁ : a₁ ≠ c.μ₁.val a₁ := fun h ↦ (c.mem_R_iff.mp ha₁) h.symm
  have hb₁a₂ : c.μ₁.val a₁ ≠ a₂ := fun h ↦ hne_m (by
    have := congrArg c.μ₁.val h; rwa [c.μ₁.prop a₁] at this)
  have hu₁U : u₁ ∈ c.U := (c.mem_U'_iff.mp hu₁).2
  unfold surgeryTwoEdge; dsimp only; rw [Matching.addTwoPairs_apply]
  simp [(c.ne_of_U_R hu₁U hb₁R).symm, hb₁a₂, (c.ne_of_U_R c.pariah_mem hb₁R).symm, hab₁.symm]

lemma surgeryTwoEdge_apply_mate₂ {u₁ a₁ a₂ : Fin n}
    (hu₁ : u₁ ∈ c.U') (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u₁, μ_S.val x = x) :
    (c.surgeryTwoEdge hu₁ ha₁ ha₂ hne_a hne_m μ_S hfixS).val (c.μ₁.val a₂) = c.μ₁.val a₁ := by
  have hb₂R : c.μ₁.val a₂ ∈ c.R := c.closed_R ha₂
  have hab₂ : a₂ ≠ c.μ₁.val a₂ := fun h ↦ (c.mem_R_iff.mp ha₂) h.symm
  have hu₁U : u₁ ∈ c.U := (c.mem_U'_iff.mp hu₁).2
  unfold surgeryTwoEdge; dsimp only; rw [Matching.addTwoPairs_apply]
  simp [(c.ne_of_U_R hu₁U hb₂R).symm, hab₂.symm, (c.ne_of_U_R c.pariah_mem hb₂R).symm, hne_m.symm]

lemma surgeryTwoEdge_apply_mem_erase {u₁ a₁ a₂ : Fin n}
    (hu₁ : u₁ ∈ c.U') (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u₁, μ_S.val x = x)
    {x : Fin n} (hx : x ∈ c.U'.erase u₁) :
    (c.surgeryTwoEdge hu₁ ha₁ ha₂ hne_a hne_m μ_S hfixS).val x = μ_S.val x := by
  have hxu₁ : x ≠ u₁ := Finset.ne_of_mem_erase hx
  have hxU' : x ∈ c.U' := Finset.mem_of_mem_erase hx
  have hxp : x ≠ c.pariah := (c.mem_U'_iff.mp hxU').1
  have hxU : x ∈ c.U := (c.mem_U'_iff.mp hxU').2
  have hb₁R : c.μ₁.val a₁ ∈ c.R := c.closed_R ha₁
  have hb₂R : c.μ₁.val a₂ ∈ c.R := c.closed_R ha₂
  unfold surgeryTwoEdge; dsimp only; rw [Matching.addTwoPairs_apply]
  simp only [hxu₁, c.ne_of_U_R hxU ha₂, hxp, c.ne_of_U_R hxU ha₁, ↓reduceIte]
  rw [Matching.pairSingles_of_ne _ _ _ _ (c.ne_of_U_R hxU hb₁R) (c.ne_of_U_R hxU hb₂R)]
  exact Matching.disjointComp_apply_mem _ _ _ _ _ hx

lemma surgeryTwoEdge_apply_R_other {u₁ a₁ a₂ : Fin n}
    (hu₁ : u₁ ∈ c.U') (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    (μ_S : Matching (Fin n)) (hfixS : ∀ x ∉ c.U'.erase u₁, μ_S.val x = x)
    {x : Fin n} (hxR : x ∈ c.R)
    (hxa₁ : x ≠ a₁) (hxb₁ : x ≠ c.μ₁.val a₁) (hxa₂ : x ≠ a₂) (hxb₂ : x ≠ c.μ₁.val a₂) :
    (c.surgeryTwoEdge hu₁ ha₁ ha₂ hne_a hne_m μ_S hfixS).val x = c.μ₁.val x := by
  have hu₁U : u₁ ∈ c.U := (c.mem_U'_iff.mp hu₁).2
  have hx_not : x ∉ c.U'.erase u₁ := fun h ↦
    c.ne_of_U_R (c.mem_U'_iff.mp (Finset.mem_of_mem_erase h)).2 hxR rfl
  unfold surgeryTwoEdge; dsimp only; rw [Matching.addTwoPairs_apply]
  simp only [(c.ne_of_U_R hu₁U hxR).symm, hxa₂, (c.ne_of_U_R c.pariah_mem hxR).symm, hxa₁, ↓reduceIte]
  rw [Matching.pairSingles_of_ne _ _ _ _ hxb₁ hxb₂,
    Matching.disjointComp_apply_not_mem _ _ _ _ _ hx_not]
  exact Matching.clearOn_apply_not_mem _ _ _ (by simp [hxa₁, hxb₁, hxa₂, hxb₂])

attribute [irreducible] surgeryTwoEdge

/-! ### 3. Minimum Rank in `U'`, Pariah Rank Exclusion, and `U.card ≤ m + 1` -/

/-- For any `x ∈ c.R`, the minimum of `c.p.partnerRank x` over `c.U'` is at most `2 * m - 3`. -/
lemma exists_min_partnerRank_U'_le {x : Fin n} (hxR : x ∈ c.R) :
    ∃ u₁ ∈ c.U', (∀ v ∈ c.U', c.p.partnerRank x u₁ ≤ c.p.partnerRank x v) ∧
      c.p.partnerRank x u₁ ≤ 2 * m - 3 := by
  have hm4 := c.hm
  have hne : c.U'.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide) c.three_le_card_U')
  obtain ⟨u₁, hu₁, hmin⟩ := c.U'.exists_min_image (c.p.partnerRank x) hne
  refine ⟨u₁, hu₁, hmin, ?_⟩
  by_contra hgt
  have hsub : c.U'.image (c.p.partnerRank x) ⊆ ({2 * m - 2, 2 * m - 1} : Finset ℕ) := by
    intro r hr
    obtain ⟨v, hvU', rfl⟩ := Finset.mem_image.mp hr
    have hge : 2 * m - 2 ≤ c.p.partnerRank x v := by have := hmin v hvU'; omega
    have hle : c.p.partnerRank x v ≤ 2 * m - 1 :=
      c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R (c.mem_U'_iff.mp hvU').2 hxR)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hinj : Set.InjOn (c.p.partnerRank x) ↑c.U' :=
    (c.p.partnerRank_injective x).injOn
  have hcard_le : c.U'.card ≤ 2 := by
    rw [← Finset.card_image_of_injOn hinj]
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  have := c.three_le_card_U'
  omega

private lemma pariah_mate_step {x : Fin n} (hxR : x ∈ c.R)
    (hbp : c.p.partnerRank (c.μ₁.val x) c.pariah ≤ m - 1) :
    c.p.partnerRank x c.pariah ≤ m - 1 ∧
    c.p.partnerRank c.pariah x < c.p.partnerRank c.pariah (c.μ₁.val x) := by
  have hm4 := c.hm
  obtain ⟨r, hr⟩ := c.even_U
  have hr2 : 2 ≤ r := by have := c.four_le_card_U; omega
  obtain ⟨u₁, hu₁, hmin_u₁, hrk_u₁_le⟩ := c.exists_min_partnerRank_U'_le hxR
  have hcardS : (c.U'.erase u₁).card = 2 * (r - 1) := by
    rw [Finset.card_erase_of_mem hu₁]
    unfold U'; rw [Finset.card_erase_of_mem c.pariah_mem]; omega
  obtain ⟨μ_S, hfixS, hmemS⟩ := exists_fixedPointFree_on_even (r - 1) (c.U'.erase u₁) hcardS
  let μ := c.surgeryOneEdge hu₁ hxR μ_S hfixS
  by_contra hnot
  refine c.hno_stable μ ⟨isAcceptable_top _, fun i j hblk ↦ ?_⟩
  set b := c.μ₁.val x
  have hbR : b ∈ c.R := c.closed_R hxR
  have hxb : x ≠ b := fun h ↦ (c.mem_R_iff.mp hxR) h.symm
  have hR_non_x_dead : ∀ z ∈ c.R, z ≠ x → ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ z q := by
    intro z hzR hzx q
    apply c.p.not_isKBlockingPair_of_le μ _ q
    by_cases hzb : z = b
    · subst hzb
      rw [c.surgeryOneEdge_apply_mate hu₁ hxR μ_S hfixS]
      exact hbp
    · rw [c.surgeryOneEdge_apply_R_other hu₁ hxR μ_S hfixS hzR hzx hzb]
      exact c.hμ₁_good z (c.mem_R_iff.mp hzR)
  have hrk_U' : ∀ v ∈ c.U', c.p.partnerRank v (μ.val v) ≤ 2 * m - 2 := by
    intro v hvU'
    by_cases hvu₁ : v = u₁
    · subst hvu₁
      rw [c.surgeryOneEdge_apply_u hu₁ hxR μ_S hfixS]
      exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w
        (c.ne_of_U_R (c.mem_U'_iff.mp hu₁).2 hxR).symm
        (by rw [c.w_eq_pariah hu₁]; exact (c.ne_of_U_R c.pariah_mem hxR).symm)
    · have hv_er : v ∈ c.U'.erase u₁ := Finset.mem_erase.mpr ⟨hvu₁, hvU'⟩
      rw [c.surgeryOneEdge_apply_mem_erase hu₁ hxR μ_S hfixS hv_er]
      obtain ⟨hm_v, hne⟩ := hmemS v hv_er
      exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hne
        (by rw [c.w_eq_pariah hvU']; exact (c.mem_U'_iff.mp (Finset.mem_of_mem_erase hm_v)).1)
  have not_x_blk : ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ x q := by
    intro q ⟨hadj, hne_mu, hgx, hgq⟩
    rcases c.mem_R_or_U q with hqR | hqU
    · have hqx : q ≠ x := ((SimpleGraph.top_adj _ _).1 hadj).symm
      exact hR_non_x_dead q hqR hqx x ⟨hadj.symm,
        fun h ↦ hne_mu (by have := congrArg μ.val h; simpa [μ.prop q] using this.symm), hgq, hgx⟩
    · rw [c.surgeryOneEdge_apply_a hu₁ hxR μ_S hfixS] at hgx
      by_cases hqp : q = c.pariah
      · subst hqp
        rw [c.surgeryOneEdge_apply_pariah hu₁ hxR μ_S hfixS] at hgq
        dsimp [b] at hnot
        exact hnot ⟨by omega, by omega⟩
      · have hqU' : q ∈ c.U' := c.mem_U'_iff.mpr ⟨hqp, hqU⟩
        have hle := hmin_u₁ q hqU'
        omega
  by_cases hix : i = x
  · subst hix; exact not_x_blk j hblk
  · by_cases hjx : j = x
    · subst hjx; exact not_x_blk i hblk.symm
    · rcases c.mem_R_or_U i with hiR | hiU
      · exact hR_non_x_dead i hiR hix j hblk
      · rcases c.mem_R_or_U j with hjR | hjU
        · exact hR_non_x_dead j hjR hjx i hblk.symm
        · rcases hblk with ⟨hadj, _, hgi, hgj⟩
          have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hadj
          by_cases hip : i = c.pariah
          · subst hip
            have hjU' : j ∈ c.U' := c.mem_U'_iff.mpr ⟨hij.symm, hjU⟩
            have := c.partnerRank_pariah_of_mem_U' hjU'
            have := hrk_U' j hjU'
            omega
          · by_cases hjp : j = c.pariah
            · subst hjp
              have hiU' : i ∈ c.U' := c.mem_U'_iff.mpr ⟨hip, hiU⟩
              have := c.partnerRank_pariah_of_mem_U' hiU'
              have := hrk_U' i hiU'
              omega
            · have hiU' : i ∈ c.U' := c.mem_U'_iff.mpr ⟨hip, hiU⟩
              have hjU' : j ∈ c.U' := c.mem_U'_iff.mpr ⟨hjp, hjU⟩
              have hbi := hrk_U' i hiU'
              have hbj := hrk_U' j hjU'
              rcases c.indep_U hiU hjU hij with hge | hge <;> omega

/-- **Universal Pariah Rank Exclusion**: Every matched agent `b ∈ c.R` ranks `c.pariah` at `≥ m`. -/
theorem not_rank_pariah_le_k {b : Fin n} (hbR : b ∈ c.R) :
    m ≤ c.p.partnerRank b c.pariah := by
  have hm4 := c.hm
  by_contra hlt
  have hbp : c.p.partnerRank b c.pariah ≤ m - 1 := by omega
  let a := c.μ₁.val b
  have haR : a ∈ c.R := c.closed_R hbR
  have hba : c.μ₁.val a = b := c.μ₁.prop b
  obtain ⟨hap, hlt1⟩ := c.pariah_mate_step haR (hba ▸ hbp)
  obtain ⟨_, hlt2⟩ := c.pariah_mate_step hbR hap
  rw [hba] at hlt1
  dsimp [a] at hlt1 hlt2
  omega

/-- **Improved Core Cardinality Bound (`U.card ≤ m + 1`)**: Eliminates `U.card = m + 2` universally
for all `m ≥ 4` (in particular `(m = 4, |U| = 6)` and `(m = 6, |U| = 8)`). -/
theorem card_U_le_m_add_one : c.U.card ≤ m + 1 := by
  have hm4 := c.hm
  have hle2 := c.card_U_le_m_add_two
  by_contra hgt
  have hU_eq : c.U.card = m + 2 := by omega
  have hR_eq : c.R.card = m - 2 := by have := c.card_RU; omega
  obtain ⟨a, haR⟩ := Finset.card_pos.mp (show 0 < c.R.card by omega)
  let b := c.μ₁.val a
  have hbR : b ∈ c.R := c.closed_R haR
  have hA_eq : ∀ u ∈ c.U', c.A u = c.R := by
    intro u hu
    exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [c.card_A_eq_m_sub_two hu, hR_eq])
  have two_in_U' : ∀ x ∈ c.R, 2 ≤ (c.U'.filter (fun u ↦ c.p.partnerRank x u ≤ m - 1)).card := by
    intro x hxR
    let TopK := (Finset.univ : Finset (Fin n)).filter (fun y ↦ c.p.partnerRank x y ≤ m - 1)
    have hcard_TopK : TopK.card = m - 1 := c.p.card_partnerRank_le x (by have := c.hn; omega)
    have hsub : TopK ⊆ c.R.erase x ∪ c.U'.filter (fun u ↦ c.p.partnerRank x u ≤ m - 1) := by
      intro y hy
      have hle : c.p.partnerRank x y ≤ m - 1 := (Finset.mem_filter.mp hy).2
      rcases c.mem_R_or_U y with hyR | hyU
      · have hyx : y ≠ x := fun h ↦ by subst h; rw [c.p.partnerRank_self, c.hn] at hle; omega
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hyx, hyR⟩))
      · have hyp : y ≠ c.pariah := fun h ↦ by
          subst h; have := c.not_rank_pariah_le_k hxR; omega
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨c.mem_U'_iff.mpr ⟨hyp, hyU⟩, hle⟩))
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hcard_TopK, Finset.card_erase_of_mem hxR, hR_eq] at hcard_le
    omega
  have hca := two_in_U' a haR
  have hcb := two_in_U' b hbR
  obtain ⟨u₁, hu₁_f⟩ := Finset.card_pos.mp (show 0 < (c.U'.filter (fun u ↦ c.p.partnerRank b u ≤ m - 1)).card by omega)
  rcases Finset.mem_filter.mp hu₁_f with ⟨hu₁U', hb_u₁⟩
  have hca_er : 0 < ((c.U'.filter (fun u ↦ c.p.partnerRank a u ≤ m - 1)).erase u₁).card := by
    have := Finset.card_erase_le (s := c.U'.filter (fun u ↦ c.p.partnerRank a u ≤ m - 1)) (a := u₁)
    by_cases hmem : u₁ ∈ c.U'.filter (fun u ↦ c.p.partnerRank a u ≤ m - 1)
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨u₂, hu₂_er⟩ := Finset.card_pos.mp hca_er
  have hu₂_ne : u₂ ≠ u₁ := Finset.ne_of_mem_erase hu₂_er
  rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase hu₂_er) with ⟨hu₂U', ha_u₂⟩
  have hu₂_a : c.p.partnerRank u₂ a ≤ m - 1 := by
    have haA : a ∈ c.A u₂ := by rw [hA_eq u₂ hu₂U']; exact haR
    exact (Finset.mem_filter.mp haA).2
  have hu₁_b : c.p.partnerRank u₁ b ≤ m - 1 := by
    have hbA : b ∈ c.A u₁ := by rw [hA_eq u₁ hu₁U']; exact hbR
    exact (Finset.mem_filter.mp hbA).2
  exact c.no_aug1 haR (c.mem_U'_iff.mp hu₂U').2 (c.mem_U'_iff.mp hu₁U').2 hu₂_ne hu₂_a ha_u₂ hu₁_b hb_u₁

/-! ### 4. Canonical `g`-Path Splits on `U'` for `U.card ∈ {4, 6}` -/

/-- A matching `μ₀` on `c.U'.erase u₁` is a `g`-path split if it fixes everything outside
`c.U'.erase u₁` and pairs `c.U'.erase u₁` along edges of `c.g` (`μ₀ x = c.g x ∨ c.g (μ₀ x) = x`). -/
def IsGPathSplit (u₁ : Fin n) (μ₀ : Matching (Fin n)) : Prop :=
  u₁ ∈ c.U' ∧
  (∀ x ∉ c.U'.erase u₁, μ₀.val x = x) ∧
  (∀ x ∈ c.U'.erase u₁,
    μ₀.val x ∈ c.U'.erase u₁ ∧ μ₀.val x ≠ x ∧ (μ₀.val x = c.g x ∨ c.g (μ₀.val x) = x))

/-- When `c.U.card = 4` (`c.U'.card = 3`), every `u₁ ∈ c.U'` admits a canonical `g`-path split
pairing `c.g u₁ ↔ c.g (c.g u₁)`. -/
lemma exists_isGPathSplit_of_card_four (hU4 : c.U.card = 4) {u₁ : Fin n} (hu₁ : u₁ ∈ c.U') :
    ∃ μ₀ : Matching (Fin n), c.IsGPathSplit u₁ μ₀ := by
  have hcard3 : c.U'.card = 3 := by
    unfold U'; rw [Finset.card_erase_of_mem c.pariah_mem]; omega
  let v₁ := c.g u₁
  let v₂ := c.g v₁
  have hv₁ : v₁ ∈ c.U' := (c.g_spec hu₁).1
  have hv₂ : v₂ ∈ c.U' := (c.g_spec hv₁).1
  have h10 : v₁ ≠ u₁ := (c.g_spec hu₁).2.1
  have h21 : v₂ ≠ v₁ := (c.g_spec hv₁).2.1
  have h20 : v₂ ≠ u₁ := c.g_g_ne_self hu₁
  have hsub : ({u₁, v₁, v₂} : Finset (Fin n)) ⊆ c.U' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard_tri : ({u₁, v₁, v₂} : Finset (Fin n)).card = 3 := by
    simp [h10.symm, h20.symm, h21.symm]
  have hU'_eq : c.U' = {u₁, v₁, v₂} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have her_eq : c.U'.erase u₁ = {v₁, v₂} := by
    ext x; simp only [Finset.mem_erase, hU'_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h10, Or.inr (Or.inl rfl)⟩
      · exact ⟨h20, Or.inr (Or.inr rfl)⟩
  have hfix0 : ∀ z : Fin n, (emptyMatching (Fin n)).val z = z := fun _ ↦ rfl
  let μ₀ := (emptyMatching (Fin n)).pairSingles h21.symm (hfix0 v₁) (hfix0 v₂)
  refine ⟨μ₀, hu₁, ?_, ?_⟩
  · intro x hx
    rw [her_eq] at hx
    have hxv₁ : x ≠ v₁ := fun h ↦ hx (by simp [h])
    have hxv₂ : x ≠ v₂ := fun h ↦ hx (by simp [h])
    exact Matching.pairSingles_of_ne (emptyMatching (Fin n)) h21.symm (hfix0 v₁) (hfix0 v₂) hxv₁ hxv₂
  · intro x hx
    rw [her_eq] at hx ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx <;> rw [hx]
    · have hval : μ₀.val v₁ = v₂ := Matching.pairSingles_left _ h21.symm (hfix0 v₁) (hfix0 v₂)
      rw [hval]
      exact ⟨by simp, h21, Or.inl rfl⟩
    · have hval : μ₀.val v₂ = v₁ := Matching.pairSingles_right _ h21.symm (hfix0 v₁) (hfix0 v₂)
      rw [hval]
      exact ⟨by simp, h21.symm, Or.inr rfl⟩

/-- When `c.U.card = 6` (`c.U'.card = 5`), `c.g` is a single `5`-cycle on `c.U'`, so every
`u₁ ∈ c.U'` admits a canonical `g`-path split pairing `c.g u₁ ↔ g² u₁` and `g³ u₁ ↔ g⁴ u₁`. -/
lemma exists_isGPathSplit_of_card_six (hU6 : c.U.card = 6) {u₁ : Fin n} (hu₁ : u₁ ∈ c.U') :
    ∃ μ₀ : Matching (Fin n), c.IsGPathSplit u₁ μ₀ := by
  have hcard5 : c.U'.card = 5 := by
    unfold U'; rw [Finset.card_erase_of_mem c.pariah_mem]; omega
  let v₁ := c.g u₁
  let v₂ := c.g v₁
  let v₃ := c.g v₂
  let v₄ := c.g v₃
  have hv₁ : v₁ ∈ c.U' := (c.g_spec hu₁).1
  have hv₂ : v₂ ∈ c.U' := (c.g_spec hv₁).1
  have hv₃ : v₃ ∈ c.U' := (c.g_spec hv₂).1
  have hv₄ : v₄ ∈ c.U' := (c.g_spec hv₃).1
  have h10 : v₁ ≠ u₁ := (c.g_spec hu₁).2.1
  have h21 : v₂ ≠ v₁ := (c.g_spec hv₁).2.1
  have h32 : v₃ ≠ v₂ := (c.g_spec hv₂).2.1
  have h43 : v₄ ≠ v₃ := (c.g_spec hv₃).2.1
  have h20 : v₂ ≠ u₁ := c.g_g_ne_self hu₁
  have h31 : v₃ ≠ v₁ := c.g_g_ne_self hv₁
  have h42 : v₄ ≠ v₂ := c.g_g_ne_self hv₂
  -- Rule out `v₃ = u₁` (which would leave a `g`-invariant 2-set `c.U' \ {u₁, v₁, v₂}`):
  have h30 : v₃ ≠ u₁ := by
    intro heq3
    let T3 : Finset (Fin n) := {u₁, v₁, v₂}
    have hT3_sub : T3 ⊆ c.U' := by
      intro x hx; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard_T3 : T3.card = 3 := by simp [T3, h10.symm, h20.symm, h21.symm]
    let D2 := c.U' \ T3
    have hcard_D2 : D2.card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT3_sub, hcard5, hcard_T3]
    have hg_D2 : ∀ x ∈ D2, c.g x ∈ D2 := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxU', hx_not⟩
      refine Finset.mem_sdiff.mpr ⟨(c.g_spec hxU').1, fun hmem ↦ hx_not ?_⟩
      simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with h | h | h
      · exact Or.inr (Or.inr (c.g_injOn_U' hxU' hv₂ (h.trans heq3.symm)))
      · exact Or.inl (c.g_injOn_U' hxU' hu₁ h)
      · exact Or.inr (Or.inl (c.g_injOn_U' hxU' hv₁ h))
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < D2.card by omega)
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp (show (D2.erase p).card = 1 by
      rw [Finset.card_erase_of_mem hp]; omega)
    have hpU' : p ∈ c.U' := (Finset.mem_sdiff.mp hp).1
    have hgp_er : c.g p ∈ D2.erase p := Finset.mem_erase.mpr ⟨(c.g_spec hpU').2.1, hg_D2 p hp⟩
    have hgp_eq_q : c.g p = q := Finset.mem_singleton.mp (hq_eq ▸ hgp_er)
    have hqD2 : q ∈ D2 := hgp_eq_q ▸ hg_D2 p hp
    have hqp : q ≠ p := hgp_eq_q ▸ (c.g_spec hpU').2.1
    have hgqU' : q ∈ c.U' := (Finset.mem_sdiff.mp hqD2).1
    have hgq_ne_q : c.g q ≠ q := (c.g_spec hgqU').2.1
    have hgqD2 : c.g q ∈ D2 := hg_D2 q hqD2
    have hgq_eq_p : c.g q = p := by
      by_contra hnep
      have hmem : c.g q ∈ D2.erase p := Finset.mem_erase.mpr ⟨hnep, hgqD2⟩
      exact hgq_ne_q (Finset.mem_singleton.mp (hq_eq ▸ hmem))
    exact c.g_g_ne_self hpU' (by rw [hgp_eq_q, hgq_eq_p])
  have h41 : v₄ ≠ v₁ := fun h ↦ h30 (c.g_injOn_U' hv₃ hu₁ h)
  -- Rule out `v₄ = u₁` (which would leave a `g`-invariant singleton `c.U' \ {u₁, v₁, v₂, v₃}`):
  have h40 : v₄ ≠ u₁ := by
    intro heq4
    let T4 : Finset (Fin n) := {u₁, v₁, v₂, v₃}
    have hT4_sub : T4 ⊆ c.U' := by
      intro x hx; simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard_T4 : T4.card = 4 := by
      simp [T4, h10.symm, h20.symm, h30.symm, h21.symm, h31.symm, h32.symm]
    let D1 := c.U' \ T4
    have hcard_D1 : D1.card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT4_sub, hcard5, hcard_T4]
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_D1
    have hpD1 : p ∈ D1 := hp_eq ▸ Finset.mem_singleton_self p
    rcases Finset.mem_sdiff.mp hpD1 with ⟨hpU', hp_not⟩
    have hgpD1 : c.g p ∈ D1 := by
      refine Finset.mem_sdiff.mpr ⟨(c.g_spec hpU').1, fun hmem ↦ hp_not ?_⟩
      simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (c.g_injOn_U' hpU' hv₃ (h.trans heq4.symm))))
      · exact Or.inl (c.g_injOn_U' hpU' hu₁ h)
      · exact Or.inr (Or.inl (c.g_injOn_U' hpU' hv₁ h))
      · exact Or.inr (Or.inr (Or.inl (c.g_injOn_U' hpU' hv₂ h)))
    exact (c.g_spec hpU').2.1 (Finset.mem_singleton.mp (hp_eq ▸ hgpD1))
  have hsub5 : ({u₁, v₁, v₂, v₃, v₄} : Finset (Fin n)) ⊆ c.U' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard_5 : ({u₁, v₁, v₂, v₃, v₄} : Finset (Fin n)).card = 5 := by
    simp [h10.symm, h20.symm, h30.symm, h40.symm, h21.symm, h31.symm, h41.symm,
      h32.symm, h42.symm, h43.symm]
  have hU'_eq : c.U' = {u₁, v₁, v₂, v₃, v₄} :=
    (Finset.eq_of_subset_of_card_le hsub5 (by omega)).symm
  have her_eq : c.U'.erase u₁ = {v₁, v₂, v₃, v₄} := by
    ext x; simp only [Finset.mem_erase, hU'_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨h10, Or.inr (Or.inl rfl)⟩
      · exact ⟨h20, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨h30, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨h40, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hfix0 : ∀ z : Fin n, (z = v₁ ∨ z = v₂ ∨ z = v₃ ∨ z = v₄) →
      (emptyMatching (Fin n)).val z = z := fun _ _ ↦ rfl
  let μ₀ := Matching.addTwoPairs v₁ v₂ v₃ v₄ (emptyMatching (Fin n))
    h21.symm h43.symm h31.symm h41.symm h32.symm h42.symm hfix0
  refine ⟨μ₀, hu₁, ?_, ?_⟩
  · intro x hx
    rw [her_eq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    push Not at hx
    dsimp [μ₀]; rw [Matching.addTwoPairs_apply]
    simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, emptyMatching]
  · intro x hx
    rw [her_eq] at hx ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    · have hv : μ₀.val v₁ = v₂ := by dsimp [μ₀]; rw [Matching.addTwoPairs_apply]; simp
      rw [hv]; exact ⟨by simp, h21, Or.inl rfl⟩
    · have hv : μ₀.val v₂ = v₁ := by dsimp [μ₀]; rw [Matching.addTwoPairs_apply]; simp [h21]
      rw [hv]; exact ⟨by simp, h21.symm, Or.inr rfl⟩
    · have hv : μ₀.val v₃ = v₄ := by dsimp [μ₀]; rw [Matching.addTwoPairs_apply]; simp [h31, h32]
      rw [hv]; exact ⟨by simp, h43, Or.inl rfl⟩
    · have hv : μ₀.val v₄ = v₃ := by dsimp [μ₀]; rw [Matching.addTwoPairs_apply]; simp [h41, h42, h43]
      rw [hv]; exact ⟨by simp, h43.symm, Or.inr rfl⟩

end EvenCounterexampleCtx

end Roommates

end
