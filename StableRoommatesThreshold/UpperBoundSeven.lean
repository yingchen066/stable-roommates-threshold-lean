/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import StableRoommatesThreshold.CirculantLowerBound

@[expose] public section

/-!
# Phase Transition at $N = 7$: Pure Structural Proof that $K(7) = 3 < \lceil 7/2 \rceil$

Fanelli and Moscardelli (ECAI 2025, Section 5, p. 3589) performed an exhaustive search on complete
graphs with up to $N = 6$ agents, observed $K(N) = \lceil N/2 \rceil$ for all $1 \le N \le 6$, and
conjectured that $\lceil N/2 \rceil$ represents the true universal stability threshold for larger
markets as well.

In this module we prove **purely structurally** (without brute-force enumeration of the
$(6!)^7 \approx 1.0 \times 10^{20}$ preference profiles on $7$ agents) that **every** complete
strict preference profile on $7$ agents admits a $3$-stable matching (`exists_threeStable_seven`),
establishing:
$$\mathrm{stabilityThreshold}(7) = 3 < 4 = \lceil 7/2 \rceil.$$
-/

namespace Roommates

/-! ### 1. Reusable Matching Combinators -/

/-- Compose two matchings with disjoint supports: `μ₁` fixes all elements of `S`, and `μ₂` fixes
all elements outside `S`. -/
def Matching.disjointComp {α : Type*} [DecidableEq α] (S : Finset α)
    (μ₁ μ₂ : Matching α)
    (h₁ : ∀ x ∈ S, μ₁.val x = x)
    (h₂ : ∀ x ∉ S, μ₂.val x = x) : Matching α :=
  Matching.ofInvolutive
    (fun x ↦ if x ∈ S then μ₂.val x else μ₁.val x)
    (by
      intro x
      by_cases hx : x ∈ S
      · have hy : μ₂.val x ∈ S := by
          by_contra hny
          have hfix := h₂ (μ₂.val x) hny
          have := congrArg μ₂.val hfix
          rw [μ₂.prop x] at this
          exact hny (this.symm ▸ hx)
        simp [hx, hy, μ₂.prop x]
      · have hy : μ₁.val x ∉ S := by
          intro hsy
          have hfix := h₁ (μ₁.val x) hsy
          have := congrArg μ₁.val hfix
          rw [μ₁.prop x] at this
          exact hx (this.symm ▸ hsy)
        simp [hx, hy, μ₁.prop x])

@[simp] theorem Matching.disjointComp_apply_mem {α : Type*} [DecidableEq α] (S : Finset α)
    (μ₁ μ₂ : Matching α) (h₁ : ∀ x ∈ S, μ₁.val x = x) (h₂ : ∀ x ∉ S, μ₂.val x = x)
    {x : α} (hx : x ∈ S) :
    (Matching.disjointComp S μ₁ μ₂ h₁ h₂).val x = μ₂.val x := by
  change (if x ∈ S then μ₂.val x else μ₁.val x) = μ₂.val x
  simp [hx]

@[simp] theorem Matching.disjointComp_apply_not_mem {α : Type*} [DecidableEq α] (S : Finset α)
    (μ₁ μ₂ : Matching α) (h₁ : ∀ x ∈ S, μ₁.val x = x) (h₂ : ∀ x ∉ S, μ₂.val x = x)
    {x : α} (hx : x ∉ S) :
    (Matching.disjointComp S μ₁ μ₂ h₁ h₂).val x = μ₁.val x := by
  change (if x ∈ S then μ₂.val x else μ₁.val x) = μ₁.val x
  simp [hx]

/-- Clear a matching `μ` to the identity on a `μ`-invariant subset `S` (`∀ x ∉ S, μ x ∉ S`). -/
def Matching.clearOn {α : Type*} [DecidableEq α] (S : Finset α) (μ : Matching α)
    (hinv : ∀ x, x ∉ S → μ.val x ∉ S) : Matching α :=
  Matching.ofInvolutive
    (fun x ↦ if x ∈ S then x else μ.val x)
    (by
      intro x
      by_cases hx : x ∈ S
      · simp [hx]
      · have hy : μ.val x ∉ S := hinv x hx
        simp [hx, hy, μ.prop x])

@[simp] theorem Matching.clearOn_apply_mem {α : Type*} [DecidableEq α] (S : Finset α)
    (μ : Matching α) (hinv : ∀ x, x ∉ S → μ.val x ∉ S) {x : α} (hx : x ∈ S) :
    (Matching.clearOn S μ hinv).val x = x := by
  change (if x ∈ S then x else μ.val x) = x
  simp [hx]

@[simp] theorem Matching.clearOn_apply_not_mem {α : Type*} [DecidableEq α] (S : Finset α)
    (μ : Matching α) (hinv : ∀ x, x ∉ S → μ.val x ∉ S) {x : α} (hx : x ∉ S) :
    (Matching.clearOn S μ hinv).val x = μ.val x := by
  change (if x ∈ S then x else μ.val x) = μ.val x
  simp [hx]

/-- Construct an involutive matching swapping two disjoint pairs `(a₁, b₁)` and `(a₂, b₂)` on top
of a matching `μ_rest` whose support is disjoint from `{a₁, b₁, a₂, b₂}`. -/
def Matching.addTwoPairs {α : Type*} [DecidableEq α] (a₁ b₁ a₂ b₂ : α) (μ_rest : Matching α)
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂) (hb12a : b₁ ≠ a₂) (hb12b : b₁ ≠ b₂)
    (hfix : ∀ z, (z = a₁ ∨ z = b₁ ∨ z = a₂ ∨ z = b₂) → μ_rest.val z = z) : Matching α :=
  Matching.ofInvolutive
    (fun x ↦
      if x = a₁ then b₁ else if x = b₁ then a₁
      else if x = a₂ then b₂ else if x = b₂ then a₂
      else μ_rest.val x)
    (by
      intro x
      by_cases hx1 : x = a₁
      · subst hx1; simp [h1.symm]
      · by_cases hxb1 : x = b₁
        · subst hxb1; simp
        · by_cases hx2 : x = a₂
          · subst hx2; simp [hx1, hxb1, h12b.symm, hb12b.symm, h2.symm]
          · by_cases hxb2 : x = b₂
            · subst hxb2; simp [hx1, hxb1, hx2, h12a.symm, hb12a.symm]
            · have ny1 : μ_rest.val x ≠ a₁ := fun h ↦ hx1 (by
                have := congrArg μ_rest.val h; rwa [μ_rest.prop x, hfix a₁ (Or.inl rfl)] at this)
              have ny2 : μ_rest.val x ≠ b₁ := fun h ↦ hxb1 (by
                have := congrArg μ_rest.val h; rwa [μ_rest.prop x, hfix b₁ (Or.inr (Or.inl rfl))] at this)
              have ny3 : μ_rest.val x ≠ a₂ := fun h ↦ hx2 (by
                have := congrArg μ_rest.val h; rwa [μ_rest.prop x, hfix a₂ (Or.inr (Or.inr (Or.inl rfl)))] at this)
              have ny4 : μ_rest.val x ≠ b₂ := fun h ↦ hxb2 (by
                have := congrArg μ_rest.val h; rwa [μ_rest.prop x, hfix b₂ (Or.inr (Or.inr (Or.inr rfl)))] at this)
              simp [hx1, hxb1, hx2, hxb2, ny1, ny2, ny3, ny4, μ_rest.prop x])

theorem Matching.addTwoPairs_apply {α : Type*} [DecidableEq α] (a₁ b₁ a₂ b₂ : α)
    (μ_rest : Matching α)
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂) (hb12a : b₁ ≠ a₂) (hb12b : b₁ ≠ b₂)
    (hfix : ∀ z, (z = a₁ ∨ z = b₁ ∨ z = a₂ ∨ z = b₂) → μ_rest.val z = z) (x : α) :
    (Matching.addTwoPairs a₁ b₁ a₂ b₂ μ_rest h1 h2 h12a h12b hb12a hb12b hfix).val x =
      if x = a₁ then b₁ else if x = b₁ then a₁
      else if x = a₂ then b₂ else if x = b₂ then a₂
      else μ_rest.val x :=
  rfl

/-- Construct an involutive matching swapping three pairwise disjoint pairs `(a₁, b₁)`, `(a₂, b₂)`,
`(a₃, b₃)` and fixing all other vertices. -/
def Matching.threePairs {α : Type*} [DecidableEq α] (a₁ b₁ a₂ b₂ a₃ b₃ : α)
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (h3 : a₃ ≠ b₃)
    (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂) (h13a : a₁ ≠ a₃) (h13b : a₁ ≠ b₃)
    (hb12a : b₁ ≠ a₂) (hb12b : b₁ ≠ b₂) (hb13a : b₁ ≠ a₃) (hb13b : b₁ ≠ b₃)
    (h23a : a₂ ≠ a₃) (h23b : a₂ ≠ b₃) (hb23a : b₂ ≠ a₃) (hb23b : b₂ ≠ b₃) : Matching α :=
  Matching.ofInvolutive
    (fun x ↦
      if x = a₁ then b₁ else if x = b₁ then a₁
      else if x = a₂ then b₂ else if x = b₂ then a₂
      else if x = a₃ then b₃ else if x = b₃ then a₃
      else x)
    (by
      intro x
      by_cases hx1 : x = a₁
      · subst hx1; simp [h1.symm]
      · by_cases hxb1 : x = b₁
        · subst hxb1; simp
        · by_cases hx2 : x = a₂
          · subst hx2; simp [hx1, hxb1, h12b.symm, hb12b.symm, h2.symm]
          · by_cases hxb2 : x = b₂
            · subst hxb2; simp [hx1, hxb1, hx2, h12a.symm, hb12a.symm]
            · by_cases hx3 : x = a₃
              · subst hx3; simp [hx1, hxb1, hx2, hxb2, h13b.symm, hb13b.symm, h23b.symm, hb23b.symm, h3.symm]
              · by_cases hxb3 : x = b₃
                · subst hxb3; simp [hx1, hxb1, hx2, hxb2, hx3, h13a.symm, hb13a.symm, h23a.symm, hb23a.symm]
                · simp [hx1, hxb1, hx2, hxb2, hx3, hxb3])

theorem Matching.threePairs_apply {α : Type*} [DecidableEq α] (a₁ b₁ a₂ b₂ a₃ b₃ : α)
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (h3 : a₃ ≠ b₃)
    (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂) (h13a : a₁ ≠ a₃) (h13b : a₁ ≠ b₃)
    (hb12a : b₁ ≠ a₂) (hb12b : b₁ ≠ b₂) (hb13a : b₁ ≠ a₃) (hb13b : b₁ ≠ b₃)
    (h23a : a₂ ≠ a₃) (h23b : a₂ ≠ b₃) (hb23a : b₂ ≠ a₃) (hb23b : b₂ ≠ b₃) (x : α) :
    (Matching.threePairs a₁ b₁ a₂ b₂ a₃ b₃ h1 h2 h3
      h12a h12b h13a h13b hb12a hb12b hb13a hb13b h23a h23b hb23a hb23b).val x =
      if x = a₁ then b₁ else if x = b₁ then a₁
      else if x = a₂ then b₂ else if x = b₂ then a₂
      else if x = a₃ then b₃ else if x = b₃ then a₃
      else x :=
  rfl

/-- Every finite subset `S` of even cardinality (`S.card = 2 * m`) admits an involutive matching
that pairs all elements of `S` without fixed points inside `S` and fixes every element outside `S`. -/
lemma exists_fixedPointFree_on_even {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (S : Finset α), S.card = 2 * m →
      ∃ μ : Matching α, (∀ x ∉ S, μ.val x = x) ∧ (∀ x ∈ S, μ.val x ∈ S ∧ μ.val x ≠ x)
  | 0, S, hcard => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact ⟨emptyMatching α, fun _ _ ↦ rfl, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  | m + 1, S, hcard => by
    have hpos : 0 < S.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have hpos2 : 0 < (S.erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb_er⟩ := Finset.card_pos.mp hpos2
    have hb : b ∈ S := Finset.mem_of_mem_erase hb_er
    have hba : b ≠ a := Finset.ne_of_mem_erase hb_er
    let S' := (S.erase a).erase b
    have hcard' : S'.card = 2 * m := by
      dsimp [S']
      rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha]
      omega
    obtain ⟨μ', hfix', hmem'⟩ := exists_fixedPointFree_on_even m S' hcard'
    have ha_not : a ∉ S' := by simp [S']
    have hb_not : b ∉ S' := Finset.notMem_erase b _
    have hμ'a : μ'.val a = a := hfix' a ha_not
    have hμ'b : μ'.val b = b := hfix' b hb_not
    let μ := μ'.pairSingles hba.symm hμ'a hμ'b
    refine ⟨μ, ?_, ?_⟩
    · intro x hx
      have hxa : x ≠ a := fun h ↦ hx (h ▸ ha)
      have hxb : x ≠ b := fun h ↦ hx (h ▸ hb)
      have hx' : x ∉ S' := fun h ↦ hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      rw [Matching.pairSingles_of_ne μ' hba.symm hμ'a hμ'b hxa hxb]
      exact hfix' x hx'
    · intro x hx
      by_cases hxa : x = a
      · subst hxa
        exact ⟨by simpa [μ] using hb, by simpa [μ] using hba⟩
      · by_cases hxb : x = b
        · subst hxb
          exact ⟨by simpa [μ] using ha, by simpa [μ] using hba.symm⟩
        · have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
          rw [Matching.pairSingles_of_ne μ' hba.symm hμ'a hμ'b hxa hxb]
          obtain ⟨hm, hne⟩ := hmem' x hx'
          exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm), hne⟩

/-- For any agent `i` in `CompleteProfile n` and `k ≤ n`, the set of candidates of `partnerRank ≤ k`
has cardinality `k`. -/
lemma CompleteProfile.card_partnerRank_le {n : ℕ} (p : CompleteProfile n) (i : Fin n)
    {k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ p.partnerRank i j ≤ k)).card = k := by
  suffices (Finset.univ.filter (fun j : Fin n ↦ p.partnerRank i j ≤ k)).card =
      (Finset.univ : Finset (Fin k)).card by
    simpa using this
  apply Finset.card_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.filter (fun j ↦ p.partnerRank i j ≤ k)) ↦
    (⟨(p.rank i j).val, by
      have hle := (Finset.mem_filter.mp hj).2
      unfold CompleteProfile.partnerRank at hle
      omega⟩ : Fin k))
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h
    have hv : (p.rank i j₁).val = (p.rank i j₂).val := Fin.mk.inj h
    exact (p.rank i).injective (Fin.ext hv)
  · intro r _
    have hr_lt : r.val < n := lt_of_lt_of_le r.isLt hk
    refine ⟨(p.rank i).symm ⟨r.val, hr_lt⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold CompleteProfile.partnerRank
      simp
      omega
    · ext; simp

/-- In any matching `μ` on `Fin n`, the set of matched (non-fixed) vertices has even cardinality. -/
lemma Matching.even_matchedCard {n : ℕ} (μ : Matching (Fin n)) :
    ∃ t : ℕ, (Finset.univ.filter (fun x : Fin n ↦ μ.val x ≠ x)).card = 2 * t := by
  set R := Finset.univ.filter (fun x : Fin n ↦ μ.val x ≠ x)
  let Lo := R.filter (fun x ↦ x.val < (μ.val x).val)
  let Hi := R.filter (fun x ↦ (μ.val x).val < x.val)
  have hunion : R = Lo ∪ Hi := by
    ext x
    simp only [Lo, Hi, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      have hval : x.val ≠ (μ.val x).val := fun h ↦ hne (Fin.ext h.symm)
      rcases Nat.lt_or_gt_of_ne hval with h1 | h2
      · exact Or.inl ⟨hne, h1⟩
      · exact Or.inr ⟨hne, h2⟩
    · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
  have hdisj : Disjoint Lo Hi := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2; omega
  have hbij : Lo.card = Hi.card := by
    apply Finset.card_bij (fun x _ ↦ μ.val x)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxR, hlt⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [μ.prop x]; exact (Finset.mem_filter.mp hxR).2.symm
      · rwa [μ.prop x]
    · intro x₁ _ x₂ _ h; exact μ.val.injective h
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyR, hlt⟩
      refine ⟨μ.val y, ?_, μ.prop y⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [μ.prop y]; exact (Finset.mem_filter.mp hyR).2.symm
      · rwa [μ.prop y]
  refine ⟨Lo.card, ?_⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]
  omega

/-! ### 2. Modular Counterexample Context for Symbolic Size `n = 7` -/

/-- Context packaging a hypothetical `CompleteProfile n` (`n = 7`) admitting no 3-stable matching,
together with a maximum-cardinality matching `μ₁` inside `G_{≤3}`. Using symbolic `n` with `hn : n = 7`
prevents kernel/elaborator `whnf` from enumerating `Fin 7` terms during Finset reasoning. -/
structure SevenCounterexampleCtx (n : ℕ) where
  hn : n = 7
  p : CompleteProfile n
  hno_stable : ∀ μ : Matching (Fin n), ¬ IsKStable ⊤ p.partnerRank 3 μ
  μ₁ : Matching (Fin n)
  hμ₁_good : ∀ x : Fin n, μ₁.val x ≠ x → p.partnerRank x (μ₁.val x) ≤ 3
  hμ₁_max : ∀ μ' : Matching (Fin n),
    (∀ x : Fin n, μ'.val x ≠ x → p.partnerRank x (μ'.val x) ≤ 3) →
    μ'.matchedCard ≤ μ₁.matchedCard

namespace SevenCounterexampleCtx

variable {n : ℕ} (c : SevenCounterexampleCtx n)

/-- Matched ("red") agents of `c.μ₁`. -/
def R : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ c.μ₁.val x ≠ x)

/-- Unmatched ("black") agents of `c.μ₁`. -/
def U : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ c.μ₁.val x = x)

/-- Unique candidate of `partnerRank = 4` for `x`. -/
def w (x : Fin n) : Fin n := (c.p.rank x).symm ⟨3, by have := c.hn; omega⟩

/-- Red top-3 target set of `u`. -/
def A (u : Fin n) : Finset (Fin n) := c.R.filter (fun r ↦ c.p.partnerRank u r ≤ 3)

lemma disj_RU : Disjoint c.R c.U := by
  rw [R, U, Finset.disjoint_filter]; intro x _ h1 h2; exact h1 h2

lemma union_RU : c.R ∪ c.U = Finset.univ := by
  ext x
  simp only [R, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : c.μ₁.val x = x
  · exact iff_of_true (Or.inr h) trivial
  · exact iff_of_true (Or.inl h) trivial

lemma mem_R_or_U (x : Fin n) : x ∈ c.R ∨ x ∈ c.U :=
  Finset.mem_union.mp (c.union_RU ▸ Finset.mem_univ x)

lemma card_RU : c.R.card + c.U.card = 7 := by
  have h := congrArg Finset.card c.union_RU
  rw [Finset.card_union_of_disjoint c.disj_RU, Finset.card_univ, Fintype.card_fin] at h
  exact h.trans c.hn

lemma even_R : ∃ t : ℕ, c.R.card = 2 * t := c.μ₁.even_matchedCard

lemma fix_U {x : Fin n} (hx : x ∈ c.U) : c.μ₁.val x = x := (Finset.mem_filter.mp hx).2

lemma mem_R_iff {x : Fin n} : x ∈ c.R ↔ c.μ₁.val x ≠ x := by
  simp [R]

lemma closed_R {x : Fin n} (hx : x ∈ c.R) : c.μ₁.val x ∈ c.R := by
  rw [mem_R_iff, c.μ₁.prop x]
  exact (c.mem_R_iff.mp hx).symm

lemma ne_of_U_R {u r : Fin n} (hu : u ∈ c.U) (hr : r ∈ c.R) : u ≠ r :=
  fun h ↦ Finset.disjoint_right.mp c.disj_RU hu (h ▸ hr)

lemma partnerRank_lt_seven_of_ne {x y : Fin n} (hne : y ≠ x) : c.p.partnerRank x y < 7 := by
  have := c.p.partnerRank_lt_card_of_ne hne
  have := c.hn
  omega

lemma no_good_edge_in_U {u v : Fin n} (hu : u ∈ c.U) (hv : v ∈ c.U) (huv : u ≠ v) :
    ¬ (c.p.partnerRank u v ≤ 3 ∧ c.p.partnerRank v u ≤ 3) := by
  rintro ⟨h1, h2⟩
  have hfu := c.fix_U hu
  have hfv := c.fix_U hv
  let μ' := c.μ₁.pairSingles huv hfu hfv
  have hgood' : ∀ x : Fin n, μ'.val x ≠ x → c.p.partnerRank x (μ'.val x) ≤ 3 := by
    intro x hx
    by_cases hxu : x = u
    · subst hxu; simpa [μ'] using h1
    · by_cases hxv : x = v
      · subst hxv; simpa [μ'] using h2
      · rw [Matching.pairSingles_of_ne c.μ₁ huv hfu hfv hxu hxv] at hx ⊢
        exact c.hμ₁_good x hx
  exact absurd (c.μ₁.matchedCard_lt_pairSingles huv hfu hfv) (not_lt_of_ge (c.hμ₁_max μ' hgood'))

lemma card_U_ge_three : 3 ≤ c.U.card := by
  obtain ⟨t, ht⟩ := c.even_R
  have hsum := c.card_RU
  by_contra hlt3
  have hU1 : c.U.card = 1 := by omega
  obtain ⟨s, hsU⟩ := Finset.card_eq_one.mp hU1
  apply c.hno_stable c.μ₁
  refine ⟨isAcceptable_top c.μ₁, fun i j hblk ↦ ?_⟩
  have hiU : i ∈ c.U := (c.mem_R_or_U i).resolve_left (fun hiR ↦
    c.p.not_isKBlockingPair_of_le c.μ₁ (c.hμ₁_good i (c.mem_R_iff.mp hiR)) j hblk)
  have hjU : j ∈ c.U := (c.mem_R_or_U j).resolve_left (fun hjR ↦
    c.p.not_isKBlockingPair_of_le c.μ₁ (c.hμ₁_good j (c.mem_R_iff.mp hjR)) i hblk.symm)
  rw [hsU, Finset.mem_singleton] at hiU hjU
  exact ((SimpleGraph.top_adj _ _).1 hblk.1) (hiU.trans hjU.symm)

lemma hrk_w (x : Fin n) : c.p.partnerRank x (c.w x) = 4 := by
  simp [CompleteProfile.partnerRank, w]

lemma eq_w_iff (x z : Fin n) : c.p.partnerRank x z = 4 ↔ z = c.w x := by
  constructor
  · intro h; exact c.p.partnerRank_injective x (h.trans (c.hrk_w x).symm)
  · rintro rfl; exact c.hrk_w x

lemma w_ne_self (x : Fin n) : c.w x ≠ x := by
  intro h
  have := c.hrk_w x
  rw [h, c.p.partnerRank_self, c.hn] at this
  omega

/-- **Move 1 (`0-swap`) Master Lemma**: For any `s ∈ U` and any fixed-point-free matching `μ₂` on
`U.erase s`, `(s, w s)` must 3-block `disjointComp (U.erase s) μ₁ μ₂`, forcing `w s ∈ U`,
`partnerRank (w s) s ≤ 3`, and `partnerRank (w s) s + 3 ≤ partnerRank (w s) (μ₂ (w s))`. -/
lemma move1_master {s : Fin n} (hsU : s ∈ c.U) (μ₂ : Matching (Fin n))
    (hfix2 : ∀ x ∉ c.U.erase s, μ₂.val x = x)
    (hmem2 : ∀ x ∈ c.U.erase s, μ₂.val x ∈ c.U.erase s ∧ μ₂.val x ≠ x) :
    c.w s ∈ c.U ∧ c.p.partnerRank (c.w s) s ≤ 3 ∧
      c.p.partnerRank (c.w s) s + 3 ≤ c.p.partnerRank (c.w s) (μ₂.val (c.w s)) := by
  have h1 : ∀ x ∈ c.U.erase s, c.μ₁.val x = x := fun x hx ↦ c.fix_U (Finset.mem_of_mem_erase hx)
  let μ := Matching.disjointComp (c.U.erase s) c.μ₁ μ₂ h1 hfix2
  have hnot := c.hno_stable μ
  rw [IsKStable, not_and_or] at hnot
  have hblk_ex := hnot.resolve_left (fun h ↦ h (isAcceptable_top μ))
  push Not at hblk_ex
  obtain ⟨i, j, hblk⟩ := hblk_ex
  have hnotR : ∀ z ∈ c.R, ∀ v, ¬ IsKBlockingPair ⊤ c.p.partnerRank 3 μ z v := by
    intro z hzR v hb
    have hzn : z ∉ c.U.erase s := fun hzU ↦
      Finset.disjoint_left.mp c.disj_RU hzR (Finset.mem_of_mem_erase hzU)
    have hrk : c.p.partnerRank z (μ.val z) ≤ 3 := by
      rw [Matching.disjointComp_apply_not_mem _ _ _ h1 hfix2 hzn]
      exact c.hμ₁_good z (c.mem_R_iff.mp hzR)
    exact c.p.not_isKBlockingPair_of_le μ hrk v hb
  have hiU : i ∈ c.U := (c.mem_R_or_U i).resolve_left (fun hiR ↦ hnotR i hiR j hblk)
  have hjU : j ∈ c.U := (c.mem_R_or_U j).resolve_left (fun hjR ↦ hnotR j hjR i hblk.symm)
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hblk.1
  have h_one_s : i = s ∨ j = s := by
    by_contra hns
    push Not at hns
    have hi_er : i ∈ c.U.erase s := Finset.mem_erase.mpr ⟨hns.1, hiU⟩
    have hj_er : j ∈ c.U.erase s := Finset.mem_erase.mpr ⟨hns.2, hjU⟩
    have hri_lt := c.partnerRank_lt_seven_of_ne (show μ.val i ≠ i by
      rw [Matching.disjointComp_apply_mem _ _ _ h1 hfix2 hi_er]; exact (hmem2 i hi_er).2)
    have hrj_lt := c.partnerRank_lt_seven_of_ne (show μ.val j ≠ j by
      rw [Matching.disjointComp_apply_mem _ _ _ h1 hfix2 hj_er]; exact (hmem2 j hj_er).2)
    rcases hblk with ⟨_, _, hgi, hgj⟩
    exact c.no_good_edge_in_U hiU hjU hij ⟨by omega, by omega⟩
  have extract : ∀ q : Fin n, q ∈ c.U → q ≠ s → IsKBlockingPair ⊤ c.p.partnerRank 3 μ s q →
      c.w s ∈ c.U ∧ c.p.partnerRank (c.w s) s ≤ 3 ∧
        c.p.partnerRank (c.w s) s + 3 ≤ c.p.partnerRank (c.w s) (μ₂.val (c.w s)) := by
    intro q hqU hqs hb
    have hq_er : q ∈ c.U.erase s := Finset.mem_erase.mpr ⟨hqs, hqU⟩
    have hμs : μ.val s = s := by
      rw [Matching.disjointComp_apply_not_mem _ _ _ h1 hfix2 (Finset.notMem_erase s c.U)]
      exact c.fix_U hsU
    have hμq_eq : μ.val q = μ₂.val q := Matching.disjointComp_apply_mem _ _ _ h1 hfix2 hq_er
    have hrq_lt := c.partnerRank_lt_seven_of_ne (hμq_eq ▸ (hmem2 q hq_er).2)
    rcases hb with ⟨_, _, hgs, hgq⟩
    have hn7 := c.hn
    rw [hμs, c.p.partnerRank_self] at hgs
    rw [hμq_eq] at hrq_lt hgq
    have hq_le3 : c.p.partnerRank q s ≤ 3 := by omega
    have hs_ge4 : 4 ≤ c.p.partnerRank s q := by
      by_contra hlt4; exact c.no_good_edge_in_U hsU hqU hqs.symm ⟨by omega, hq_le3⟩
    have hq_eq : q = c.w s := (c.eq_w_iff s q).mp (by omega)
    subst hq_eq
    exact ⟨hqU, hq_le3, hgq⟩
  rcases h_one_s with rfl | rfl
  · exact extract j hjU hij.symm hblk
  · exact extract i hiU hij hblk.symm

lemma move1a {s : Fin n} (hsU : s ∈ c.U) : c.w s ∈ c.U ∧ c.p.partnerRank (c.w s) s ≤ 3 := by
  obtain ⟨t, ht⟩ := c.even_R
  have hsum := c.card_RU
  have heven : (c.U.erase s).card = 2 * ((c.U.card - 1) / 2) := by
    rw [Finset.card_erase_of_mem hsU]; omega
  obtain ⟨μ₂, hfix2, hmem2⟩ := exists_fixedPointFree_on_even _ (c.U.erase s) heven
  have hm := c.move1_master hsU μ₂ hfix2 hmem2
  exact ⟨hm.1, hm.2.1⟩

lemma move1b {s q : Fin n} (hsU : s ∈ c.U) (hq_mem : q ∈ (c.U.erase s).erase (c.w s)) :
    c.p.partnerRank (c.w s) s + 3 ≤ c.p.partnerRank (c.w s) q := by
  obtain ⟨t, ht⟩ := c.even_R
  have hsum := c.card_RU
  have hge3 := c.card_U_ge_three
  have hq_ne_ws : q ≠ c.w s := Finset.ne_of_mem_erase hq_mem
  have hq_er1 : q ∈ c.U.erase s := Finset.mem_of_mem_erase hq_mem
  have hwsU := (c.move1a hsU).1
  have hws_er : c.w s ∈ c.U.erase s := Finset.mem_erase.mpr ⟨c.w_ne_self s, hwsU⟩
  let S_rest := ((c.U.erase s).erase (c.w s)).erase q
  have heven : S_rest.card = 2 * ((c.U.card - 3) / 2) := by
    dsimp [S_rest]
    rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem hws_er,
      Finset.card_erase_of_mem hsU]; omega
  obtain ⟨μ_r, hfix_r, hmem_r⟩ := exists_fixedPointFree_on_even _ S_rest heven
  have hn1 : c.w s ∉ S_rest := by simp [S_rest]
  have hn2 : q ∉ S_rest := Finset.notMem_erase q _
  let μ₂ := μ_r.pairSingles hq_ne_ws.symm (hfix_r (c.w s) hn1) (hfix_r q hn2)
  have hfix2 : ∀ x ∉ c.U.erase s, μ₂.val x = x := by
    intro x hx
    have hx1 : x ≠ c.w s := fun h ↦ hx (h ▸ hws_er)
    have hx2 : x ≠ q := fun h ↦ hx (h ▸ hq_er1)
    have hx3 : x ∉ S_rest := fun h ↦ hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    rw [Matching.pairSingles_of_ne μ_r hq_ne_ws.symm _ _ hx1 hx2]
    exact hfix_r x hx3
  have hmem2 : ∀ x ∈ c.U.erase s, μ₂.val x ∈ c.U.erase s ∧ μ₂.val x ≠ x := by
    intro x hx
    by_cases hx1 : x = c.w s
    · subst hx1
      exact ⟨by simpa [μ₂] using hq_er1, by simpa [μ₂] using hq_ne_ws⟩
    · by_cases hx2 : x = q
      · subst hx2
        exact ⟨by simpa [μ₂] using hws_er, by simpa [μ₂] using hq_ne_ws.symm⟩
      · have hx3 : x ∈ S_rest := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩
        rw [Matching.pairSingles_of_ne μ_r hq_ne_ws.symm _ _ hx1 hx2]
        obtain ⟨hm, hne⟩ := hmem_r x hx3
        exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm), hne⟩
  obtain ⟨_, _, hm3⟩ := c.move1_master hsU μ₂ hfix2 hmem2
  have hμ2_ws : μ₂.val (c.w s) = q := by simp [μ₂]
  rwa [hμ2_ws] at hm3

lemma w_inj_on_U {s₁ s₂ : Fin n} (hs₁ : s₁ ∈ c.U) (hs₂ : s₂ ∈ c.U) (heq : c.w s₁ = c.w s₂) :
    s₁ = s₂ := by
  by_contra hne
  have hs₂_mem : s₂ ∈ (c.U.erase s₁).erase (c.w s₁) := by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨by rw [heq]; exact (c.w_ne_self s₂).symm, Ne.symm hne, hs₂⟩
  have hge := c.move1b hs₁ hs₂_mem
  have hle := (c.move1a hs₂).2
  rw [heq] at hge
  have hpos := c.p.partnerRank_pos (c.w s₂) s₁
  omega

lemma exists_winv {u : Fin n} (hu : u ∈ c.U) : ∃ s ∈ c.U, c.w s = u := by
  have himg : c.U.image c.w = c.U := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx; exact (c.move1a hs).1
    · rw [Finset.card_image_of_injOn (fun a ha b hb h ↦ c.w_inj_on_U ha hb h)]
  rw [← himg, Finset.mem_image] at hu
  exact hu

/-- Preimage of `u ∈ U` under the cycle bijection `w`. -/
noncomputable def winv (u : Fin n) : Fin n :=
  if hu : u ∈ c.U then Classical.choose (c.exists_winv hu) else u

lemma winv_mem {u : Fin n} (hu : u ∈ c.U) : c.winv u ∈ c.U := by
  simp only [winv, hu, ↓reduceDIte]; exact (Classical.choose_spec (c.exists_winv hu)).1

lemma w_winv {u : Fin n} (hu : u ∈ c.U) : c.w (c.winv u) = u := by
  simp only [winv, hu, ↓reduceDIte]; exact (Classical.choose_spec (c.exists_winv hu)).2

lemma winv_w {s : Fin n} (hs : s ∈ c.U) : c.winv (c.w s) = s :=
  c.w_inj_on_U (c.winv_mem (c.move1a hs).1) hs (c.w_winv (c.move1a hs).1)

lemma w_no_two_cycle {s : Fin n} (hs : s ∈ c.U) : c.w (c.w s) ≠ s := by
  intro h2
  have hle := (c.move1a hs).2
  have h4 := c.hrk_w (c.w s)
  rw [h2] at h4
  omega

lemma winv_ne_self {u : Fin n} (hu : u ∈ c.U) : c.winv u ≠ u := by
  have := c.w_ne_self (c.winv u)
  rw [c.w_winv hu] at this
  exact this.symm

lemma w_mem_rem {u : Fin n} (hu : u ∈ c.U) : c.w u ∈ (c.U.erase (c.winv u)).erase u := by
  rw [Finset.mem_erase, Finset.mem_erase]
  refine ⟨c.w_ne_self u, ?_, (c.move1a hu).1⟩
  intro heq
  have := congrArg c.w heq
  rw [c.w_winv hu] at this
  exact c.w_no_two_cycle hu this

lemma hrk_winv {u : Fin n} (hu : u ∈ c.U) : c.p.partnerRank u (c.winv u) = 1 := by
  have hmem : c.w u ∈ (c.U.erase (c.winv u)).erase (c.w (c.winv u)) := by
    rw [c.w_winv hu]; exact c.w_mem_rem hu
  have hge := c.move1b (c.winv_mem hu) hmem
  rw [c.w_winv hu, c.hrk_w u] at hge
  have hpos := c.p.partnerRank_pos u (c.winv u)
  omega

lemma card_A {u : Fin n} (hu : u ∈ c.U) : (c.A u).card = 2 := by
  let T3 := Finset.univ.filter (fun z : Fin n ↦ c.p.partnerRank u z ≤ 3)
  have hT3_card : T3.card = 3 := c.p.card_partnerRank_le u (by have := c.hn; omega)
  have hT3_eq : T3 = insert (c.winv u) (c.A u) := by
    ext z
    simp only [T3, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hz_le
      rcases c.mem_R_or_U z with hzR | hzU
      · exact Or.inr ⟨hzR, hz_le⟩
      · by_cases hzw : z = c.winv u
        · exact Or.inl hzw
        · exfalso
          by_cases hzu : z = u
          · subst hzu; rw [c.p.partnerRank_self, c.hn] at hz_le; omega
          · have hmem : z ∈ (c.U.erase (c.winv u)).erase (c.w (c.winv u)) := by
              rw [c.w_winv hu, Finset.mem_erase, Finset.mem_erase]
              exact ⟨hzu, hzw, hzU⟩
            have hge := c.move1b (c.winv_mem hu) hmem
            rw [c.w_winv hu, c.hrk_winv hu] at hge
            omega
    · rintro (rfl | ⟨_, hz_le⟩)
      · rw [c.hrk_winv hu]; decide
      · exact hz_le
  have hnot_in_A : c.winv u ∉ c.A u := fun hA ↦
    c.ne_of_U_R (c.winv_mem hu) (Finset.mem_filter.mp hA).1 rfl
  rw [hT3_eq, Finset.card_insert_of_notMem hnot_in_A] at hT3_card
  omega

/-! ### Step 2: Cross-Augmenting Exclusion, `no_good_edge_UR`, and `(I3)` -/

lemma cross_aug_excl {u v r : Fin n} (hu : u ∈ c.U) (hv : v ∈ c.U) (huv : u ≠ v) (hr : r ∈ c.R)
    (hu_r : c.p.partnerRank u r ≤ 3) (hr_u : c.p.partnerRank r u ≤ 3) :
    ¬ (c.p.partnerRank v (c.μ₁.val r) ≤ 3 ∧ c.p.partnerRank (c.μ₁.val r) v ≤ 3) := by
  rintro ⟨hv_rp, hrp_v⟩
  set r' := c.μ₁.val r
  have hr' : r' ∈ c.R := c.closed_R hr
  have hrr' : r ≠ r' := fun h ↦ (c.mem_R_iff.mp hr) h.symm
  have hur : u ≠ r := c.ne_of_U_R hu hr
  have hur' : u ≠ r' := c.ne_of_U_R hu hr'
  have hvr : v ≠ r := c.ne_of_U_R hv hr
  have hvr' : v ≠ r' := c.ne_of_U_R hv hr'
  let S4 : Finset (Fin n) := {u, r, v, r'}
  have hinv4 : ∀ x, x ∉ S4 → c.μ₁.val x ∉ S4 := by
    intro x hx hy
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.fix_U hu] at this; exact hx (by simp [S4, this])
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x] at this; exact hx (by simp [S4, this, r'])
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.fix_U hv] at this; exact hx (by simp [S4, this])
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.μ₁.prop r] at this; exact hx (by simp [S4, this])
  let μ_b := Matching.clearOn S4 c.μ₁ hinv4
  have hfix_empty : ∀ z : Fin n, (z = u ∨ z = r ∨ z = v ∨ z = r') → (emptyMatching (Fin n)).val z = z := by
    intro z _; simp [emptyMatching]
  let μ_f := Matching.addTwoPairs u r v r' (emptyMatching (Fin n))
    hur hvr' huv hur' hvr.symm hrr' hfix_empty
  have hfb : ∀ x ∈ S4, μ_b.val x = x := fun _ hx ↦ Matching.clearOn_apply_mem S4 c.μ₁ hinv4 hx
  have hff : ∀ x ∉ S4, μ_f.val x = x := by
    intro x hx
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases hx with ⟨h1, h2, h3, h4⟩
    dsimp only [μ_f]
    rw [Matching.addTwoPairs_apply]
    simp [h1, h2, h3, h4, emptyMatching]
  let μ' := Matching.disjointComp S4 μ_b μ_f hfb hff
  have hgood' : ∀ x : Fin n, μ'.val x ≠ x → c.p.partnerRank x (μ'.val x) ≤ 3 := by
    intro x hx
    by_cases hxS : x ∈ S4
    · rw [Matching.disjointComp_apply_mem _ _ _ hfb hff hxS]
      dsimp only [μ_f]
      rw [Matching.addTwoPairs_apply]
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with rfl | rfl | rfl | rfl
      · simpa using hu_r
      · simpa [hur.symm] using hr_u
      · simpa [huv.symm, hvr] using hv_rp
      · simpa [hur'.symm, hrr'.symm, hvr'.symm] using hrp_v
    · rw [Matching.disjointComp_apply_not_mem _ _ _ hfb hff hxS,
        Matching.clearOn_apply_not_mem _ _ hinv4 hxS] at hx ⊢
      exact c.hμ₁_good x hx
  have hlt : c.μ₁.matchedCard < μ'.matchedCard := by
    unfold Matching.matchedCard
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, ?_, by simp [c.fix_U hu]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have huS : u ∈ S4 := by simp [S4]
      rw [Matching.disjointComp_apply_mem _ _ _ hfb hff huS]
      dsimp only [μ_f]
      rw [Matching.addTwoPairs_apply]
      simp [hur.symm]
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hxS : x ∈ S4
      · rw [Matching.disjointComp_apply_mem _ _ _ hfb hff hxS]
        dsimp only [μ_f]
        rw [Matching.addTwoPairs_apply]
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl | rfl | rfl
        · simp [hur.symm]
        · simp [hur.symm, hur]
        · simp [huv.symm, hvr, hvr'.symm]
        · simp [hur'.symm, hrr'.symm, hvr'.symm, hvr']
      · rw [Matching.disjointComp_apply_not_mem _ _ _ hfb hff hxS,
          Matching.clearOn_apply_not_mem _ _ hinv4 hxS]
        exact hx.2
  exact absurd hlt (not_lt_of_ge (c.hμ₁_max μ' hgood'))

/-- **Move 2 (`1-swap-a`) Master Lemma**: Given `u ∈ U`, `r ∈ A u`, `q ∈ (U.erase (winv u)).erase u`,
build `μ` leaving `s = winv u` single, matching `u ↔ r` and `q ↔ μ₁ r`, and pairing the rest of `U`.
Returns a blocking pair `(i, j)` of `μ` where neither endpoint is `u` or in `R \ {r, μ₁ r}`! -/
lemma move2_master {u r q : Fin n} (hu : u ∈ c.U) (hrA : r ∈ c.A u)
    (hq_mem : q ∈ (c.U.erase (c.winv u)).erase u) :
    ∃ (μ : Matching (Fin n)) (i j : Fin n),
      μ.val (c.winv u) = c.winv u ∧ μ.val u = r ∧ μ.val r = u ∧
      μ.val q = c.μ₁.val r ∧ μ.val (c.μ₁.val r) = q ∧
      (∀ v ∈ c.U, v ≠ c.winv u → μ.val v ≠ v) ∧
      ((i ∈ c.U ∧ i ≠ u) ∨ i = r ∨ i = c.μ₁.val r) ∧
      ((j ∈ c.U ∧ j ≠ u) ∨ j = r ∨ j = c.μ₁.val r) ∧
      IsKBlockingPair ⊤ c.p.partnerRank 3 μ i j := by
  obtain ⟨t, ht⟩ := c.even_R
  have hsum := c.card_RU
  have hge3 := c.card_U_ge_three
  rcases Finset.mem_filter.mp hrA with ⟨hrR, hur_le3⟩
  set s := c.winv u
  have hsU : s ∈ c.U := c.winv_mem hu
  have hsu : s ≠ u := c.winv_ne_self hu
  have hq_ne_u : q ≠ u := Finset.ne_of_mem_erase hq_mem
  have hq_er1 : q ∈ c.U.erase s := Finset.mem_of_mem_erase hq_mem
  have hq_ne_s : q ≠ s := Finset.ne_of_mem_erase hq_er1
  have hqU : q ∈ c.U := Finset.mem_of_mem_erase hq_er1
  set r' := c.μ₁.val r
  have hr'R : r' ∈ c.R := c.closed_R hrR
  have hrr' : r ≠ r' := fun h ↦ (c.mem_R_iff.mp hrR) h.symm
  have hur : u ≠ r := c.ne_of_U_R hu hrR
  have hur' : u ≠ r' := c.ne_of_U_R hu hr'R
  have hqr : q ≠ r := c.ne_of_U_R hqU hrR
  have hqr' : q ≠ r' := c.ne_of_U_R hqU hr'R
  let S_rest := ((c.U.erase s).erase u).erase q
  have hu_er : u ∈ c.U.erase s := Finset.mem_erase.mpr ⟨hsu.symm, hu⟩
  have heven : S_rest.card = 2 * ((c.U.card - 3) / 2) := by
    dsimp [S_rest]
    rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem hu_er,
      Finset.card_erase_of_mem hsU]; omega
  obtain ⟨μ_rest, hfix_r, hmem_r⟩ := exists_fixedPointFree_on_even _ S_rest heven
  have hfix4 : ∀ z, (z = u ∨ z = r ∨ z = q ∨ z = r') → μ_rest.val z = z := by
    intro z hz
    apply hfix_r z
    intro hSr
    have hzU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))
    have hzq := Finset.ne_of_mem_erase hSr
    have hzu := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hSr)
    rcases hz with rfl | rfl | rfl | rfl
    · exact hzu rfl
    · exact c.ne_of_U_R hzU hrR rfl
    · exact hzq rfl
    · exact c.ne_of_U_R hzU hr'R rfl
  let S_act : Finset (Fin n) := S_rest ∪ {u, r, q, r'}
  have hinv_act : ∀ x, x ∉ S_act → c.μ₁.val x ∉ S_act := by
    intro x hx hy
    simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hSr | h | h | h | h
    · have hU' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))
      have := congrArg c.μ₁.val (c.fix_U hU'); rw [c.μ₁.prop x] at this
      exact hx (Finset.mem_union_left _ (this ▸ hSr))
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.fix_U hu] at this; exact hx (by simp [S_act, this])
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x] at this; exact hx (by simp [S_act, this, r'])
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.fix_U hqU] at this; exact hx (by simp [S_act, this])
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.μ₁.prop r] at this; exact hx (by simp [S_act, this])
  let μ_b := Matching.clearOn S_act c.μ₁ hinv_act
  let μ_a := Matching.addTwoPairs u r q r' μ_rest hur hqr' hq_ne_u.symm hur' hqr.symm hrr' hfix4
  have hfb : ∀ x ∈ S_act, μ_b.val x = x := fun _ hx ↦ Matching.clearOn_apply_mem _ _ hinv_act hx
  have hfa : ∀ x ∉ S_act, μ_a.val x = x := by
    intro x hx
    simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases hx with ⟨hnS, h1, h2, h3, h4⟩
    rw [Matching.addTwoPairs_apply]
    simp [h1, h2, h3, h4, hfix_r x hnS]
  let μ := Matching.disjointComp S_act μ_b μ_a hfb hfa
  have hμs : μ.val s = s := by
    have hn : s ∉ S_act := by
      simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hSr ↦ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))) rfl,
        hsu, c.ne_of_U_R hsU hrR, hq_ne_s.symm, c.ne_of_U_R hsU hr'R⟩
    rw [Matching.disjointComp_apply_not_mem _ _ _ hfb hfa hn,
      Matching.clearOn_apply_not_mem _ _ hinv_act hn, c.fix_U hsU]
  have hμu : μ.val u = r := by
    have hm : u ∈ S_act := by simp [S_act]
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hfa hm, Matching.addTwoPairs_apply]; simp
  have hμr : μ.val r = u := by simpa [hμu] using μ.prop u
  have hμq : μ.val q = r' := by
    have hm : q ∈ S_act := by simp [S_act]
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hfa hm, Matching.addTwoPairs_apply]
    simp [hq_ne_u, hqr]
  have hμr' : μ.val r' = q := by simpa [hμq] using μ.prop q
  have hmatched_U : ∀ v ∈ c.U, v ≠ s → μ.val v ≠ v := by
    intro v hvU hvs
    by_cases hvu : v = u
    · subst hvu; rw [hμu]; exact hur.symm
    · by_cases hvq : v = q
      · subst hvq; rw [hμq]; exact hqr'.symm
      · have hvSr : v ∈ S_rest :=
          Finset.mem_erase.mpr ⟨hvq, Finset.mem_erase.mpr ⟨hvu, Finset.mem_erase.mpr ⟨hvs, hvU⟩⟩⟩
        have hm : v ∈ S_act := Finset.mem_union_left _ hvSr
        rw [Matching.disjointComp_apply_mem _ _ _ hfb hfa hm, Matching.addTwoPairs_apply]
        simp [hvu, c.ne_of_U_R hvU hrR, hvq, c.ne_of_U_R hvU hr'R, (hmem_r v hvSr).2]
  have hnot := c.hno_stable μ
  rw [IsKStable, not_and_or] at hnot
  have hblk_ex := hnot.resolve_left (fun h ↦ h (isAcceptable_top μ))
  push Not at hblk_ex
  obtain ⟨i, j, hblk⟩ := hblk_ex
  have hcand : ∀ x y : Fin n, IsKBlockingPair ⊤ c.p.partnerRank 3 μ x y →
      (x ∈ c.U ∧ x ≠ u) ∨ x = r ∨ x = r' := by
    intro x y hb
    rcases c.mem_R_or_U x with hxR | hxU
    · by_cases hxr : x = r
      · exact Or.inr (Or.inl hxr)
      · by_cases hxr' : x = r'
        · exact Or.inr (Or.inr hxr')
        · have hn : x ∉ S_act := by
            simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun hSr ↦ c.ne_of_U_R
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))) hxR rfl,
              (c.ne_of_U_R hu hxR).symm, hxr, (c.ne_of_U_R hqU hxR).symm, hxr'⟩
          have hrk : c.p.partnerRank x (μ.val x) ≤ 3 := by
            rw [Matching.disjointComp_apply_not_mem _ _ _ hfb hfa hn,
              Matching.clearOn_apply_not_mem _ _ hinv_act hn]
            exact c.hμ₁_good x (c.mem_R_iff.mp hxR)
          exact (c.p.not_isKBlockingPair_of_le μ hrk y hb).elim
    · by_cases hxu : x = u
      · subst hxu
        exact (c.p.not_isKBlockingPair_of_le μ (hμu ▸ hur_le3) y hb).elim
      · exact Or.inl ⟨hxU, hxu⟩
  exact ⟨μ, i, j, hμs, hμu, hμr, hμq, hμr', hmatched_U,
    hcand i j hblk, hcand j i hblk.symm, hblk⟩

lemma no_good_edge_UR {u r : Fin n} (hu : u ∈ c.U) (hr : r ∈ c.R) :
    ¬ (c.p.partnerRank u r ≤ 3 ∧ c.p.partnerRank r u ≤ 3) := by
  rintro ⟨h1, h2⟩
  have hrA : r ∈ c.A u := Finset.mem_filter.mpr ⟨hr, h1⟩
  obtain ⟨μ, i, j, hμs, hμu, hμr, hμq, hμr', hmatched_U, hi_c, hj_c, hblk⟩ :=
    c.move2_master hu hrA (c.w_mem_rem hu)
  have hnot_r : ∀ y, ¬ IsKBlockingPair ⊤ c.p.partnerRank 3 μ r y :=
    c.p.not_isKBlockingPair_of_le μ (hμr ▸ h2)
  have hi_2 : (i ∈ c.U ∧ i ≠ u) ∨ i = c.μ₁.val r :=
    hi_c.imp_right (fun h ↦ h.resolve_left (fun h_eq ↦ hnot_r j (h_eq ▸ hblk)))
  have hj_2 : (j ∈ c.U ∧ j ≠ u) ∨ j = c.μ₁.val r :=
    hj_c.imp_right (fun h ↦ h.resolve_left (fun h_eq ↦ hnot_r i (h_eq ▸ hblk.symm)))
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hblk.1
  set s := c.winv u
  have hsU : s ∈ c.U := c.winv_mem hu
  have hws_eq : c.w s = u := c.w_winv hu
  set r' := c.μ₁.val r
  have hr'R : r' ∈ c.R := c.closed_R hr
  have hqr' : c.w u ≠ r' := c.ne_of_U_R (c.move1a hu).1 hr'R
  have hrr'_lt := c.partnerRank_lt_seven_of_ne (hμr' ▸ hqr')
  -- Helper ruling out `(v, y)` when `v ∈ U \ {u}` and `y ∈ (U \ {u}) ∪ {r'}`!
  have kill_U : ∀ v y : Fin n, v ∈ c.U → v ≠ u → ((y ∈ c.U ∧ y ≠ u) ∨ y = r') →
      IsKBlockingPair ⊤ c.p.partnerRank 3 μ v y → False := by
    intro v y hvU hvu hy_2 hb
    have hvy : v ≠ y := (SimpleGraph.top_adj _ _).1 hb.1
    have hn7 := c.hn
    rcases hy_2 with ⟨hyU, hyu⟩ | rfl
    · by_cases hvs : v = s
      · subst hvs
        have hry := c.partnerRank_lt_seven_of_ne (hmatched_U y hyU hvy.symm)
        rcases hb with ⟨_, _, hgs, hgy⟩
        rw [hμs, c.p.partnerRank_self] at hgs
        have hy_le3 : c.p.partnerRank y s ≤ 3 := by omega
        have hs_ge4 : 4 ≤ c.p.partnerRank s y := by
          by_contra hlt4; exact c.no_good_edge_in_U hsU hyU hvy ⟨by omega, hy_le3⟩
        exact hyu (((c.eq_w_iff s y).mp (by omega)).trans hws_eq)
      · by_cases hys : y = s
        · subst hys
          have hrv := c.partnerRank_lt_seven_of_ne (hmatched_U v hvU hvy)
          rcases hb with ⟨_, _, hgv, hgs⟩
          rw [hμs, c.p.partnerRank_self] at hgs
          have hv_le3 : c.p.partnerRank v s ≤ 3 := by omega
          have hs_ge4 : 4 ≤ c.p.partnerRank s v := by
            by_contra hlt4; exact c.no_good_edge_in_U hsU hvU hvy.symm ⟨by omega, hv_le3⟩
          exact hvu (((c.eq_w_iff s v).mp (by omega)).trans hws_eq)
        · have hrv := c.partnerRank_lt_seven_of_ne (hmatched_U v hvU hvs)
          have hry := c.partnerRank_lt_seven_of_ne (hmatched_U y hyU hys)
          rcases hb with ⟨_, _, hgv, hgy⟩
          exact c.no_good_edge_in_U hvU hyU hvy ⟨by omega, by omega⟩
    · -- `y = r'`!
      by_cases hvs : v = s
      · subst hvs
        rcases hb with ⟨_, _, hgs, hgr'⟩
        rw [hμs, c.p.partnerRank_self] at hgs
        have hr'_le3 : c.p.partnerRank r' s ≤ 3 := by omega
        have hs_ne4 : c.p.partnerRank s r' ≠ 4 := fun h4 ↦
          c.ne_of_U_R hu hr'R (hws_eq.symm.trans ((c.eq_w_iff s r').mp h4).symm)
        have hs_le3 : c.p.partnerRank s r' ≤ 3 := by omega
        exact c.cross_aug_excl hu hsU hvu.symm hr h1 h2 ⟨hs_le3, hr'_le3⟩
      · have hrv := c.partnerRank_lt_seven_of_ne (hmatched_U v hvU hvs)
        rcases hb with ⟨_, _, hgv, hgr'⟩
        have hv_le3 : c.p.partnerRank v r' ≤ 3 := by omega
        have hr'_le3 : c.p.partnerRank r' v ≤ 3 := by omega
        exact c.cross_aug_excl hu hvU hvu.symm hr h1 h2 ⟨hv_le3, hr'_le3⟩
  rcases hi_2 with ⟨hiU, hiu⟩ | rfl
  · exact kill_U i j hiU hiu hj_2 hblk
  · rcases hj_2 with ⟨hjU, hju⟩ | rfl
    · exact kill_U j r' hjU hju (Or.inr rfl) hblk.symm
    · exact hij rfl

lemma hI3 {u r q : Fin n} (hu : u ∈ c.U) (hrA : r ∈ c.A u)
    (hq_mem : q ∈ (c.U.erase (c.winv u)).erase u) :
    c.p.partnerRank r (c.μ₁.val r) + 3 ≤ c.p.partnerRank r u ∧
    c.p.partnerRank (c.μ₁.val r) r + 3 ≤ c.p.partnerRank (c.μ₁.val r) q := by
  rcases Finset.mem_filter.mp hrA with ⟨hrR, _⟩
  have hqU : q ∈ c.U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_mem)
  obtain ⟨μ, i, j, hμs, hμu, hμr, hμq, hμr', hmatched_U, hi_c, hj_c, hblk⟩ :=
    c.move2_master hu hrA hq_mem
  set s := c.winv u
  have hsU : s ∈ c.U := c.winv_mem hu
  have hws_eq : c.w s = u := c.w_winv hu
  set r' := c.μ₁.val r
  have hr'R : r' ∈ c.R := c.closed_R hrR
  have hrr_lt := c.partnerRank_lt_seven_of_ne (hμr ▸ c.ne_of_U_R hu hrR)
  have hrr'_lt := c.partnerRank_lt_seven_of_ne (hμr' ▸ c.ne_of_U_R hqU hr'R)
  have no_U_endpoint : ∀ v y : Fin n, v ∈ c.U → v ≠ u →
      ((y ∈ c.U ∧ y ≠ u) ∨ y = r ∨ y = r') → IsKBlockingPair ⊤ c.p.partnerRank 3 μ v y → False := by
    intro v y hvU hvu hy_c hb
    have hvy : v ≠ y := (SimpleGraph.top_adj _ _).1 hb.1
    have hn7 := c.hn
    rcases hy_c with ⟨hyU, hyu⟩ | hy_eq | hy_eq
    · by_cases hvs : v = s
      · subst hvs
        have hry := c.partnerRank_lt_seven_of_ne (hmatched_U y hyU hvy.symm)
        rcases hb with ⟨_, _, hgs, hgy⟩
        rw [hμs, c.p.partnerRank_self] at hgs
        have hy_le3 : c.p.partnerRank y s ≤ 3 := by omega
        have hs_ge4 : 4 ≤ c.p.partnerRank s y := by
          by_contra hlt4; exact c.no_good_edge_in_U hsU hyU hvy ⟨by omega, hy_le3⟩
        exact hyu (((c.eq_w_iff s y).mp (by omega)).trans hws_eq)
      · by_cases hys : y = s
        · subst hys
          have hrv := c.partnerRank_lt_seven_of_ne (hmatched_U v hvU hvy)
          rcases hb with ⟨_, _, hgv, hgs⟩
          rw [hμs, c.p.partnerRank_self] at hgs
          have hv_le3 : c.p.partnerRank v s ≤ 3 := by omega
          have hs_ge4 : 4 ≤ c.p.partnerRank s v := by
            by_contra hlt4; exact c.no_good_edge_in_U hsU hvU hvy.symm ⟨by omega, hv_le3⟩
          exact hvu (((c.eq_w_iff s v).mp (by omega)).trans hws_eq)
        · have hrv := c.partnerRank_lt_seven_of_ne (hmatched_U v hvU hvs)
          have hry := c.partnerRank_lt_seven_of_ne (hmatched_U y hyU hys)
          rcases hb with ⟨_, _, hgv, hgy⟩
          exact c.no_good_edge_in_U hvU hyU hvy ⟨by omega, by omega⟩
    · rw [hy_eq] at hb
      by_cases hvs : v = s
      · subst hvs
        rcases hb with ⟨_, _, hgs, hgr⟩
        rw [hμs, c.p.partnerRank_self] at hgs
        have hs_ne4 : c.p.partnerRank s r ≠ 4 := fun h4 ↦
          c.ne_of_U_R hu hrR (hws_eq.symm.trans ((c.eq_w_iff s r).mp h4).symm)
        exact c.no_good_edge_UR hsU hrR ⟨by omega, by omega⟩
      · have hrv := c.partnerRank_lt_seven_of_ne (hmatched_U v hvU hvs)
        rcases hb with ⟨_, _, hgv, hgr⟩
        exact c.no_good_edge_UR hvU hrR ⟨by omega, by omega⟩
    · rw [hy_eq] at hb
      by_cases hvs : v = s
      · subst hvs
        rcases hb with ⟨_, _, hgs, hgr'⟩
        rw [hμs, c.p.partnerRank_self] at hgs
        have hs_ne4 : c.p.partnerRank s r' ≠ 4 := fun h4 ↦
          c.ne_of_U_R hu hr'R (hws_eq.symm.trans ((c.eq_w_iff s r').mp h4).symm)
        exact c.no_good_edge_UR hsU hr'R ⟨by omega, by omega⟩
      · have hrv := c.partnerRank_lt_seven_of_ne (hmatched_U v hvU hvs)
        rcases hb with ⟨_, _, hgv, hgr'⟩
        exact c.no_good_edge_UR hvU hr'R ⟨by omega, by omega⟩
  have hi_rr' : i = r ∨ i = r' := hi_c.resolve_left (fun h ↦ no_U_endpoint i j h.1 h.2 hj_c hblk)
  have hj_rr' : j = r ∨ j = r' := hj_c.resolve_left (fun h ↦ no_U_endpoint j i h.1 h.2 hi_c hblk.symm)
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hblk.1
  rcases hi_rr' with hi_eq | hi_eq <;> rcases hj_rr' with hj_eq | hj_eq
  · exact (hij (hi_eq.trans hj_eq.symm)).elim
  · rw [hi_eq, hj_eq] at hblk; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμr] at h1; rw [hμr'] at h2; exact ⟨h1, h2⟩
  · rw [hi_eq, hj_eq] at hblk; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμr'] at h1; rw [hμr] at h2; exact ⟨h2, h1⟩
  · exact (hij (hi_eq.trans hj_eq.symm)).elim

/-! ### Step 3: Move 3 (`1-swap-red-single`), `(I4)`, and Exact Sizes `|R| = 4, |U| = 3` -/

lemma hI4 {x s : Fin n} (hxR : x ∈ c.R) (hsU : s ∈ c.U) (hxs_le3 : c.p.partnerRank x s ≤ 3) :
    c.p.partnerRank (c.μ₁.val x) s = 4 ∧ c.μ₁.val x ∈ c.A s := by
  obtain ⟨t, ht⟩ := c.even_R
  have hsum := c.card_RU
  have hge3 := c.card_U_ge_three
  set y := c.μ₁.val x
  have hyR : y ∈ c.R := c.closed_R hxR
  have hxy : x ≠ y := fun h ↦ (c.mem_R_iff.mp hxR) h.symm
  have hxs_ne : x ≠ s := (c.ne_of_U_R hsU hxR).symm
  have hys_ne : y ≠ s := (c.ne_of_U_R hsU hyR).symm
  set x_star := c.w y
  have hex_μU : ∃ μ_U : Matching (Fin n),
      (∀ z ∉ c.U.erase s, μ_U.val z = z) ∧
      (∀ z ∈ c.U.erase s, μ_U.val z ∈ c.U.erase s ∧ μ_U.val z ≠ z) ∧
      (x_star ∈ c.U.erase s → ¬ (c.p.partnerRank x_star y + 3 ≤ c.p.partnerRank x_star (μ_U.val x_star))) := by
    by_cases hxs_mem : x_star ∈ c.U.erase s
    · have hxstarU : x_star ∈ c.U := Finset.mem_of_mem_erase hxs_mem
      let partner : Fin n := if c.winv x_star = s then c.w x_star else c.winv x_star
      have hp_mem : partner ∈ (c.U.erase s).erase x_star := by
        dsimp [partner]
        by_cases heq_w : c.winv x_star = s
        · simp only [heq_w, ↓reduceIte]
          rw [Finset.mem_erase, Finset.mem_erase]
          refine ⟨c.w_ne_self x_star, ?_, (c.move1a hxstarU).1⟩
          intro hws_s
          have h1 : x_star = c.w s := by rw [← heq_w, c.w_winv hxstarU]
          rw [h1] at hws_s
          exact c.w_no_two_cycle hsU hws_s
        · simp only [heq_w, ↓reduceIte]
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨c.winv_ne_self hxstarU, heq_w, c.winv_mem hxstarU⟩
      have hp_ne_xs : partner ≠ x_star := Finset.ne_of_mem_erase hp_mem
      let S_r := ((c.U.erase s).erase x_star).erase partner
      have hev : S_r.card = 2 * ((c.U.card - 3) / 2) := by
        dsimp [S_r]
        rw [Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem hxs_mem,
          Finset.card_erase_of_mem hsU]; omega
      obtain ⟨μ_r, hfr, hmr⟩ := exists_fixedPointFree_on_even _ S_r hev
      have hn1 : x_star ∉ S_r := by simp [S_r]
      have hn2 : partner ∉ S_r := Finset.notMem_erase _ _
      let μ_U := μ_r.pairSingles hp_ne_xs.symm (hfr x_star hn1) (hfr partner hn2)
      refine ⟨μ_U, ?_, ?_, ?_⟩
      · intro z hz
        have hz1 : z ≠ x_star := fun h ↦ hz (h ▸ hxs_mem)
        have hz2 : z ≠ partner := fun h ↦ hz (h ▸ Finset.mem_of_mem_erase hp_mem)
        have hz3 : z ∉ S_r := fun h ↦ hz (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        rw [Matching.pairSingles_of_ne μ_r hp_ne_xs.symm _ _ hz1 hz2]
        exact hfr z hz3
      · intro z hz
        by_cases hz1 : z = x_star
        · subst hz1
          exact ⟨by simpa [μ_U] using Finset.mem_of_mem_erase hp_mem, by simpa [μ_U] using hp_ne_xs⟩
        · by_cases hz2 : z = partner
          · subst hz2
            exact ⟨by simpa [μ_U] using hxs_mem, by simpa [μ_U] using hp_ne_xs.symm⟩
          · have hz3 : z ∈ S_r := Finset.mem_erase.mpr ⟨hz2, Finset.mem_erase.mpr ⟨hz1, hz⟩⟩
            rw [Matching.pairSingles_of_ne μ_r hp_ne_xs.symm _ _ hz1 hz2]
            obtain ⟨hm, hne⟩ := hmr z hz3
            exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm), hne⟩
      · intro _ hgain
        have hμxs : μ_U.val x_star = partner := by simp [μ_U]
        rw [hμxs] at hgain
        dsimp [partner] at hgain
        by_cases heq_w : c.winv x_star = s
        · simp only [heq_w, ↓reduceIte] at hgain
          rw [c.hrk_w x_star] at hgain
          have hrk1 : c.p.partnerRank x_star s = 1 := heq_w ▸ c.hrk_winv hxstarU
          have hrk_ne1 : c.p.partnerRank x_star y ≠ 1 := fun h1 ↦
            hys_ne (c.p.partnerRank_injective x_star (h1.trans hrk1.symm))
          have hpos := c.p.partnerRank_pos x_star y
          omega
        · simp only [heq_w, ↓reduceIte] at hgain
          rw [c.hrk_winv hxstarU] at hgain
          have hpos := c.p.partnerRank_pos x_star y
          omega
    · have hev : (c.U.erase s).card = 2 * ((c.U.card - 1) / 2) := by
        rw [Finset.card_erase_of_mem hsU]; omega
      obtain ⟨μ_U, hfr, hmr⟩ := exists_fixedPointFree_on_even _ (c.U.erase s) hev
      exact ⟨μ_U, hfr, hmr, fun h ↦ (hxs_mem h).elim⟩
  obtain ⟨μ_U, hfrU, hmrU, hno_xstar⟩ := hex_μU
  let S_act : Finset (Fin n) := (c.U.erase s) ∪ {x, s, y}
  have hinv_act : ∀ z, z ∉ S_act → c.μ₁.val z ∉ S_act := by
    intro z hz hw
    simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hUe | h | h | h
    · have hUz := Finset.mem_of_mem_erase hUe
      have := congrArg c.μ₁.val (c.fix_U hUz); rw [c.μ₁.prop z] at this
      exact hz (Finset.mem_union_left _ (this ▸ hUe))
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop z] at this; exact hz (by simp [S_act, this, y])
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop z, c.fix_U hsU] at this; exact hz (by simp [S_act, this])
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop z, c.μ₁.prop x] at this; exact hz (by simp [S_act, this])
  let μ_b := Matching.clearOn S_act c.μ₁ hinv_act
  have hx_not_Ue : x ∉ c.U.erase s := fun h ↦ c.ne_of_U_R (Finset.mem_of_mem_erase h) hxR rfl
  have hs_not_Ue : s ∉ c.U.erase s := Finset.notMem_erase s _
  have hy_not_Ue : y ∉ c.U.erase s := fun h ↦ c.ne_of_U_R (Finset.mem_of_mem_erase h) hyR rfl
  let μ_a := μ_U.pairSingles hxs_ne (hfrU x hx_not_Ue) (hfrU s hs_not_Ue)
  have hfb : ∀ z ∈ S_act, μ_b.val z = z := fun _ hz ↦ Matching.clearOn_apply_mem _ _ hinv_act hz
  have hfa : ∀ z ∉ S_act, μ_a.val z = z := by
    intro z hz
    simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rcases hz with ⟨hnU, h1, h2, _⟩
    rw [Matching.pairSingles_of_ne μ_U hxs_ne _ _ h1 h2]
    exact hfrU z hnU
  let μ := Matching.disjointComp S_act μ_b μ_a hfb hfa
  have hμx : μ.val x = s := by
    have hm : x ∈ S_act := by simp [S_act]
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hfa hm]; simp [μ_a]
  have hμs : μ.val s = x := by simpa [hμx] using μ.prop x
  have hμy : μ.val y = y := by
    have hm : y ∈ S_act := by simp [S_act]
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hfa hm,
      Matching.pairSingles_of_ne μ_U hxs_ne _ _ hxy.symm hys_ne]
    exact hfrU y hy_not_Ue
  have hμ_Ue : ∀ v ∈ c.U.erase s, μ.val v = μ_U.val v := by
    intro v hv
    have hm : v ∈ S_act := Finset.mem_union_left _ hv
    have nvx : v ≠ x := c.ne_of_U_R (Finset.mem_of_mem_erase hv) hxR
    have nvs : v ≠ s := Finset.ne_of_mem_erase hv
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hfa hm,
      Matching.pairSingles_of_ne μ_U hxs_ne _ _ nvx nvs]
  have hnot := c.hno_stable μ
  rw [IsKStable, not_and_or] at hnot
  have hblk_ex := hnot.resolve_left (fun h ↦ h (isAcceptable_top μ))
  push Not at hblk_ex
  obtain ⟨i, j, hblk⟩ := hblk_ex
  have hcand : ∀ a b : Fin n, IsKBlockingPair ⊤ c.p.partnerRank 3 μ a b → a ∈ c.U ∨ a = y := by
    intro a b hb
    rcases c.mem_R_or_U a with haR | haU
    · by_cases hax : a = x
      · subst hax; exact (c.p.not_isKBlockingPair_of_le μ (hμx ▸ hxs_le3) b hb).elim
      · by_cases hay : a = y
        · exact Or.inr hay
        · have hn : a ∉ S_act := by
            simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun hUe ↦ c.ne_of_U_R (Finset.mem_of_mem_erase hUe) haR rfl,
              hax, (c.ne_of_U_R hsU haR).symm, hay⟩
          have hrk : c.p.partnerRank a (μ.val a) ≤ 3 := by
            rw [Matching.disjointComp_apply_not_mem _ _ _ hfb hfa hn,
              Matching.clearOn_apply_not_mem _ _ hinv_act hn]
            exact c.hμ₁_good a (c.mem_R_iff.mp haR)
          exact (c.p.not_isKBlockingPair_of_le μ hrk b hb).elim
    · exact Or.inl haU
  have hno_Ue : ∀ v ∈ c.U.erase s, ∀ b : Fin n, ¬ IsKBlockingPair ⊤ c.p.partnerRank 3 μ v b := by
    intro v hv b hb
    have hvU : v ∈ c.U := Finset.mem_of_mem_erase hv
    have hvb : v ≠ b := (SimpleGraph.top_adj _ _).1 hb.1
    have hrv_lt := c.partnerRank_lt_seven_of_ne (show μ.val v ≠ v by rw [hμ_Ue v hv]; exact (hmrU v hv).2)
    rcases hcand b v hb.symm with hbU | hb_eq
    · have hrb_lt : c.p.partnerRank b (μ.val b) < 7 := by
        by_cases hbs : b = s
        · subst hbs; exact c.partnerRank_lt_seven_of_ne (hμs ▸ hxs_ne)
        · have hb_er : b ∈ c.U.erase s := Finset.mem_erase.mpr ⟨hbs, hbU⟩
          exact c.partnerRank_lt_seven_of_ne (show μ.val b ≠ b by rw [hμ_Ue b hb_er]; exact (hmrU b hb_er).2)
      rcases hb with ⟨_, _, hgv, hgb⟩
      exact c.no_good_edge_in_U hvU hbU hvb ⟨by omega, by omega⟩
    · rw [hb_eq] at hb
      rcases hb with ⟨_, _, hgv, hgy⟩
      have hn7 := c.hn
      rw [hμy, c.p.partnerRank_self] at hgy
      have hv_le3 : c.p.partnerRank v y ≤ 3 := by omega
      have hy_ge4 : 4 ≤ c.p.partnerRank y v := by
        by_contra hlt4; exact c.no_good_edge_UR hvU hyR ⟨hv_le3, by omega⟩
      have hv_eq : v = x_star := (c.eq_w_iff y v).mp (by omega)
      subst hv_eq
      rw [hμ_Ue x_star hv] at hgv
      exact hno_xstar hv hgv
  have hi_ys : i = s ∨ i = y := by
    rcases hcand i j hblk with hiU | hi_eq
    · by_cases his : i = s
      · exact Or.inl his
      · exact (hno_Ue i (Finset.mem_erase.mpr ⟨his, hiU⟩) j hblk).elim
    · exact Or.inr hi_eq
  have hj_ys : j = s ∨ j = y := by
    rcases hcand j i hblk.symm with hjU | hj_eq
    · by_cases hjs : j = s
      · exact Or.inl hjs
      · exact (hno_Ue j (Finset.mem_erase.mpr ⟨hjs, hjU⟩) i hblk.symm).elim
    · exact Or.inr hj_eq
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hblk.1
  have hrs_lt := c.partnerRank_lt_seven_of_ne (hμs ▸ hxs_ne)
  have hblk_sy : IsKBlockingPair ⊤ c.p.partnerRank 3 μ s y := by
    rcases hi_ys with hi_eq | hi_eq <;> rcases hj_ys with hj_eq | hj_eq
    · exact (hij (hi_eq.trans hj_eq.symm)).elim
    · rwa [hi_eq, hj_eq] at hblk
    · rw [hi_eq, hj_eq] at hblk; exact hblk.symm
    · exact (hij (hi_eq.trans hj_eq.symm)).elim
  rcases hblk_sy with ⟨_, _, hgs, hgy⟩
  have hn7 := c.hn
  rw [hμy, c.p.partnerRank_self] at hgy
  have hs_le3 : c.p.partnerRank s y ≤ 3 := by omega
  have hy_ge4 : 4 ≤ c.p.partnerRank y s := by
    by_contra hlt4; exact c.no_good_edge_UR hsU hyR ⟨hs_le3, by omega⟩
  exact ⟨by omega, Finset.mem_filter.mpr ⟨hyR, hs_le3⟩⟩

lemma card_R_eq_four_and_U_eq_three : c.R.card = 4 ∧ c.U.card = 3 := by
  obtain ⟨t, ht⟩ := c.even_R
  have hsum := c.card_RU
  have hge3 := c.card_U_ge_three
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (show 0 < c.U.card by omega)
  have hR_ge2 : 2 ≤ c.R.card := by
    have hsubA : c.A u0 ⊆ c.R := Finset.filter_subset _ _
    have := Finset.card_le_card hsubA
    rwa [c.card_A hu0] at this
  obtain ⟨x0, hx0R⟩ := Finset.card_pos.mp (show 0 < c.R.card by omega)
  let T3 := Finset.univ.filter (fun z : Fin n ↦ c.p.partnerRank x0 z ≤ 3)
  have hT3_card : T3.card = 3 := c.p.card_partnerRank_le x0 (by have := c.hn; omega)
  have hTU_le1 : (T3 ∩ c.U).card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun s₁ hs₁ s₂ hs₂ ↦ ?_)
    rcases Finset.mem_inter.mp hs₁ with ⟨ht₁, hu₁⟩
    rcases Finset.mem_inter.mp hs₂ with ⟨ht₂, hu₂⟩
    have h1 := (c.hI4 hx0R hu₁ (Finset.mem_filter.mp ht₁).2).1
    have h2 := (c.hI4 hx0R hu₂ (Finset.mem_filter.mp ht₂).2).1
    exact c.p.partnerRank_injective (c.μ₁.val x0) (h1.trans h2.symm)
  have hpart : T3 = (T3 ∩ c.R) ∪ (T3 ∩ c.U) := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hz; rcases c.mem_R_or_U z with hR | hU
      · exact Or.inl ⟨hz, hR⟩
      · exact Or.inr ⟨hz, hU⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hdisj_p : Disjoint (T3 ∩ c.R) (T3 ∩ c.U) := Disjoint.mono inf_le_right inf_le_right c.disj_RU
  have hTR_ge2 : 2 ≤ (T3 ∩ c.R).card := by
    have := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj_p, hT3_card] at this
    omega
  have hx0_not : x0 ∉ T3 ∩ c.R := by
    intro hm
    have hle := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2
    rw [c.p.partnerRank_self, c.hn] at hle; omega
  have hsub : insert x0 (T3 ∩ c.R) ⊆ c.R := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzr
    · exact hx0R
    · exact (Finset.mem_inter.mp hzr).2
  have hR_ge3 : 3 ≤ c.R.card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx0_not] at this
    omega
  omega

/-! ### Step 4: Three-Cycle Structure on `U` and `2-Swap` Cross Surgeries (Moves 4A & 4B) -/

lemma U_eq_triple {u : Fin n} (hu : u ∈ c.U) :
    c.U = {c.winv u, u, c.w u} ∧
    c.winv u ≠ u ∧ c.winv u ≠ c.w u ∧ u ≠ c.w u ∧
    c.w (c.w u) = c.winv u := by
  have hU3 : c.U.card = 3 := c.card_R_eq_four_and_U_eq_three.2
  have hsuU := c.winv_mem hu
  have hwuU := (c.move1a hu).1
  have h1 : c.winv u ≠ u := c.winv_ne_self hu
  have h3 : u ≠ c.w u := (c.w_ne_self u).symm
  have h2 : c.winv u ≠ c.w u := by
    intro heq
    have := congrArg c.w heq
    rw [c.w_winv hu] at this
    exact c.w_no_two_cycle hu this.symm
  have hU_eq : c.U = {c.winv u, u, c.w u} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hsuU
      · exact hu
      · exact hwuU
    · rw [hU3]
      have m1 : c.winv u ∉ ({u, c.w u} : Finset (Fin n)) := by simp [h1, h2]
      have m2 : u ∉ ({c.w u} : Finset (Fin n)) := by simp [h3]
      rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2, Finset.card_singleton]
  have hww : c.w (c.w u) = c.winv u := by
    have hm : c.w (c.w u) ∈ c.U := (c.move1a hwuU).1
    rw [hU_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h_eq | h_2c | h_fix
    · exact h_eq
    · exact (c.w_no_two_cycle hu h_2c).elim
    · exact (c.w_ne_self (c.w u) h_fix).elim
  exact ⟨hU_eq, h1, h2, h3, hww⟩

lemma R_perm_eq {z₁ z₂ : Fin n} (hz₁ : z₁ ∈ c.R) (hz₂ : z₂ ∈ c.R)
    (hne1 : z₂ ≠ z₁) (hne2 : z₂ ≠ c.μ₁.val z₁) :
    c.R = {z₁, z₂, c.μ₁.val z₁, c.μ₁.val z₂} ∧
    z₁ ≠ c.μ₁.val z₁ ∧ z₁ ≠ c.μ₁.val z₂ ∧ z₂ ≠ c.μ₁.val z₁ ∧ z₂ ≠ c.μ₁.val z₂ ∧
    c.μ₁.val z₁ ≠ c.μ₁.val z₂ := by
  have hR4 : c.R.card = 4 := c.card_R_eq_four_and_U_eq_three.1
  have h1 : z₁ ≠ c.μ₁.val z₁ := fun h ↦ (c.mem_R_iff.mp hz₁) h.symm
  have h2 : z₂ ≠ c.μ₁.val z₂ := fun h ↦ (c.mem_R_iff.mp hz₂) h.symm
  have h3 : z₁ ≠ c.μ₁.val z₂ := by
    intro h; have := congrArg c.μ₁.val h; rw [c.μ₁.prop z₂] at this; exact hne2 this.symm
  have h4 : c.μ₁.val z₁ ≠ c.μ₁.val z₂ := c.μ₁.val.injective.ne hne1.symm
  refine ⟨?_, h1, h3, hne2, h2, h4⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hz₁
    · exact hz₂
    · exact c.closed_R hz₁
    · exact c.closed_R hz₂
  · rw [hR4]
    have m1 : z₁ ∉ ({z₂, c.μ₁.val z₁, c.μ₁.val z₂} : Finset (Fin n)) := by simp [hne1.symm, h1, h3]
    have m2 : z₂ ∉ ({c.μ₁.val z₁, c.μ₁.val z₂} : Finset (Fin n)) := by simp [hne2, h2]
    have m3 : c.μ₁.val z₁ ∉ ({c.μ₁.val z₂} : Finset (Fin n)) := by simp [h4]
    rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2,
      Finset.card_insert_of_notMem m3, Finset.card_singleton]

/-- Mutual top-3 cross-edge relation on `R`. -/
def crossAdj (z₁ z₂ : Fin n) : Prop :=
  z₁ ∈ c.R ∧ z₂ ∈ c.R ∧ z₂ ≠ z₁ ∧ z₂ ≠ c.μ₁.val z₁ ∧
    c.p.partnerRank z₁ z₂ ≤ 3 ∧ c.p.partnerRank z₂ z₁ ≤ 3

/-- Predicate that red agent `z` ranks at least one black agent in `U` at `≤ 3`. -/
def hasU (z : Fin n) : Prop := ∃ s ∈ c.U, c.p.partnerRank z s ≤ 3

/-- Core 3-pair surgery on `R = {z₁, z₂, a, b}` and `U = {winv u, u, w u}`:
form `μ = threePairs z₁ z₂ u a (w u) b` (fixing `winv u`), and deduce that any 3-blocking pair `(i, j)`
lies inside `{z₂, a, b}`! -/
lemma three_swap_red_block {z₁ z₂ a b u : Fin n}
    (hu : u ∈ c.U) (hR_eq : c.R = {z₁, z₂, a, b})
    (hz12 : z₁ ≠ z₂) (hz1a : z₁ ≠ a) (hz1b : z₁ ≠ b)
    (hz2a : z₂ ≠ a) (hz2b : z₂ ≠ b) (hab : a ≠ b)
    (hz1_le : c.p.partnerRank z₁ z₂ ≤ 3) (hua_le : c.p.partnerRank u a ≤ 3) :
    ∃ (μ : Matching (Fin n)) (i j : Fin n),
      μ.val u = a ∧ μ.val a = u ∧ μ.val (c.w u) = b ∧ μ.val b = c.w u ∧
      μ.val z₁ = z₂ ∧ μ.val z₂ = z₁ ∧
      i ∈ ({z₂, a, b} : Finset (Fin n)) ∧ j ∈ ({z₂, a, b} : Finset (Fin n)) ∧
      IsKBlockingPair ⊤ c.p.partnerRank 3 μ i j := by
  obtain ⟨hU_eq, hsu_u, hsu_wu, hu_wu, _⟩ := c.U_eq_triple hu
  have hz1R : z₁ ∈ c.R := by simp [hR_eq]
  have hz2R : z₂ ∈ c.R := by simp [hR_eq]
  have haR : a ∈ c.R := by simp [hR_eq]
  have hbR : b ∈ c.R := by simp [hR_eq]
  have hwuU : c.w u ∈ c.U := (c.move1a hu).1
  have hsuU : c.winv u ∈ c.U := c.winv_mem hu
  let μ := Matching.threePairs z₁ z₂ u a (c.w u) b
    hz12 (c.ne_of_U_R hu haR) (c.ne_of_U_R hwuU hbR)
    (c.ne_of_U_R hu hz1R).symm hz1a (c.ne_of_U_R hwuU hz1R).symm hz1b
    (c.ne_of_U_R hu hz2R).symm hz2a (c.ne_of_U_R hwuU hz2R).symm hz2b
    hu_wu (c.ne_of_U_R hu hbR) (c.ne_of_U_R hwuU haR).symm hab
  have hμ_su : μ.val (c.winv u) = c.winv u := by
    rw [Matching.threePairs_apply]
    simp [c.ne_of_U_R hsuU hz1R, c.ne_of_U_R hsuU hz2R, hsu_u, c.ne_of_U_R hsuU haR,
      hsu_wu, c.ne_of_U_R hsuU hbR]
  have hμ_u : μ.val u = a := by
    rw [Matching.threePairs_apply]
    simp [c.ne_of_U_R hu hz1R, c.ne_of_U_R hu hz2R]
  have hμ_a : μ.val a = u := by simpa [hμ_u] using μ.prop u
  have hμ_wu : μ.val (c.w u) = b := by
    rw [Matching.threePairs_apply]
    simp [c.ne_of_U_R hwuU hz1R, c.ne_of_U_R hwuU hz2R, hu_wu.symm, c.ne_of_U_R hwuU haR]
  have hμ_b : μ.val b = c.w u := by simpa [hμ_wu] using μ.prop (c.w u)
  have hμ_z1 : μ.val z₁ = z₂ := by rw [Matching.threePairs_apply]; simp
  have hμ_z2 : μ.val z₂ = z₁ := by simpa [hμ_z1] using μ.prop z₁
  have hnot := c.hno_stable μ
  rw [IsKStable, not_and_or] at hnot
  have hblk_ex := hnot.resolve_left (fun h ↦ h (isAcceptable_top μ))
  push Not at hblk_ex
  obtain ⟨i, j, hblk⟩ := hblk_ex
  have hcand5 : ∀ v y : Fin n, IsKBlockingPair ⊤ c.p.partnerRank 3 μ v y →
      v ∈ ({c.winv u, c.w u, z₂, a, b} : Finset (Fin n)) := by
    intro v y hb
    rcases c.mem_R_or_U v with hvR | hvU
    · rw [hR_eq] at hvR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
      rcases hvR with rfl | rfl | rfl | rfl
      · exact (c.p.not_isKBlockingPair_of_le μ (hμ_z1 ▸ hz1_le) y hb).elim
      · simp
      · simp
      · simp
    · rw [hU_eq] at hvU
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvU
      rcases hvU with rfl | rfl | rfl
      · simp
      · exact (c.p.not_isKBlockingPair_of_le μ (hμ_u ▸ hua_le) y hb).elim
      · simp
  have hi5 := hcand5 i j hblk
  have hj5 := hcand5 j i hblk.symm
  have hr_lt : ∀ v : Fin n, v ∈ ({c.w u, z₂, a, b} : Finset (Fin n)) → c.p.partnerRank v (μ.val v) < 7 := by
    intro v hv
    apply c.partnerRank_lt_seven_of_ne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rw [hμ_wu]; exact (c.ne_of_U_R hwuU hbR).symm
    · rw [hμ_z2]; exact hz12
    · rw [hμ_a]; exact c.ne_of_U_R hu haR
    · rw [hμ_b]; exact c.ne_of_U_R hwuU hbR
  have hno_U : ∀ x y : Fin n, x ∈ ({c.winv u, c.w u, z₂, a, b} : Finset (Fin n)) →
      y ∈ ({c.winv u, c.w u, z₂, a, b} : Finset (Fin n)) →
      IsKBlockingPair ⊤ c.p.partnerRank 3 μ x y → x ∈ ({z₂, a, b} : Finset (Fin n)) := by
    intro x y hx hy hb
    have hxy : x ≠ y := (SimpleGraph.top_adj _ _).1 hb.1
    have hn7 := c.hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx_eq | hx_eq | h1 | h2 | h3
    · exfalso
      rw [hx_eq] at hb hxy
      have hy_m : y ∈ ({c.w u, z₂, a, b} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        exact hy.resolve_left (fun h ↦ hxy h.symm)
      have hry := hr_lt y hy_m
      rcases hb with ⟨_, _, hgx, hgy⟩
      rw [hμ_su, c.p.partnerRank_self] at hgx
      have hy_le3 : c.p.partnerRank y (c.winv u) ≤ 3 := by omega
      have hsu_ne4 : c.p.partnerRank (c.winv u) y ≠ 4 := by
        intro h4
        have hyeq : y = u := ((c.eq_w_iff (c.winv u) y).mp h4).trans (c.w_winv hu)
        rw [hyeq] at hy_m
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_m
        rcases hy_m with h | h | h | h
        · exact hu_wu h
        · exact c.ne_of_U_R hu hz2R h
        · exact c.ne_of_U_R hu haR h
        · exact c.ne_of_U_R hu hbR h
      have hsu_le3 : c.p.partnerRank (c.winv u) y ≤ 3 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_m
      rcases hy_m with hy_eq | hy_eq | hy_eq | hy_eq <;> rw [hy_eq] at hsu_le3 hy_le3 hxy
      · exact c.no_good_edge_in_U hsuU hwuU hxy ⟨hsu_le3, hy_le3⟩
      · exact c.no_good_edge_UR hsuU hz2R ⟨hsu_le3, hy_le3⟩
      · exact c.no_good_edge_UR hsuU haR ⟨hsu_le3, hy_le3⟩
      · exact c.no_good_edge_UR hsuU hbR ⟨hsu_le3, hy_le3⟩
    · exfalso
      rw [hx_eq] at hb hxy
      have hrx := hr_lt (c.w u) (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy_eq | hy_eq | hy_eq | hy_eq | hy_eq
      · rw [hy_eq] at hb hxy
        rcases hb with ⟨_, _, hgx, hgy⟩
        rw [hμ_su, c.p.partnerRank_self] at hgy
        have hx_le3 : c.p.partnerRank (c.w u) (c.winv u) ≤ 3 := by omega
        have hge4 : 4 ≤ c.p.partnerRank (c.winv u) (c.w u) := by
          by_contra hlt4; exact c.no_good_edge_in_U hsuU hwuU hxy.symm ⟨by omega, hx_le3⟩
        have heq : c.w u = u := ((c.eq_w_iff (c.winv u) (c.w u)).mp (by omega)).trans (c.w_winv hu)
        exact hu_wu heq.symm
      · exact hxy hy_eq.symm
      · rw [hy_eq] at hb; have hry := hr_lt z₂ (by simp); rcases hb with ⟨_, _, hgx, hgy⟩
        exact c.no_good_edge_UR hwuU hz2R ⟨by omega, by omega⟩
      · rw [hy_eq] at hb; have hry := hr_lt a (by simp); rcases hb with ⟨_, _, hgx, hgy⟩
        exact c.no_good_edge_UR hwuU haR ⟨by omega, by omega⟩
      · rw [hy_eq] at hb; exact hb.2.1 hμ_wu
    · simp [h1]
    · simp [h2]
    · simp [h3]
  exact ⟨μ, i, j, hμ_u, hμ_a, hμ_wu, hμ_b, hμ_z1, hμ_z2,
    hno_U i j hi5 hj5 hblk, hno_U j i hj5 hi5 hblk.symm, hblk⟩

lemma hI5 {z₁ z₂ : Fin n} (hh : c.hasU z₁) : ¬ c.crossAdj z₁ z₂ := by
  rcases hh with ⟨s, hsU, hzs_le⟩
  rintro ⟨hz₁, hz₂, hne1, hne2, hr12, hr21⟩
  obtain ⟨hm4, hmA⟩ := c.hI4 hz₁ hsU hzs_le
  have hI3_m := (c.hI3 hsU hmA (c.w_mem_rem hsU)).1
  rw [c.μ₁.prop z₁, hm4] at hI3_m
  have hrk1 : c.p.partnerRank (c.μ₁.val z₁) z₁ = 1 := by
    have := c.p.partnerRank_pos (c.μ₁.val z₁) z₁; omega
  obtain ⟨hReq, h_a, h_b, h_c, h_d, h_e⟩ := c.R_perm_eq hz₁ hz₂ hne1 hne2
  obtain ⟨μ, i, j, hμ_u, hμ_a, hμ_wu, hμ_b, hμ_z1, hμ_z2, hi3, hj3, hblk⟩ :=
    c.three_swap_red_block hsU hReq hne1.symm h_a h_b h_c h_d h_e hr12 (Finset.mem_filter.mp hmA).2
  have hnot_z2 : ∀ y, ¬ IsKBlockingPair ⊤ c.p.partnerRank 3 μ z₂ y :=
    c.p.not_isKBlockingPair_of_le μ (hμ_z2 ▸ hr21)
  have kill_m1 : ∀ y, ¬ IsKBlockingPair ⊤ c.p.partnerRank 3 μ (c.μ₁.val z₁) y := by
    intro y hb
    have hg := hb.2.2.1
    rw [hμ_a, hm4] at hg
    have hy1 : c.p.partnerRank (c.μ₁.val z₁) y = 1 := by
      have := c.p.partnerRank_pos (c.μ₁.val z₁) y; omega
    have hy_eq : y = z₁ := c.p.partnerRank_injective (c.μ₁.val z₁) (hy1.trans hrk1.symm)
    rw [hy_eq] at hb
    exact c.p.not_isKBlockingPair_of_le μ (hμ_z1 ▸ hr12) (c.μ₁.val z₁) hb.symm
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hblk.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi3 hj3
  rcases hi3 with hi_eq | hi_eq | hi_eq
  · rw [hi_eq] at hblk; exact hnot_z2 j hblk
  · rw [hi_eq] at hblk; exact kill_m1 j hblk
  · rcases hj3 with hj_eq | hj_eq | hj_eq
    · rw [hi_eq, hj_eq] at hblk; exact hnot_z2 (c.μ₁.val z₂) hblk.symm
    · rw [hi_eq, hj_eq] at hblk; exact kill_m1 (c.μ₁.val z₂) hblk.symm
    · exact hij (hi_eq.trans hj_eq.symm)

lemma hMove4A {z₁ z₂ u : Fin n} (hu : u ∈ c.U) (hcr : c.crossAdj z₁ z₂)
    (hmA : c.μ₁.val z₁ ∈ c.A u) :
    c.p.partnerRank (c.μ₁.val z₁) (c.μ₁.val z₂) + 3 ≤ c.p.partnerRank (c.μ₁.val z₁) u := by
  rcases hcr with ⟨hz₁, hz₂, hne1, hne2, hr12, hr21⟩
  obtain ⟨hReq, h_a, h_b, h_c, h_d, h_e⟩ := c.R_perm_eq hz₁ hz₂ hne1 hne2
  obtain ⟨μ, i, j, hμ_u, hμ_a, hμ_wu, hμ_b, hμ_z1, hμ_z2, hi3, hj3, hblk⟩ :=
    c.three_swap_red_block hu hReq hne1.symm h_a h_b h_c h_d h_e hr12 (Finset.mem_filter.mp hmA).2
  have hnot_z2 : ∀ y, ¬ IsKBlockingPair ⊤ c.p.partnerRank 3 μ z₂ y :=
    c.p.not_isKBlockingPair_of_le μ (hμ_z2 ▸ hr21)
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hblk.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi3 hj3
  rcases hi3 with hi_eq | hi_eq | hi_eq
  · rw [hi_eq] at hblk; exact (hnot_z2 j hblk).elim
  · rcases hj3 with hj_eq | hj_eq | hj_eq
    · rw [hi_eq, hj_eq] at hblk; exact (hnot_z2 (c.μ₁.val z₁) hblk.symm).elim
    · exact (hij (hi_eq.trans hj_eq.symm)).elim
    · rw [hi_eq, hj_eq] at hblk; have hg := hblk.2.2.1; rwa [hμ_a] at hg
  · rcases hj3 with hj_eq | hj_eq | hj_eq
    · rw [hi_eq, hj_eq] at hblk; exact (hnot_z2 (c.μ₁.val z₂) hblk.symm).elim
    · rw [hi_eq, hj_eq] at hblk; have hg := hblk.2.2.2; rwa [hμ_a] at hg
    · exact (hij (hi_eq.trans hj_eq.symm)).elim

lemma hMove4B {z₁ z₂ u : Fin n} (hu : u ∈ c.U) (hz₁ : z₁ ∈ c.R) (hz₂ : z₂ ∈ c.R)
    (hne1 : z₂ ≠ z₁) (hne2 : z₂ ≠ c.μ₁.val z₁)
    (hr12 : c.p.partnerRank z₁ z₂ ≤ 3) (hmA : c.μ₁.val z₁ ∈ c.A u)
    (hwu_le : c.p.partnerRank (c.μ₁.val z₂) (c.w u) ≤ 3) :
    c.crossAdj z₂ (c.μ₁.val z₁) := by
  obtain ⟨hReq, h_a, h_b, h_c, h_d, h_e⟩ := c.R_perm_eq hz₁ hz₂ hne1 hne2
  obtain ⟨μ, i, j, hμ_u, hμ_a, hμ_wu, hμ_b, hμ_z1, hμ_z2, hi3, hj3, hblk⟩ :=
    c.three_swap_red_block hu hReq hne1.symm h_a h_b h_c h_d h_e hr12 (Finset.mem_filter.mp hmA).2
  have hnot_b : ∀ y, ¬ IsKBlockingPair ⊤ c.p.partnerRank 3 μ (c.μ₁.val z₂) y :=
    c.p.not_isKBlockingPair_of_le μ (hμ_b ▸ hwu_le)
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hblk.1
  have hrz2_lt := c.partnerRank_lt_seven_of_ne (hμ_z2 ▸ hne1.symm)
  have hra_lt := c.partnerRank_lt_seven_of_ne (hμ_a ▸ c.ne_of_U_R hu (c.closed_R hz₁))
  have hblk_z2a : IsKBlockingPair ⊤ c.p.partnerRank 3 μ z₂ (c.μ₁.val z₁) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi3 hj3
    rcases hi3 with hi_eq | hi_eq | hi_eq
    · rcases hj3 with hj_eq | hj_eq | hj_eq
      · exact (hij (hi_eq.trans hj_eq.symm)).elim
      · rwa [hi_eq, hj_eq] at hblk
      · rw [hi_eq, hj_eq] at hblk; exact (hnot_b z₂ hblk.symm).elim
    · rcases hj3 with hj_eq | hj_eq | hj_eq
      · rw [hi_eq, hj_eq] at hblk; exact hblk.symm
      · exact (hij (hi_eq.trans hj_eq.symm)).elim
      · rw [hi_eq, hj_eq] at hblk; exact (hnot_b (c.μ₁.val z₁) hblk.symm).elim
    · rw [hi_eq] at hblk; exact (hnot_b j hblk).elim
  rcases hblk_z2a with ⟨_, _, hg1, hg2⟩
  refine ⟨hz₂, c.closed_R hz₁, h_c.symm, ?_, by omega, by omega⟩
  intro heq
  have := congrArg c.μ₁.val heq
  rw [c.μ₁.prop z₂, c.μ₁.prop z₁] at this
  exact hne1.symm this

/-! ### Step 5: Elimination of `¬ hasU` and Final Contradiction on `|R| = 4, |U| = 3` -/

lemma all_R_le3_of_not_hasU {z w' : Fin n} (hzR : z ∈ c.R) (hw'R : w' ∈ c.R)
    (hw'z : w' ≠ z) (hnh : ¬ c.hasU z) : c.p.partnerRank z w' ≤ 3 := by
  by_contra hgt3
  have hU3 := c.card_R_eq_four_and_U_eq_three.2
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (show 0 < c.U.card by omega)
  obtain ⟨hU_eq, hu20, hu21, hu01, _⟩ := c.U_eq_triple hu₀
  have hu₁ : c.w u₀ ∈ c.U := (c.move1a hu₀).1
  have hu₂ : c.winv u₀ ∈ c.U := c.winv_mem hu₀
  let Bad : Finset (Fin n) := {z, w', c.winv u₀, u₀, c.w u₀}
  have hBad5 : Bad.card = 5 := by
    have m1 : z ∉ ({w', c.winv u₀, u₀, c.w u₀} : Finset (Fin n)) := by
      simp [hw'z.symm, (c.ne_of_U_R hu₂ hzR).symm, (c.ne_of_U_R hu₀ hzR).symm, (c.ne_of_U_R hu₁ hzR).symm]
    have m2 : w' ∉ ({c.winv u₀, u₀, c.w u₀} : Finset (Fin n)) := by
      simp [(c.ne_of_U_R hu₂ hw'R).symm, (c.ne_of_U_R hu₀ hw'R).symm, (c.ne_of_U_R hu₁ hw'R).symm]
    have m3 : c.winv u₀ ∉ ({u₀, c.w u₀} : Finset (Fin n)) := by simp [hu20, hu21]
    have m4 : u₀ ∉ ({c.w u₀} : Finset (Fin n)) := by simp [hu01]
    dsimp [Bad]
    rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2,
      Finset.card_insert_of_notMem m3, Finset.card_insert_of_notMem m4, Finset.card_singleton]
  let T3 := Finset.univ.filter (fun v : Fin n ↦ c.p.partnerRank z v ≤ 3)
  have hT3_card : T3.card = 3 := c.p.card_partnerRank_le z (by have := c.hn; omega)
  have hdisj_TB : Disjoint T3 Bad := by
    rw [Finset.disjoint_right]
    intro v hvB hvT
    have hle := (Finset.mem_filter.mp hvT).2
    simp only [Bad, Finset.mem_insert, Finset.mem_singleton] at hvB
    have hn7 := c.hn
    rcases hvB with hv_eq | hv_eq | hv_eq | hv_eq | hv_eq <;> rw [hv_eq] at hle
    · rw [c.p.partnerRank_self] at hle; omega
    · omega
    · exact hnh ⟨c.winv u₀, hu₂, hle⟩
    · exact hnh ⟨u₀, hu₀, hle⟩
    · exact hnh ⟨c.w u₀, hu₁, hle⟩
  have hle7 : (T3 ∪ Bad).card ≤ 7 := by
    have h1 := Finset.card_le_univ (T3 ∪ Bad)
    rw [Fintype.card_fin] at h1
    have := c.hn
    omega
  rw [Finset.card_union_of_disjoint hdisj_TB, hT3_card, hBad5] at hle7
  omega

lemma not_two_bad_R_of_hasU {z w₁ w₂ : Fin n} (hzR : z ∈ c.R) (hh : c.hasU z)
    (hw₁R : w₁ ∈ c.R) (hw₂R : w₂ ∈ c.R) (hw1z : w₁ ≠ z) (hw2z : w₂ ≠ z) (hw12 : w₁ ≠ w₂)
    (hr1 : 4 ≤ c.p.partnerRank z w₁) (hr2 : 4 ≤ c.p.partnerRank z w₂) : False := by
  rcases hh with ⟨s, hsU, hzs_le⟩
  obtain ⟨_, hsu_s, hsu_ws, hs_ws, _⟩ := c.U_eq_triple hsU
  have hsuU := c.winv_mem hsU
  have hwsU := (c.move1a hsU).1
  have h_other_U : ∀ v ∈ c.U, v ≠ s → 4 ≤ c.p.partnerRank z v := by
    intro v hvU hvs
    by_contra hlt4
    have h1 := (c.hI4 hzR hsU hzs_le).1
    have h2 := (c.hI4 hzR hvU (by omega)).1
    exact hvs (c.p.partnerRank_injective (c.μ₁.val z) (h2.trans h1.symm))
  let Bad : Finset (Fin n) := {z, w₁, w₂, c.winv s, c.w s}
  have hBad5 : Bad.card = 5 := by
    have m1 : z ∉ ({w₁, w₂, c.winv s, c.w s} : Finset (Fin n)) := by
      simp [hw1z.symm, hw2z.symm, (c.ne_of_U_R hsuU hzR).symm, (c.ne_of_U_R hwsU hzR).symm]
    have m2 : w₁ ∉ ({w₂, c.winv s, c.w s} : Finset (Fin n)) := by
      simp [hw12, (c.ne_of_U_R hsuU hw₁R).symm, (c.ne_of_U_R hwsU hw₁R).symm]
    have m3 : w₂ ∉ ({c.winv s, c.w s} : Finset (Fin n)) := by
      simp [(c.ne_of_U_R hsuU hw₂R).symm, (c.ne_of_U_R hwsU hw₂R).symm]
    have m4 : c.winv s ∉ ({c.w s} : Finset (Fin n)) := by simp [hsu_ws]
    dsimp [Bad]
    rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2,
      Finset.card_insert_of_notMem m3, Finset.card_insert_of_notMem m4, Finset.card_singleton]
  let T3 := Finset.univ.filter (fun v : Fin n ↦ c.p.partnerRank z v ≤ 3)
  have hT3_card : T3.card = 3 := c.p.card_partnerRank_le z (by have := c.hn; omega)
  have hdisj_TB : Disjoint T3 Bad := by
    rw [Finset.disjoint_right]
    intro v hvB hvT
    have hle := (Finset.mem_filter.mp hvT).2
    have hn7 := c.hn
    simp only [Bad, Finset.mem_insert, Finset.mem_singleton] at hvB
    rcases hvB with hv_eq | hv_eq | hv_eq | hv_eq | hv_eq <;> rw [hv_eq] at hle
    · rw [c.p.partnerRank_self] at hle; omega
    · omega
    · omega
    · have := h_other_U (c.winv s) hsuU hsu_s; omega
    · have := h_other_U (c.w s) hwsU hs_ws.symm; omega
  have hle7 : (T3 ∪ Bad).card ≤ 7 := by
    have h1 := Finset.card_le_univ (T3 ∪ Bad)
    rw [Fintype.card_fin] at h1
    have := c.hn
    omega
  rw [Finset.card_union_of_disjoint hdisj_TB, hT3_card, hBad5] at hle7
  omega

lemma all_hasU : ∀ z ∈ c.R, c.hasU z := by
  have ⟨hR4, hU3⟩ := c.card_R_eq_four_and_U_eq_three
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (show 0 < c.U.card by omega)
  obtain ⟨hU_eq, hu20, hu21, hu01, _⟩ := c.U_eq_triple hu₀
  have hu₁ : c.w u₀ ∈ c.U := (c.move1a hu₀).1
  have hu₂ : c.winv u₀ ∈ c.U := c.winv_mem hu₀
  by_cases h_none : ∀ z ∈ c.R, ¬ c.hasU z
  · exfalso
    have hat_most_one : ∀ y ∈ c.R, ∀ ua ∈ c.U, ∀ ub ∈ c.U, y ∈ c.A ua → y ∈ c.A ub → ua = ub := by
      intro y hyR ua hua ub hub hya hyb
      set x := c.μ₁.val y
      have hxR : x ∈ c.R := c.closed_R hyR
      have hxy' : x ≠ y := fun h ↦ (c.mem_R_iff.mp hyR) h
      obtain ⟨w₁, hw₁_er⟩ := Finset.card_pos.mp (show 0 < ((c.R.erase x).erase y).card by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy'.symm, hyR⟩),
          Finset.card_erase_of_mem hxR]; omega)
      have hw₁_ne_y : w₁ ≠ y := Finset.ne_of_mem_erase hw₁_er
      have hw₁_ne_x : w₁ ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw₁_er)
      have hw₁R : w₁ ∈ c.R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw₁_er)
      set w₂ := c.μ₁.val w₁
      have hw₂R : w₂ ∈ c.R := c.closed_R hw₁R
      have hw₁w₂ : w₁ ≠ w₂ := fun h ↦ (c.mem_R_iff.mp hw₁R) h.symm
      have hw₂_ne_y : w₂ ≠ y := by
        have h := c.μ₁.val.injective.ne hw₁_ne_x
        rwa [c.μ₁.prop y] at h
      have hw₂_ne_x : w₂ ≠ x := by
        intro h; have := congrArg c.μ₁.val h; rw [c.μ₁.prop w₁, c.μ₁.prop y] at this; exact hw₁_ne_y this
      have hcr1 : c.crossAdj x w₁ := ⟨hxR, hw₁R, hw₁_ne_x, by rw [c.μ₁.prop y]; exact hw₁_ne_y,
        c.all_R_le3_of_not_hasU hxR hw₁R hw₁_ne_x (h_none x hxR),
        c.all_R_le3_of_not_hasU hw₁R hxR hw₁_ne_x.symm (h_none w₁ hw₁R)⟩
      have hcr2 : c.crossAdj x w₂ := ⟨hxR, hw₂R, hw₂_ne_x, by rw [c.μ₁.prop y]; exact hw₂_ne_y,
        c.all_R_le3_of_not_hasU hxR hw₂R hw₂_ne_x (h_none x hxR),
        c.all_R_le3_of_not_hasU hw₂R hxR hw₂_ne_x.symm (h_none w₂ hw₂R)⟩
      have hrk6 : ∀ u ∈ c.U, y ∈ c.A u → c.p.partnerRank y u = 6 := by
        intro u hu hyu
        have b1 := (c.hI3 hu hyu (c.w_mem_rem hu)).1
        have b2 := c.hMove4A hu hcr1 (by rwa [c.μ₁.prop y])
        have b3 := c.hMove4A hu hcr2 (by rwa [c.μ₁.prop y])
        rw [c.μ₁.prop y] at b2 b3
        rw [c.μ₁.prop w₁] at b3
        change c.p.partnerRank y x + 3 ≤ c.p.partnerRank y u at b1
        change c.p.partnerRank y w₂ + 3 ≤ c.p.partnerRank y u at b2
        have hlt7 := c.partnerRank_lt_seven_of_ne (c.ne_of_U_R hu hyR)
        have inj1 := (c.p.partnerRank_injective y).ne hw₂_ne_x.symm
        have inj2 := (c.p.partnerRank_injective y).ne hw₁_ne_x.symm
        have inj3 := (c.p.partnerRank_injective y).ne hw₁w₂.symm
        have p1 := c.p.partnerRank_pos y x
        have p2 := c.p.partnerRank_pos y w₂
        have p3 := c.p.partnerRank_pos y w₁
        omega
      exact c.p.partnerRank_injective y ((hrk6 ua hua hya).trans (hrk6 ub hub hyb).symm)
    have hd20 : Disjoint (c.A (c.winv u₀)) (c.A u₀) := Finset.disjoint_left.mpr (fun y h1 h2 ↦
      hu20 (hat_most_one y (Finset.mem_filter.mp h1).1 _ hu₂ _ hu₀ h1 h2))
    have hd21 : Disjoint (c.A (c.winv u₀)) (c.A (c.w u₀)) := Finset.disjoint_left.mpr (fun y h1 h2 ↦
      hu21 (hat_most_one y (Finset.mem_filter.mp h1).1 _ hu₂ _ hu₁ h1 h2))
    have hd01 : Disjoint (c.A u₀) (c.A (c.w u₀)) := Finset.disjoint_left.mpr (fun y h1 h2 ↦
      hu01 (hat_most_one y (Finset.mem_filter.mp h1).1 _ hu₀ _ hu₁ h1 h2))
    have hsubR : c.A (c.winv u₀) ∪ c.A u₀ ∪ c.A (c.w u₀) ⊆ c.R := by
      intro y hy
      rcases Finset.mem_union.mp hy with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      · exact (Finset.mem_filter.mp h3).1
    have hd_u : Disjoint (c.A (c.winv u₀) ∪ c.A u₀) (c.A (c.w u₀)) :=
      Finset.disjoint_union_left.mpr ⟨hd21, hd01⟩
    have hle4 := Finset.card_le_card hsubR
    rw [Finset.card_union_of_disjoint hd_u, Finset.card_union_of_disjoint hd20,
      c.card_A hu₂, c.card_A hu₀, c.card_A hu₁, hR4] at hle4
    omega
  · push Not at h_none
    obtain ⟨z_has, hz_hasR, hzh⟩ := h_none
    intro z_bad hz_badR
    by_contra hz_nh
    have no_zero_pair : ∀ {p₁ q₁ w_h : Fin n}, p₁ ∈ c.R → q₁ = c.μ₁.val p₁ →
        w_h ∈ c.R → w_h ≠ p₁ → w_h ≠ q₁ → ¬ c.hasU p₁ → ¬ c.hasU q₁ → c.hasU w_h → False := by
      intro p₁ q₁ w_h hp₁ hq₁eq hwh h1 h2 hnp hnq hwh_u
      have hq₁R : q₁ ∈ c.R := hq₁eq ▸ c.closed_R hp₁
      have hpq : p₁ ≠ q₁ := fun h ↦ (c.mem_R_iff.mp hp₁) (h.trans hq₁eq).symm
      have hr_pw := c.all_R_le3_of_not_hasU hp₁ hwh h1 hnp
      have hr_qw := c.all_R_le3_of_not_hasU hq₁R hwh h2 hnq
      have hnm_p : p₁ ≠ c.μ₁.val w_h := fun h ↦ h2 (by
        have := congrArg c.μ₁.val h; rw [c.μ₁.prop w_h, ← hq₁eq] at this; exact this.symm)
      have hnm_q : q₁ ≠ c.μ₁.val w_h := fun h ↦ h1 (by
        have := congrArg c.μ₁.val h; rw [hq₁eq, c.μ₁.prop p₁, c.μ₁.prop w_h] at this; exact this.symm)
      have hge_p : 4 ≤ c.p.partnerRank w_h p₁ := by
        by_contra hlt4; exact c.hI5 hwh_u ⟨hwh, hp₁, h1.symm, hnm_p, by omega, hr_pw⟩
      have hge_q : 4 ≤ c.p.partnerRank w_h q₁ := by
        by_contra hlt4; exact c.hI5 hwh_u ⟨hwh, hq₁R, h2.symm, hnm_q, by omega, hr_qw⟩
      exact c.not_two_bad_R_of_hasU hwh hwh_u hp₁ hq₁R h1.symm h2.symm hpq hge_p hge_q
    set p₁ := z_bad
    set q₁ := c.μ₁.val p₁
    have hq₁R : q₁ ∈ c.R := c.closed_R hz_badR
    have hpq₁ : p₁ ≠ q₁ := fun h ↦ (c.mem_R_iff.mp hz_badR) h.symm
    obtain ⟨p₂, hp₂_er⟩ := Finset.card_pos.mp (show 0 < ((c.R.erase p₁).erase q₁).card by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq₁.symm, hq₁R⟩),
        Finset.card_erase_of_mem hz_badR]; omega)
    have hp₂_ne_q₁ : p₂ ≠ q₁ := Finset.ne_of_mem_erase hp₂_er
    have hp₂_ne_p₁ : p₂ ≠ p₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp₂_er)
    have hp₂R : p₂ ∈ c.R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₂_er)
    obtain ⟨hR_pq, _, hq₂_ne_p₁_s, _, hpq₂, hq₂_ne_q₁_s⟩ :=
      c.R_perm_eq hz_badR hp₂R hp₂_ne_p₁ hp₂_ne_q₁
    set q₂ := c.μ₁.val p₂
    have hq₂R : q₂ ∈ c.R := c.closed_R hp₂R
    have hq₂_ne_p₁ : q₂ ≠ p₁ := hq₂_ne_p₁_s.symm
    have hq₂_ne_q₁ : q₂ ≠ q₁ := hq₂_ne_q₁_s.symm
    have hq₁_has : c.hasU q₁ := by
      by_contra hnq₁
      have hz_in : z_has ∈ ({p₁, p₂, q₁, q₂} : Finset (Fin n)) := hR_pq ▸ hz_hasR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases hz_in with rfl | rfl | rfl | rfl
      · exact hz_nh hzh
      · exact no_zero_pair hz_badR rfl hp₂R hp₂_ne_p₁ hp₂_ne_q₁ hz_nh hnq₁ hzh
      · exact hnq₁ hzh
      · exact no_zero_pair hz_badR rfl hq₂R hq₂_ne_p₁ hq₂_ne_q₁ hz_nh hnq₁ hzh
    have hp2q2_has : c.hasU p₂ ∨ c.hasU q₂ := by
      by_contra hnone2
      push Not at hnone2
      exact no_zero_pair hp₂R rfl hq₁R hp₂_ne_q₁.symm hq₂_ne_q₁.symm hnone2.1 hnone2.2 hq₁_has
    by_cases hp₂_has : c.hasU p₂ <;> by_cases hq₂_has : c.hasU q₂
    · have hp2_p1 : 4 ≤ c.p.partnerRank p₂ p₁ := by
        by_contra hlt4
        exact c.hI5 hp₂_has ⟨hp₂R, hz_badR, hp₂_ne_p₁.symm, hq₂_ne_p₁.symm,
          by omega, c.all_R_le3_of_not_hasU hz_badR hp₂R hp₂_ne_p₁ hz_nh⟩
      have hq2_p1 : 4 ≤ c.p.partnerRank q₂ p₁ := by
        by_contra hlt4
        exact c.hI5 hq₂_has ⟨hq₂R, hz_badR, hq₂_ne_p₁.symm, by rw [c.μ₁.prop p₂]; exact hp₂_ne_p₁.symm,
          by omega, c.all_R_le3_of_not_hasU hz_badR hq₂R hq₂_ne_p₁ hz_nh⟩
      have hp2_q1 : c.p.partnerRank p₂ q₁ ≤ 3 := by
        by_contra hgt3
        exact c.not_two_bad_R_of_hasU hp₂R hp₂_has hz_badR hq₁R hp₂_ne_p₁.symm hp₂_ne_q₁.symm hpq₁ hp2_p1 (by omega)
      have hq2_q1 : c.p.partnerRank q₂ q₁ ≤ 3 := by
        by_contra hgt3
        exact c.not_two_bad_R_of_hasU hq₂R hq₂_has hz_badR hq₁R hq₂_ne_p₁.symm hq₂_ne_q₁.symm hpq₁ hq2_p1 (by omega)
      have hq1_p2 : 4 ≤ c.p.partnerRank q₁ p₂ := by
        by_contra hlt4
        exact c.hI5 hq₁_has ⟨hq₁R, hp₂R, hp₂_ne_q₁, by rw [c.μ₁.prop p₁]; exact hp₂_ne_p₁, by omega, hp2_q1⟩
      have hq1_q2 : 4 ≤ c.p.partnerRank q₁ q₂ := by
        by_contra hlt4
        exact c.hI5 hq₁_has ⟨hq₁R, hq₂R, hq₂_ne_q₁, by rw [c.μ₁.prop p₁]; exact hq₂_ne_p₁, by omega, hq2_q1⟩
      exact c.not_two_bad_R_of_hasU hq₁R hq₁_has hp₂R hq₂R hp₂_ne_q₁ hq₂_ne_q₁ hpq₂ hq1_p2 hq1_q2
    · have hp2_p1 : 4 ≤ c.p.partnerRank p₂ p₁ := by
        by_contra hlt4
        exact c.hI5 hp₂_has ⟨hp₂R, hz_badR, hp₂_ne_p₁.symm, hq₂_ne_p₁.symm,
          by omega, c.all_R_le3_of_not_hasU hz_badR hp₂R hp₂_ne_p₁ hz_nh⟩
      have hq1_q2 : 4 ≤ c.p.partnerRank q₁ q₂ := by
        by_contra hlt4
        exact c.hI5 hq₁_has ⟨hq₁R, hq₂R, hq₂_ne_q₁, by rw [c.μ₁.prop p₁]; exact hq₂_ne_p₁,
          by omega, c.all_R_le3_of_not_hasU hq₂R hq₁R hq₂_ne_q₁.symm hq₂_has⟩
      have hp2_q1 : c.p.partnerRank p₂ q₁ ≤ 3 := by
        by_contra hgt3
        exact c.not_two_bad_R_of_hasU hp₂R hp₂_has hz_badR hq₁R hp₂_ne_p₁.symm hp₂_ne_q₁.symm hpq₁ hp2_p1 (by omega)
      have hq1_p2 : c.p.partnerRank q₁ p₂ ≤ 3 := by
        by_contra hgt3
        exact c.not_two_bad_R_of_hasU hq₁R hq₁_has hq₂R hp₂R hq₂_ne_q₁ hp₂_ne_q₁ hpq₂.symm hq1_q2 (by omega)
      exact c.hI5 hq₁_has ⟨hq₁R, hp₂R, hp₂_ne_q₁, by rw [c.μ₁.prop p₁]; exact hp₂_ne_p₁, hq1_p2, hp2_q1⟩
    · have hq2_p1 : 4 ≤ c.p.partnerRank q₂ p₁ := by
        by_contra hlt4
        exact c.hI5 hq₂_has ⟨hq₂R, hz_badR, hq₂_ne_p₁.symm, by rw [c.μ₁.prop p₂]; exact hp₂_ne_p₁.symm,
          by omega, c.all_R_le3_of_not_hasU hz_badR hq₂R hq₂_ne_p₁ hz_nh⟩
      have hq1_p2 : 4 ≤ c.p.partnerRank q₁ p₂ := by
        by_contra hlt4
        exact c.hI5 hq₁_has ⟨hq₁R, hp₂R, hp₂_ne_q₁, by rw [c.μ₁.prop p₁]; exact hp₂_ne_p₁,
          by omega, c.all_R_le3_of_not_hasU hp₂R hq₁R hp₂_ne_q₁.symm hp₂_has⟩
      have hq2_q1 : c.p.partnerRank q₂ q₁ ≤ 3 := by
        by_contra hgt3
        exact c.not_two_bad_R_of_hasU hq₂R hq₂_has hz_badR hq₁R hq₂_ne_p₁.symm hq₂_ne_q₁.symm hpq₁ hq2_p1 (by omega)
      have hq1_q2 : c.p.partnerRank q₁ q₂ ≤ 3 := by
        by_contra hgt3
        exact c.not_two_bad_R_of_hasU hq₁R hq₁_has hp₂R hq₂R hp₂_ne_q₁ hq₂_ne_q₁ hpq₂ hq1_p2 (by omega)
      exact c.hI5 hq₁_has ⟨hq₁R, hq₂R, hq₂_ne_q₁, by rw [c.μ₁.prop p₁]; exact hq₂_ne_p₁, hq1_q2, hq2_q1⟩
    · exact hp2q2_has.elim hp₂_has hq₂_has

lemma contradiction (c : SevenCounterexampleCtx n) : False := by
  have ⟨hR4, hU3⟩ := c.card_R_eq_four_and_U_eq_three
  have hno_cross : ∀ z₁ z₂ : Fin n, z₁ ∈ c.R → ¬ c.crossAdj z₁ z₂ :=
    fun z₁ _ hz₁ ↦ c.hI5 (c.all_hasU z₁ hz₁)
  have hqz_eq : ∀ z ∈ c.R, c.w (c.μ₁.val z) ∈ c.U ∧ c.p.partnerRank z (c.w (c.μ₁.val z)) ≤ 3 ∧
      c.μ₁.val z ∈ c.A (c.w (c.μ₁.val z)) := by
    intro z hzR
    obtain ⟨s, hsU, hle⟩ := c.all_hasU z hzR
    obtain ⟨h4, hA⟩ := c.hI4 hzR hsU hle
    have hs_eq : s = c.w (c.μ₁.val z) := (c.eq_w_iff (c.μ₁.val z) s).mp h4
    subst hs_eq
    exact ⟨hsU, hle, hA⟩
  have hA_subset_two : ∀ y ∈ c.R, ∀ u ∈ c.U, y ∈ c.A u → u = c.w y ∨ u = c.w (c.w y) := by
    intro y hyR u hu hyu
    set x := c.μ₁.val y
    have hxR : x ∈ c.R := c.closed_R hyR
    obtain ⟨hsU, hxs_le, _⟩ := hqz_eq x hxR
    rw [c.μ₁.prop y] at hsU hxs_le
    have hge4 : 4 ≤ c.p.partnerRank x (c.w u) := by
      have hb := (c.hI3 hu hyu (c.w_mem_rem hu)).2
      change c.p.partnerRank x y + 3 ≤ c.p.partnerRank x (c.w u) at hb
      have hp := c.p.partnerRank_pos x y
      omega
    have hwu_ne : c.w u ≠ c.w y := fun heq ↦ by rw [heq] at hge4; omega
    have hu_ne_winv : u ≠ c.winv (c.w y) := fun heq ↦ hwu_ne (by rw [heq, c.w_winv hsU])
    obtain ⟨hU_tri, _, _, _, _⟩ := c.U_eq_triple hsU
    rw [hU_tri, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
    exact hu.resolve_left hu_ne_winv
  have hex_nonmate_out : ∀ z₁ ∈ c.R, ∃ z₂ ∈ c.R, z₂ ≠ z₁ ∧ z₂ ≠ c.μ₁.val z₁ ∧
      c.p.partnerRank z₁ z₂ ≤ 3 := by
    intro z₁ hz₁R
    have hm1R : c.μ₁.val z₁ ∈ c.R := c.closed_R hz₁R
    have hzm : z₁ ≠ c.μ₁.val z₁ := fun h ↦ (c.mem_R_iff.mp hz₁R) h.symm
    obtain ⟨w_a, hwa_er⟩ := Finset.card_pos.mp (show 0 < ((c.R.erase z₁).erase (c.μ₁.val z₁)).card by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzm.symm, hm1R⟩),
        Finset.card_erase_of_mem hz₁R]; omega)
    have hwa_nm : w_a ≠ c.μ₁.val z₁ := Finset.ne_of_mem_erase hwa_er
    have hwa_nz : w_a ≠ z₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hwa_er)
    have hwaR : w_a ∈ c.R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwa_er)
    obtain ⟨_, _, hwb_nz_s, _, hwab, hwb_nm_s⟩ := c.R_perm_eq hz₁R hwaR hwa_nz hwa_nm
    set w_b := c.μ₁.val w_a
    have hwbR : w_b ∈ c.R := c.closed_R hwaR
    by_cases ha_le : c.p.partnerRank z₁ w_a ≤ 3
    · exact ⟨w_a, hwaR, hwa_nz, hwa_nm, ha_le⟩
    · by_cases hb_le : c.p.partnerRank z₁ w_b ≤ 3
      · exact ⟨w_b, hwbR, hwb_nz_s.symm, hwb_nm_s.symm, hb_le⟩
      · exact (c.not_two_bad_R_of_hasU hz₁R (c.all_hasU z₁ hz₁R) hwaR hwbR hwa_nz hwb_nz_s.symm
          hwab (by omega) (by omega)).elim
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (show 0 < c.U.card by omega)
  obtain ⟨_, hu20, hu21, hu01, _⟩ := c.U_eq_triple hu₀
  have hu₁ : c.w u₀ ∈ c.U := (c.move1a hu₀).1
  have hu₂ : c.winv u₀ ∈ c.U := c.winv_mem hu₀
  have hex_double_A : ∃ ys ∈ c.R, ys ∈ c.A (c.w ys) ∧ ys ∈ c.A (c.w (c.w ys)) := by
    by_contra h_no_dbl
    push Not at h_no_dbl
    have h_unique_A : ∀ y ∈ c.R, ∀ ua ∈ c.U, ∀ ub ∈ c.U, y ∈ c.A ua → y ∈ c.A ub → ua = ub := by
      intro y hyR ua hua ub hub hya hyb
      have hwy_A : y ∈ c.A (c.w y) := by
        have := (hqz_eq (c.μ₁.val y) (c.closed_R hyR)).2.2
        rwa [c.μ₁.prop y] at this
      have hn_wwy : y ∉ c.A (c.w (c.w y)) := h_no_dbl y hyR hwy_A
      have eq_a : ua = c.w y := (hA_subset_two y hyR ua hua hya).resolve_right (fun h ↦ hn_wwy (h ▸ hya))
      have eq_b : ub = c.w y := (hA_subset_two y hyR ub hub hyb).resolve_right (fun h ↦ hn_wwy (h ▸ hyb))
      exact eq_a.trans eq_b.symm
    have hd20 : Disjoint (c.A (c.winv u₀)) (c.A u₀) := Finset.disjoint_left.mpr (fun y h1 h2 ↦
      hu20 (h_unique_A y (Finset.mem_filter.mp h1).1 _ hu₂ _ hu₀ h1 h2))
    have hd21 : Disjoint (c.A (c.winv u₀)) (c.A (c.w u₀)) := Finset.disjoint_left.mpr (fun y h1 h2 ↦
      hu21 (h_unique_A y (Finset.mem_filter.mp h1).1 _ hu₂ _ hu₁ h1 h2))
    have hd01 : Disjoint (c.A u₀) (c.A (c.w u₀)) := Finset.disjoint_left.mpr (fun y h1 h2 ↦
      hu01 (h_unique_A y (Finset.mem_filter.mp h1).1 _ hu₀ _ hu₁ h1 h2))
    have hsubR : c.A (c.winv u₀) ∪ c.A u₀ ∪ c.A (c.w u₀) ⊆ c.R := by
      intro y hy
      rcases Finset.mem_union.mp hy with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      · exact (Finset.mem_filter.mp h3).1
    have hd_u : Disjoint (c.A (c.winv u₀) ∪ c.A u₀) (c.A (c.w u₀)) :=
      Finset.disjoint_union_left.mpr ⟨hd21, hd01⟩
    have hle := Finset.card_le_card hsubR
    rw [Finset.card_union_of_disjoint hd_u, Finset.card_union_of_disjoint hd20,
      c.card_A hu₂, c.card_A hu₀, c.card_A hu₁, hR4] at hle
    omega
  obtain ⟨ys, hysR, hys_A1, hys_A2⟩ := hex_double_A
  set xs := c.μ₁.val ys
  have hxsR : xs ∈ c.R := c.closed_R hysR
  have hm_xs : c.μ₁.val xs = ys := c.μ₁.prop ys
  set us := c.w ys
  have husU : us ∈ c.U := by have := (hqz_eq xs hxsR).1; rwa [hm_xs] at this
  obtain ⟨hU_us, hsu_us, hsu_wus, _, hww_us⟩ := c.U_eq_triple husU
  have hwusU : c.w us ∈ c.U := (c.move1a husU).1
  have hwinv_usU : c.winv us ∈ c.U := c.winv_mem husU
  obtain ⟨p₂, hp₂R, hp₂_ne_xs, hp₂_ne_ys_raw, hxs_p2_le⟩ := hex_nonmate_out xs hxsR
  have hp₂_ne_ys : p₂ ≠ ys := by rwa [hm_xs] at hp₂_ne_ys_raw
  set q₂ := c.μ₁.val p₂
  have hq₂R : q₂ ∈ c.R := c.closed_R hp₂R
  have hwp2 : c.w p₂ ∈ c.U ∧ c.p.partnerRank q₂ (c.w p₂) ≤ 3 ∧ p₂ ∈ c.A (c.w p₂) := by
    have := hqz_eq q₂ hq₂R; rwa [c.μ₁.prop p₂] at this
  have hwp2_eq_us : c.w p₂ = us := by
    have hmU := hwp2.1
    rw [hU_us, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmU
    rcases hmU with h_winv | h_eq | h_w
    · exfalso
      rw [← hww_us] at h_winv
      have hle' : c.p.partnerRank q₂ (c.w (c.w us)) ≤ 3 := h_winv ▸ hwp2.2.1
      exact hno_cross p₂ _ hp₂R
        (c.hMove4B hwusU hxsR hp₂R hp₂_ne_xs hp₂_ne_ys_raw hxs_p2_le (by rwa [hm_xs]) hle')
    · exact h_eq
    · exfalso
      have hle' : c.p.partnerRank q₂ (c.w us) ≤ 3 := h_w ▸ hwp2.2.1
      exact hno_cross p₂ _ hp₂R
        (c.hMove4B husU hxsR hp₂R hp₂_ne_xs hp₂_ne_ys_raw hxs_p2_le (by rwa [hm_xs]) hle')
  obtain ⟨z₃, hz₃R, hz₃_ne_p₂, hz₃_ne_q₂, hp₂_z3_le⟩ := hex_nonmate_out p₂ hp₂R
  obtain ⟨hR_4, _, _, _, hp2_q2, hys_q2_raw⟩ := c.R_perm_eq hxsR hp₂R hp₂_ne_xs hp₂_ne_ys_raw
  have hz3_eq_ys : z₃ = ys := by
    rw [hR_4, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz₃R
    rcases hz₃R with hz_eq | hz_eq | h_ys | hz_eq
    · exfalso
      rw [hz_eq] at hp₂_z3_le
      exact hno_cross xs p₂ hxsR ⟨hxsR, hp₂R, hp₂_ne_xs, hp₂_ne_ys_raw, hxs_p2_le, hp₂_z3_le⟩
    · exact (hz₃_ne_p₂ hz_eq).elim
    · rwa [hm_xs] at h_ys
    · exact (hz₃_ne_q₂ hz_eq).elim
  have hp₂_ys_le : c.p.partnerRank p₂ ys ≤ 3 := hz3_eq_ys ▸ hp₂_z3_le
  have hxs_us_le : c.p.partnerRank xs us ≤ 3 := by
    have := (hqz_eq xs hxsR).2.1; rwa [hm_xs] at this
  have hq₂_not_winv : q₂ ∉ c.A (c.winv us) := by
    intro hqA
    have hle' : c.p.partnerRank (c.μ₁.val ys) (c.w (c.winv us)) ≤ 3 := by
      rw [c.w_winv husU]; exact hxs_us_le
    have hys_ne_q2 : ys ≠ q₂ := by simpa [hm_xs] using hys_q2_raw
    exact hno_cross ys _ hysR
      (c.hMove4B hwinv_usU hp₂R hysR hp₂_ne_ys.symm hys_ne_q2 hp₂_ys_le hqA hle')
  have hys_not_winv : ys ∉ c.A (c.winv us) := by
    intro hmem
    rcases hA_subset_two ys hysR (c.winv us) hwinv_usU hmem with h1 | h2
    · exact hsu_us h1
    · exact hsu_wus h2
  have hp₂_not_winv : p₂ ∉ c.A (c.winv us) := by
    intro hmem
    rcases hA_subset_two p₂ hp₂R (c.winv us) hwinv_usU hmem with h1 | h2
    · rw [hwp2_eq_us] at h1; exact hsu_us h1
    · rw [hwp2_eq_us] at h2; exact hsu_wus h2
  have hsub_single : c.A (c.winv us) ⊆ {xs} := by
    intro z hz
    have hzR : z ∈ c.R := (Finset.mem_filter.mp hz).1
    rw [hR_4, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzR
    rw [Finset.mem_singleton]
    rcases hzR with hz_eq | hz_eq | h_ys | hz_eq
    · exact hz_eq
    · exact (hp₂_not_winv (hz_eq ▸ hz)).elim
    · rw [hm_xs] at h_ys; exact (hys_not_winv (h_ys ▸ hz)).elim
    · rw [hz_eq] at hz; exact (hq₂_not_winv hz).elim
  have hcard_le1 := Finset.card_le_card hsub_single
  rw [c.card_A hwinv_usU, Finset.card_singleton] at hcard_le1
  omega

end SevenCounterexampleCtx

/-! ### 3. Main Theorem at $N = 7$ -/

lemma exists_threeStable_of_card_seven {n : ℕ} (hn : n = 7) (p : CompleteProfile n) :
    ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank 3 μ := by
  classical
  by_contra hno_all
  let Good3 : Finset (Matching (Fin n)) :=
    Finset.univ.filter (fun μ : Matching (Fin n) ↦
      ∀ x : Fin n, μ.val x ≠ x → p.partnerRank x (μ.val x) ≤ 3)
  have hGood3_ne : Good3.Nonempty :=
    ⟨emptyMatching (Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx ↦ (hx rfl).elim⟩⟩
  obtain ⟨μ₁, hμ₁_mem, hμ₁_max⟩ := Good3.exists_max_image Matching.matchedCard hGood3_ne
  let ctx : SevenCounterexampleCtx n := {
    hn := hn
    p := p
    hno_stable := fun μ hμ ↦ hno_all ⟨μ, hμ⟩
    μ₁ := μ₁
    hμ₁_good := (Finset.mem_filter.mp hμ₁_mem).2
    hμ₁_max := fun μ' hgood' ↦ hμ₁_max μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood'⟩)
  }
  exact ctx.contradiction

/-- **Main Upper-Bound Theorem at $N = 7$**: Every complete strict preference profile on $7$
agents admits a $3$-stable matching. -/
theorem exists_threeStable_seven (p : CompleteProfile 7) :
    ∃ μ : Matching (Fin 7), IsKStable ⊤ p.partnerRank 3 μ :=
  exists_threeStable_of_card_seven rfl p

/-- **Theorem (`stabilityThreshold 7 = 3`)**: The exact universal rank-improvement threshold on
$7$ agents is $3$ (strictly below $\lceil 7/2 \rceil = 4$). -/
theorem stabilityThreshold_seven : stabilityThreshold 7 = 3 := by
  apply Nat.le_antisymm
  · exact stabilityThreshold_le (by decide) exists_threeStable_seven
  · exact stabilityThreshold_ge_odd_of_two_le (k := 2) (by decide)

end Roommates

end
