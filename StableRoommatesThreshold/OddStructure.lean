/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import StableRoommatesThreshold.OddBasic

@[expose] public section

/-!
# Structural Decomposition of `H_k` on General Odd Markets (`2k + 1`, `k ≥ 3`)

Building on the surgical foundations in `OddBasic.lean`, this file establishes for any
hypothetical counterexample `c : OddCounterexampleCtx n k`:
1. **`isolated_of_hasU` (Lemma 2)**: Any `x ∈ R` with a top-`k` choice `s ∈ U` forms an isolated
   `K₂ = {x, μ₁ x}` in `H_k` (`NH x = {μ₁ x}`, `NH (μ₁ x) = {x}`, `partnerRank (μ₁ x) x = 1`,
   `partnerRank (μ₁ x) s = k + 1`, `μ₁ x ∈ A s`), and `dU z ≤ 1` for all `z ∈ R`.
2. **`sum_deficit_eq_zero` (Lemma 3)**: Exact degree-counting identity across `R`:
   `∑ x ∈ R, ((dH x : ℤ) + 2 * (dU x : ℤ) - (U.card : ℤ) - (dNon x : ℤ)) = 0`.
3. **`exposable2_iff_adj_of_R0` (Lemma B0)**: On `R₀ := R \ R₁`, `Exposable2 z y ↔ IsHkEdge z y`
   (and either implies `y ∈ R₀`).
4. **`rank_U_ge_of_adj_R0` & `yStar` (Lemma 8)**: Neighbor-rank lower bounds into `U` on `R₀`.
5. **`clopen_clique_or_biclique_of_R0` (Lemma B)**: Each `S_block a := NH a ∪ NH (μ₁ a)` (`a ∈ R₀`)
   is `μ₁`-invariant, clopen in `H_k`, constant-degree `dH`, and is either a clique `K_{d + 1}` or
   a balanced biclique `K_{d, d}` (with `exposable4_of_biclique`).
-/

namespace Roommates

namespace OddCounterexampleCtx

variable {n k : ℕ} (c : OddCounterexampleCtx n k)

/-! ### 1. Degree & Partition Definitions (`hasU`, `NH`, `dH`, `dU`, `N_non`, `R₁`, `R₀`) -/

/-- `x` ranks at least one agent of `c.U` in `{1, ..., k}`. -/
def hasU (x : Fin n) : Prop := ∃ s ∈ c.U, c.p.partnerRank x s ≤ k

/-- `H_k`-neighborhood of `x` inside `c.R`. -/
noncomputable def NH (x : Fin n) : Finset (Fin n) :=
  by classical exact c.R.filter (fun y ↦ c.IsHkEdge x y)

/-- `H_k`-degree of `x` inside `c.R`. -/
noncomputable def dH (x : Fin n) : ℕ := (c.NH x).card

/-- Number of agents in `c.U` ranked `≤ k` by `x`. -/
def dU (x : Fin n) : ℕ := (c.U.filter (fun s ↦ c.p.partnerRank x s ≤ k)).card

/-- Mutual non-edges of `x` inside `c.R \ {x}` (`k < rk x y` and `k < rk y x`). -/
def N_non (x : Fin n) : Finset (Fin n) :=
  (c.R.erase x).filter (fun y ↦ k < c.p.partnerRank x y ∧ k < c.p.partnerRank y x)

/-- Mutual non-edge count of `x` inside `c.R \ {x}`. -/
def dNon (x : Fin n) : ℕ := (c.N_non x).card

/-- Out-neighbors of `x` in `c.R \ {x, μ₁ x}` with `partnerRank x y ≤ k`. -/
def N_out_star (x : Fin n) : Finset (Fin n) :=
  ((c.R.erase x).erase (c.μ₁.val x)).filter (fun y ↦ c.p.partnerRank x y ≤ k)

/-- `R₁`: `μ₁`-mates where at least one endpoint has `hasU`. -/
noncomputable def R₁ : Finset (Fin n) :=
  by classical exact c.R.filter (fun z ↦ c.hasU z ∨ c.hasU (c.μ₁.val z))

/-- `R₀ := R \ R₁`: `μ₁`-mates where neither endpoint ranks any `s ∈ U` in `{1, ..., k}`. -/
noncomputable def R₀ : Finset (Fin n) := c.R \ c.R₁

lemma mem_NH_iff {x y : Fin n} : y ∈ c.NH x ↔ y ∈ c.R ∧ c.IsHkEdge x y := by
  classical simp [NH]

lemma mate_mem_NH {x : Fin n} (hx : x ∈ c.R) : c.μ₁.val x ∈ c.NH x :=
  c.mem_NH_iff.mpr ⟨c.closed_R hx, c.isHkEdge_mate hx⟩

lemma self_not_mem_NH (x : Fin n) : x ∉ c.NH x := by
  intro h; exact (c.mem_NH_iff.mp h).2.1 rfl

lemma NH_subset_R_erase (x : Fin n) : c.NH x ⊆ c.R.erase x := by
  intro y hy
  rcases c.mem_NH_iff.mp hy with ⟨hyR, hxy⟩
  exact Finset.mem_erase.mpr ⟨hxy.1.symm, hyR⟩

lemma mem_R₁_iff {z : Fin n} : z ∈ c.R₁ ↔ z ∈ c.R ∧ (c.hasU z ∨ c.hasU (c.μ₁.val z)) := by
  classical simp [R₁]

lemma mem_R₀_iff {z : Fin n} : z ∈ c.R₀ ↔ z ∈ c.R ∧ ¬ c.hasU z ∧ ¬ c.hasU (c.μ₁.val z) := by
  rw [R₀, Finset.mem_sdiff, c.mem_R₁_iff]
  tauto

lemma R₀_subset_R : c.R₀ ⊆ c.R := Finset.sdiff_subset

lemma R₁_subset_R : c.R₁ ⊆ c.R := fun _ hz ↦ (c.mem_R₁_iff.mp hz).1

lemma disj_R₀_R₁ : Disjoint c.R₀ c.R₁ := Finset.sdiff_disjoint

lemma union_R₀_R₁ : c.R₀ ∪ c.R₁ = c.R := Finset.sdiff_union_of_subset c.R₁_subset_R

lemma closed_R₁ {z : Fin n} (hz : z ∈ c.R₁) : c.μ₁.val z ∈ c.R₁ := by
  rcases c.mem_R₁_iff.mp hz with ⟨hzR, h⟩
  refine c.mem_R₁_iff.mpr ⟨c.closed_R hzR, ?_⟩
  rw [c.μ₁.prop z]
  exact h.symm

lemma closed_R₀ {z : Fin n} (hz : z ∈ c.R₀) : c.μ₁.val z ∈ c.R₀ := by
  rcases c.mem_R₀_iff.mp hz with ⟨hzR, h1, h2⟩
  refine c.mem_R₀_iff.mpr ⟨c.closed_R hzR, h2, ?_⟩
  rwa [c.μ₁.prop z]

lemma no_hasU_of_mem_R₀ {z u : Fin n} (hz : z ∈ c.R₀) (hu : u ∈ c.U) :
    k < c.p.partnerRank z u := by
  by_contra hle
  exact (c.mem_R₀_iff.mp hz).2.1 ⟨u, hu, by omega⟩

lemma exists_mem_U_ne (w₀ : Fin n) : ∃ u₀ ∈ c.U, u₀ ≠ w₀ := by
  have hge3 := c.card_U_ge_three
  have hcard : 0 < (c.U.erase w₀).card := by
    by_cases hw : w₀ ∈ c.U
    · rw [Finset.card_erase_of_mem hw]; omega
    · rw [Finset.erase_eq_of_notMem hw]; omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hcard
  exact ⟨u₀, Finset.mem_of_mem_erase hu₀, Finset.ne_of_mem_erase hu₀⟩

/-! ### 2. Lemma 2 (`isolated_of_hasU`): Isolated `K₂` Structure of `R₁` -/

/-- **Lemma 2 (`isolated_of_hasU`)**: If `x ∈ R` ranks `s ∈ U` in `{1, ..., k}`, then
`y := μ₁ x` satisfies `partnerRank y s = k + 1` (`s = w y`), `y ∈ A s`, `partnerRank y x = 1`,
and `{x, y}` is an isolated `K₂` in `H_k` (`NH x = {y}` and `NH y = {x}`). -/
lemma isolated_of_hasU {x s : Fin n} (hx : x ∈ c.R) (hs : s ∈ c.U)
    (hxs : c.p.partnerRank x s ≤ k) :
    c.p.partnerRank (c.μ₁.val x) s = k + 1 ∧
    c.μ₁.val x ∈ c.A s ∧
    c.p.partnerRank (c.μ₁.val x) x = 1 ∧
    c.NH x = {c.μ₁.val x} ∧
    c.NH (c.μ₁.val x) = {x} := by
  set y := c.μ₁.val x
  have hy : y ∈ c.R := c.closed_R hx
  have hyx_mate : c.μ₁.val y = x := c.μ₁.prop x
  have hexp_yx : c.Exposable2 y x := (c.exposable2_mate hx).symm
  obtain ⟨hys_k1, hyA⟩ := c.E_hI4 hexp_yx hs hxs
  have hq := c.w_mem_rem hs
  have h1 := (c.E_hI3 hexp_yx hs hyA hq).1
  have hyx_pos := c.p.partnerRank_pos y x
  have hyx_rk1 : c.p.partnerRank y x = 1 := by omega
  have hNH_x : c.NH x = {y} := by
    ext z₂
    simp only [c.mem_NH_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hz₂R, hxz₂⟩
      by_contra hne
      have h_edge : c.IsHkEdge (c.μ₁.val y) z₂ := by rwa [hyx_mate]
      have hexp_ya₂ : c.Exposable2 y (c.μ₁.val z₂) := c.exposable2_mate_step hy hz₂R h_edge
      have ha₂_rk := (c.E_hI3 hexp_ya₂ hs hyA hq).1
      have ha₂_pos := c.p.partnerRank_pos y (c.μ₁.val z₂)
      have ha₂_eq1 : c.p.partnerRank y (c.μ₁.val z₂) = 1 := by omega
      have ha₂_eq_x : c.μ₁.val z₂ = x := c.p.partnerRank_injective y (ha₂_eq1.trans hyx_rk1.symm)
      have := congrArg c.μ₁.val ha₂_eq_x
      rw [c.μ₁.prop z₂] at this
      exact hne this
    · rintro rfl
      exact ⟨hy, c.isHkEdge_mate hx⟩
  have hNH_y : c.NH y = {x} := by
    ext z₂
    simp only [c.mem_NH_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hz₂R, hyz₂⟩
      by_contra hne
      set a₂ := c.μ₁.val z₂
      have hexp_xa₂ : c.Exposable2 x a₂ := c.exposable2_mate_step hx hz₂R hyz₂
      obtain ⟨_, ha₂A⟩ := c.E_hI4 hexp_xa₂.symm hs hxs
      have hexp_a₂z₂ : c.Exposable2 a₂ z₂ := by
        simpa [a₂, c.μ₁.prop z₂] using (c.exposable2_mate hz₂R).symm
      have hr1 := (c.E_hI3 hexp_xa₂.symm hs ha₂A hq).1
      have hr2 := (c.E_hI3 hexp_a₂z₂ hs ha₂A hq).1
      have hp1 := c.p.partnerRank_pos a₂ x
      have hp2 := c.p.partnerRank_pos a₂ z₂
      have heq1 : c.p.partnerRank a₂ x = 1 := by omega
      have heq2 : c.p.partnerRank a₂ z₂ = 1 := by omega
      exact hne (c.p.partnerRank_injective a₂ (heq2.trans heq1.symm))
    · rintro rfl
      exact ⟨hx, (c.isHkEdge_mate hx).symm⟩
  exact ⟨hys_k1, hyA, hyx_rk1, hNH_x, hNH_y⟩

lemma dU_le_one {x : Fin n} (hx : x ∈ c.R) : c.dU x ≤ 1 := by
  rw [dU, Finset.card_le_one_iff]
  intro s₁ s₂ hs₁ hs₂
  rcases Finset.mem_filter.mp hs₁ with ⟨hs₁U, hr₁⟩
  rcases Finset.mem_filter.mp hs₂ with ⟨hs₂U, hr₂⟩
  have h1 := (c.isolated_of_hasU hx hs₁U hr₁).1
  have h2 := (c.isolated_of_hasU hx hs₂U hr₂).1
  exact c.p.partnerRank_injective (c.μ₁.val x) (h1.trans h2.symm)

lemma dU_eq_one_iff_hasU {x : Fin n} (hx : x ∈ c.R) : c.dU x = 1 ↔ c.hasU x := by
  have hle := c.dU_le_one hx
  constructor
  · intro h1
    dsimp [dU] at h1
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (c.U.filter (fun s ↦ c.p.partnerRank x s ≤ k)).card)
    rcases Finset.mem_filter.mp hs with ⟨hsU, hr⟩
    exact ⟨s, hsU, hr⟩
  · rintro ⟨s, hsU, hr⟩
    have hpos : 0 < c.dU x := Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsU, hr⟩⟩
    omega

lemma dU_eq_zero_of_mem_R₀ {z : Fin n} (hz : z ∈ c.R₀) : c.dU z = 0 := by
  have hzR := c.R₀_subset_R hz
  have hle := c.dU_le_one hzR
  by_contra hne
  have h1 : c.dU z = 1 := by omega
  exact (c.mem_R₀_iff.mp hz).2.1 ((c.dU_eq_one_iff_hasU hzR).mp h1)

lemma dH_eq_one_of_mem_R₁ {z : Fin n} (hz : z ∈ c.R₁) :
    c.NH z = {c.μ₁.val z} ∧ c.dH z = 1 := by
  rcases c.mem_R₁_iff.mp hz with ⟨hzR, hhas | hhas_mate⟩
  · obtain ⟨s, hsU, hr⟩ := hhas
    have h := (c.isolated_of_hasU hzR hsU hr).2.2.2.1
    exact ⟨h, by simp [dH, h]⟩
  · obtain ⟨s, hsU, hr⟩ := hhas_mate
    have h := (c.isolated_of_hasU (c.closed_R hzR) hsU hr).2.2.2.2
    rw [c.μ₁.prop z] at h
    exact ⟨h, by simp [dH, h]⟩

lemma no_hkEdge_R₀_R₁ {z y : Fin n} (hz : z ∈ c.R₀) (hy : y ∈ c.R₁) : ¬ c.IsHkEdge z y := by
  intro hzy
  have hNH := (c.dH_eq_one_of_mem_R₁ hy).1
  have hz_mem : z ∈ c.NH y := c.mem_NH_iff.mpr ⟨c.R₀_subset_R hz, hzy.symm⟩
  rw [hNH, Finset.mem_singleton] at hz_mem
  subst hz_mem
  exact Finset.disjoint_left.mp c.disj_R₀_R₁ hz (c.closed_R₁ hy)

lemma NH_subset_R₀ {z : Fin n} (hz : z ∈ c.R₀) : c.NH z ⊆ c.R₀ := by
  intro y hy
  rcases c.mem_NH_iff.mp hy with ⟨hyR, hzy⟩
  rw [← c.union_R₀_R₁] at hyR
  exact (Finset.mem_union.mp hyR).resolve_right (fun hy₁ ↦ (c.no_hkEdge_R₀_R₁ hz hy₁ hzy).elim)

/-! ### 3. Lemma 3 (`sum_deficit_eq_zero`): Exact Degree-Counting Identity -/

/-- **Lemma 3 (`sum_deficit_eq_zero`)**: Exact degree-counting identity across `c.R`:
`∑ x ∈ c.R, ((dH x : ℤ) + 2 * (dU x : ℤ) - (U.card : ℤ) - (dNon x : ℤ)) = 0`. -/
lemma sum_deficit_eq_zero :
    c.R.sum (fun x ↦ (c.dH x : ℤ) + 2 * (c.dU x : ℤ) - (c.U.card : ℤ) - (c.dNon x : ℤ)) = 0 := by
  classical
  let N_out1 : Fin n → Finset (Fin n) := fun x ↦
    (c.R.erase x).filter (fun y ↦ c.p.partnerRank x y ≤ k ∧ k < c.p.partnerRank y x)
  let N_in1 : Fin n → Finset (Fin n) := fun x ↦
    (c.R.erase x).filter (fun y ↦ c.p.partnerRank y x ≤ k ∧ k < c.p.partnerRank x y)
  -- Pointwise top-`k` and bottom-`k` rank partitions for each `x ∈ R`:
  have h_top : ∀ x ∈ c.R, c.dH x + (N_out1 x).card + c.dU x = k := by
    intro x _
    let Tk := Finset.univ.filter (fun y : Fin n ↦ c.p.partnerRank x y ≤ k)
    have hTk_card : Tk.card = k := by
      have hsub : Finset.univ.filter (fun r : Fin n ↦ r.val < k) =
          Finset.image (fun i : Fin k ↦ (⟨i.val, by have := c.hn; omega⟩ : Fin n)) Finset.univ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
      have heq : Tk = Finset.image (c.p.rank x).symm
          (Finset.univ.filter (fun r : Fin n ↦ r.val < k)) := by
        ext y
        simp only [Tk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hy
          refine ⟨c.p.rank x y, ?_, (c.p.rank x).symm_apply_apply y⟩
          dsimp [CompleteProfile.partnerRank] at hy
          omega
        · rintro ⟨r, hr, rfl⟩
          dsimp [CompleteProfile.partnerRank]
          rw [(c.p.rank x).apply_symm_apply]
          omega
      rw [heq, Finset.card_image_of_injective _ (c.p.rank x).symm.injective, hsub,
        Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (Fin.mk.inj hab)),
        Finset.card_fin]
    have hTk_split : Tk = (c.NH x ∪ N_out1 x) ∪ c.U.filter (fun s ↦ c.p.partnerRank x s ≤ k) := by
      ext y
      simp only [Tk, c.mem_NH_iff, N_out1, IsHkEdge, Finset.mem_union, Finset.mem_filter,
        Finset.mem_erase, Finset.mem_univ, true_and]
      constructor
      · intro hy
        have hyx : y ≠ x := by
          rintro rfl; rw [c.p.partnerRank_self, c.hn] at hy; have := c.hk; omega
        rcases c.mem_R_or_U y with hyR | hyU
        · by_cases hyx_le : c.p.partnerRank y x ≤ k
          · exact Or.inl (Or.inl ⟨hyR, hyx.symm, hy, hyx_le⟩)
          · exact Or.inl (Or.inr ⟨⟨hyx, hyR⟩, hy, by omega⟩)
        · exact Or.inr ⟨hyU, hy⟩
      · rintro ((⟨_, _, hy, _⟩ | ⟨_, hy, _⟩) | ⟨_, hy⟩) <;> exact hy
    have hd1 : Disjoint (c.NH x) (N_out1 x) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hle := (c.mem_NH_iff.mp hy1).2.2.2
      have hgt := (Finset.mem_filter.mp hy2).2.2
      omega
    have hd2 : Disjoint (c.NH x ∪ N_out1 x) (c.U.filter (fun s ↦ c.p.partnerRank x s ≤ k)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hyU := (Finset.mem_filter.mp hy2).1
      have hyR : y ∈ c.R := by
        rcases Finset.mem_union.mp hy1 with h | h
        · exact (c.mem_NH_iff.mp h).1
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter y h)
      exact Finset.disjoint_left.mp c.disj_RU hyR hyU
    have h1 := congrArg Finset.card hTk_split
    rw [hTk_card, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at h1
    exact h1.symm
  have h_bot : ∀ x ∈ c.R, (c.U.card - c.dU x) + (N_in1 x).card + c.dNon x = k := by
    intro x hxR
    let Bk := (Finset.univ.erase x).filter (fun y : Fin n ↦ k < c.p.partnerRank x y)
    let Tk := Finset.univ.filter (fun y : Fin n ↦ c.p.partnerRank x y ≤ k)
    have h_univ_er : Finset.univ.erase x = Tk ∪ Bk := by
      ext y
      simp only [Tk, Bk, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, true_and, and_true]
      constructor
      · intro hy; by_cases h : c.p.partnerRank x y ≤ k
        · exact Or.inl h
        · exact Or.inr ⟨hy, by omega⟩
      · rintro (h | ⟨hy, _⟩)
        · rintro rfl; rw [c.p.partnerRank_self, c.hn] at h; have := c.hk; omega
        · exact hy
    have hd_TB : Disjoint Tk Bk := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hTk_eq : Tk.card = k := by
      have hTk_split : Tk = (c.NH x ∪ N_out1 x) ∪ c.U.filter (fun s ↦ c.p.partnerRank x s ≤ k) := by
        ext y
        simp only [Tk, c.mem_NH_iff, N_out1, IsHkEdge, Finset.mem_union, Finset.mem_filter,
          Finset.mem_erase, Finset.mem_univ, true_and]
        constructor
        · intro hy
          have hyx : y ≠ x := by
            rintro rfl; rw [c.p.partnerRank_self, c.hn] at hy; have := c.hk; omega
          rcases c.mem_R_or_U y with hyR | hyU
          · by_cases hyx_le : c.p.partnerRank y x ≤ k
            · exact Or.inl (Or.inl ⟨hyR, hyx.symm, hy, hyx_le⟩)
            · exact Or.inl (Or.inr ⟨⟨hyx, hyR⟩, hy, by omega⟩)
          · exact Or.inr ⟨hyU, hy⟩
        · rintro ((⟨_, _, hy, _⟩ | ⟨_, hy, _⟩) | ⟨_, hy⟩) <;> exact hy
      have hd1 : Disjoint (c.NH x) (N_out1 x) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        have := (c.mem_NH_iff.mp hy1).2.2.2; have := (Finset.mem_filter.mp hy2).2.2; omega
      have hd2 : Disjoint (c.NH x ∪ N_out1 x) (c.U.filter (fun s ↦ c.p.partnerRank x s ≤ k)) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        have hyU := (Finset.mem_filter.mp hy2).1
        have hyR : y ∈ c.R := by
          rcases Finset.mem_union.mp hy1 with h | h
          · exact (c.mem_NH_iff.mp h).1
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter y h)
        exact Finset.disjoint_left.mp c.disj_RU hyR hyU
      rw [hTk_split, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      exact h_top x hxR
    have hBk_card : Bk.card = k := by
      have hcard_er : (Finset.univ.erase x).card = 2 * k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin, c.hn]; omega
      rw [h_univ_er, Finset.card_union_of_disjoint hd_TB, hTk_eq] at hcard_er
      omega
    let U_gt := c.U.filter (fun s ↦ k < c.p.partnerRank x s)
    have hU_gt_card : U_gt.card = c.U.card - c.dU x := by
      have hU_part : c.U = c.U.filter (fun s ↦ c.p.partnerRank x s ≤ k) ∪ U_gt := by
        ext s; simp only [U_gt, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hs ↦ if h : c.p.partnerRank x s ≤ k then Or.inl ⟨hs, h⟩ else Or.inr ⟨hs, by omega⟩,
          fun h ↦ h.elim And.left And.left⟩
      have hdU : Disjoint (c.U.filter (fun s ↦ c.p.partnerRank x s ≤ k)) U_gt := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hsum := congrArg Finset.card hU_part
      rw [Finset.card_union_of_disjoint hdU] at hsum
      dsimp [dU]
      omega
    have hBk_split : Bk = U_gt ∪ (N_in1 x ∪ c.N_non x) := by
      ext y
      simp only [Bk, U_gt, N_in1, N_non, Finset.mem_union, Finset.mem_filter,
        Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hyx, hgt⟩
        rcases c.mem_R_or_U y with hyR | hyU
        · by_cases hyx_le : c.p.partnerRank y x ≤ k
          · exact Or.inr (Or.inl ⟨⟨hyx, hyR⟩, hyx_le, hgt⟩)
          · exact Or.inr (Or.inr ⟨⟨hyx, hyR⟩, hgt, by omega⟩)
        · exact Or.inl ⟨hyU, hgt⟩
      · rintro (⟨hyU, hgt⟩ | ⟨⟨hyx, _⟩, _, hgt⟩ | ⟨⟨hyx, _⟩, hgt, _⟩)
        · exact ⟨c.ne_of_U_R hyU hxR, hgt⟩
        · exact ⟨hyx, hgt⟩
        · exact ⟨hyx, hgt⟩
    have hd_B1 : Disjoint (N_in1 x) (c.N_non x) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.2; omega
    have hd_B2 : Disjoint U_gt (N_in1 x ∪ c.N_non x) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      have hyU := (Finset.mem_filter.mp h1).1
      have hyR : y ∈ c.R := by
        rcases Finset.mem_union.mp h2 with h | h <;>
          exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter y h)
      exact Finset.disjoint_left.mp c.disj_RU hyR hyU
    have h2 := congrArg Finset.card hBk_split
    rw [hBk_card, Finset.card_union_of_disjoint hd_B2,
      Finset.card_union_of_disjoint hd_B1, hU_gt_card] at h2
    dsimp [dNon]; omega
  -- Double-count directed 1-sided edges inside `c.R`:
  have h_dbl : c.R.sum (fun x ↦ (N_out1 x).card) = c.R.sum (fun x ↦ (N_in1 x).card) := by
    rw [← Finset.card_sigma, ← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_sigma, N_out1, N_in1, Finset.mem_filter, Finset.mem_erase] at hp ⊢
      exact ⟨hp.2.1.2, ⟨hp.2.1.1.symm, hp.1⟩, hp.2.2.1, hp.2.2.2⟩
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      cases h; rfl
    · rintro ⟨y, x⟩ hp
      simp only [Finset.mem_sigma, N_out1, N_in1, Finset.mem_filter, Finset.mem_erase] at hp ⊢
      exact ⟨⟨x, y⟩, ⟨hp.2.1.2, ⟨hp.2.1.1.symm, hp.1⟩, hp.2.2.1, hp.2.2.2⟩, rfl⟩
  -- Subtract `h_bot` from `h_top` in `ℤ` and sum over `x ∈ c.R`:
  have h_pt : ∀ x ∈ c.R,
      (c.dH x : ℤ) + 2 * (c.dU x : ℤ) - (c.U.card : ℤ) - (c.dNon x : ℤ) =
        ((N_in1 x).card : ℤ) - ((N_out1 x).card : ℤ) := by
    intro x hxR
    have ht := h_top x hxR
    have hb := h_bot x hxR
    have hdU_le : c.dU x ≤ c.U.card := by
      have := c.dU_le_one hxR; have := c.card_U_ge_three; omega
    omega
  rw [Finset.sum_congr rfl h_pt, Finset.sum_sub_distrib]
  have cast_sum : ∀ (s : Finset (Fin n)) (g : Fin n → ℕ),
      (∑ x ∈ s, (g x : ℤ)) = ((∑ x ∈ s, g x : ℕ) : ℤ) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih]; omega
  have h_dbl_z : (c.R.sum (fun x ↦ ((N_in1 x).card : ℤ))) =
      c.R.sum (fun x ↦ ((N_out1 x).card : ℤ)) := by
    rw [cast_sum, cast_sum, h_dbl]
  omega

/-! ### 4. Lemma B0 (`exposable2_iff_adj_of_R0`) & Lemma 8 (`yStar`, `M_val`) -/

/-- **Lemma B0 (`exposable2_iff_adj_of_R0` — 10-line Bootstrap)**:
For every `z ∈ c.R₀` and every `y ∈ c.R`, `Exposable2 z y ↔ IsHkEdge z y`
(and either side implies `y ∈ c.R₀`). -/
lemma exposable2_iff_adj_of_R0 {z y : Fin n} (hz : z ∈ c.R₀) (hyR : y ∈ c.R) :
    c.Exposable2 z y ↔ c.IsHkEdge z y := by
  have forward : ∀ a b : Fin n, a ∈ c.R₀ → b ∈ c.R → c.Exposable2 a b → c.IsHkEdge a b := by
    intro a b ha₀ hbR hexp
    have hab : a ≠ b := hexp.2.2.1
    have hb₀ : b ∈ c.R₀ := by
      have hb_un : b ∈ c.R₀ ∪ c.R₁ := by rwa [c.union_R₀_R₁]
      rcases Finset.mem_union.mp hb_un with hb₀ | hb₁
      · exact hb₀
      · rcases hexp with ⟨_, _, _, μ_R, _, hgood⟩
        have hmb_ne_a : c.μ₁.val b ≠ a := fun h ↦ by
          have := c.closed_R₁ hb₁
          rw [h] at this
          exact Finset.disjoint_left.mp c.disj_R₀_R₁ ha₀ this
        have hmb_ne_b : c.μ₁.val b ≠ b := c.mate_ne_self hbR
        have hmb_mem : c.μ₁.val b ∈ (c.R.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hmb_ne_b, Finset.mem_erase.mpr ⟨hmb_ne_a, c.closed_R hbR⟩⟩
        obtain ⟨hw_mem, h_edge⟩ := hgood (c.μ₁.val b) hmb_mem
        have hwR : μ_R.val (c.μ₁.val b) ∈ c.R :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
        have hNH := (c.dH_eq_one_of_mem_R₁ (c.closed_R₁ hb₁)).1
        rw [c.μ₁.prop b] at hNH
        have hw_in : μ_R.val (c.μ₁.val b) ∈ c.NH (c.μ₁.val b) := c.mem_NH_iff.mpr ⟨hwR, h_edge⟩
        rw [hNH, Finset.mem_singleton] at hw_in
        exact (Finset.ne_of_mem_erase hw_mem hw_in).elim
    obtain ⟨u₁, hu₁U, hu₁_ne⟩ := c.exists_mem_U_ne (c.w b)
    have h1 := (c.E_Single_Move2 hexp (fun u hu ↦ c.no_hasU_of_mem_R₀ hb₀ hu) hu₁U hu₁_ne).1
    have hau₁_le := c.partnerRank_le_two_k_of_ne (c.ne_of_U_R hu₁U (c.R₀_subset_R ha₀))
    obtain ⟨u₂, hu₂U, hu₂_ne⟩ := c.exists_mem_U_ne (c.w a)
    have h2 := (c.E_Single_Move2 hexp.symm (fun u hu ↦ c.no_hasU_of_mem_R₀ ha₀ hu) hu₂U hu₂_ne).1
    have hbu₂_le := c.partnerRank_le_two_k_of_ne (c.ne_of_U_R hu₂U hbR)
    exact ⟨hab, by omega, by omega⟩
  constructor
  · exact forward z y hz hyR
  · intro hzy
    by_cases hy_mate : y = c.μ₁.val z
    · subst hy_mate; exact c.exposable2_mate (c.R₀_subset_R hz)
    · have h4 := c.exposable4_mates (c.R₀_subset_R hz) hyR hzy.1.symm hy_mate
      have hexp_mates : c.Exposable2 (c.μ₁.val z) (c.μ₁.val y) := h4.perm_2134.pair_middle hzy
      have h_mates_edge : c.IsHkEdge (c.μ₁.val z) (c.μ₁.val y) :=
        forward _ _ (c.closed_R₀ hz) (c.closed_R hyR) hexp_mates
      exact h4.perm_1243.pair_middle h_mates_edge

/-- **Lemma 8(1) (`rank_U_ge_of_adj_R0`)**: For any `z ∈ R₀`, `v ∈ NH z`, and `u₀ ∈ U \ {w v}`,
`k + partnerRank z v ≤ partnerRank z u₀`. -/
lemma rank_U_ge_of_adj_R0 {z v u₀ : Fin n} (hz : z ∈ c.R₀) (hv : v ∈ c.NH z)
    (hu₀ : u₀ ∈ c.U) (hu₀_ne : u₀ ≠ c.w v) :
    k + c.p.partnerRank z v ≤ c.p.partnerRank z u₀ := by
  have hv₀ : v ∈ c.R₀ := c.NH_subset_R₀ hz hv
  rcases c.mem_NH_iff.mp hv with ⟨hvR, hzv⟩
  have hexp : c.Exposable2 z v := (c.exposable2_iff_adj_of_R0 hz hvR).mpr hzv
  have h := (c.E_Single_Move2 hexp (fun u hu ↦ c.no_hasU_of_mem_R₀ hv₀ hu) hu₀ hu₀_ne).1
  omega

lemma NH_nonempty_of_mem_R {x : Fin n} (hx : x ∈ c.R) : (c.NH x).Nonempty :=
  ⟨c.μ₁.val x, c.mate_mem_NH hx⟩

lemma dH_pos_of_mem_R {x : Fin n} (hx : x ∈ c.R) : 1 ≤ c.dH x :=
  Finset.card_pos.mpr (c.NH_nonempty_of_mem_R hx)

/-- Maximum `partnerRank z v` over `v ∈ NH z` (`z ∈ R`). -/
noncomputable def M_val (z : Fin n) (hz : z ∈ c.R) : ℕ :=
  (c.NH z).sup' (c.NH_nonempty_of_mem_R hz) (c.p.partnerRank z)

/-- Chosen `yStar z ∈ NH z` attaining `M_val z` (`z ∈ R`). -/
noncomputable def yStar (z : Fin n) (hz : z ∈ c.R) : Fin n :=
  Classical.choose ((Finset.exists_mem_eq_sup' (c.NH_nonempty_of_mem_R hz) (c.p.partnerRank z)))

lemma yStar_spec {z : Fin n} (hz : z ∈ c.R) :
    c.yStar z hz ∈ c.NH z ∧ c.p.partnerRank z (c.yStar z hz) = c.M_val z hz := by
  have h := Classical.choose_spec
    (Finset.exists_mem_eq_sup' (c.NH_nonempty_of_mem_R hz) (c.p.partnerRank z))
  exact ⟨h.1, h.2.symm⟩

lemma dH_le_M_val {z : Fin n} (hz : z ∈ c.R) : c.dH z ≤ c.M_val z hz ∧ c.M_val z hz ≤ k := by
  have hle_k : c.M_val z hz ≤ k := by
    rcases c.yStar_spec hz with ⟨hy_mem, hy_rk⟩
    rw [← hy_rk]
    exact (c.mem_NH_iff.mp hy_mem).2.2.1
  have hpos_M : 1 ≤ c.M_val z hz := by
    rcases c.yStar_spec hz with ⟨_, hy_rk⟩
    have := c.p.partnerRank_pos z (c.yStar z hz)
    omega
  have hcard : (c.NH z).card ≤ (Finset.univ : Finset (Fin (c.M_val z hz))).card := by
    refine Finset.card_le_card_of_injOn
      (fun v ↦ ⟨(c.p.partnerRank z v - 1) % c.M_val z hz, Nat.mod_lt _ hpos_M⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 := c.p.partnerRank_pos z v₁
    have h2 := c.p.partnerRank_pos z v₂
    have hs1 : c.p.partnerRank z v₁ ≤ c.M_val z hz := Finset.le_sup' (f := c.p.partnerRank z) hv₁
    have hs2 : c.p.partnerRank z v₂ ≤ c.M_val z hz := Finset.le_sup' (f := c.p.partnerRank z) hv₂
    have hv_eq := Fin.mk.inj heq
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv_eq
    exact c.p.partnerRank_injective z (by omega)
  rw [Finset.card_fin] at hcard
  exact ⟨hcard, hle_k⟩

/-- **Lemma 8(2) (`rank_U_ge_M_of_R0`)**: For `z ∈ R₀` and `u₀ ∈ U \ {w (yStar z)}`,
`k + M_val z ≤ partnerRank z u₀` (hence `k + dH z ≤ partnerRank z u₀`). -/
lemma rank_U_ge_M_of_R0 {z u₀ : Fin n} (hz : z ∈ c.R₀)
    (hu₀ : u₀ ∈ c.U) (hu₀_ne : u₀ ≠ c.w (c.yStar z (c.R₀_subset_R hz))) :
    k + c.M_val z (c.R₀_subset_R hz) ≤ c.p.partnerRank z u₀ := by
  rcases c.yStar_spec (c.R₀_subset_R hz) with ⟨hy_mem, hy_rk⟩
  rw [← hy_rk]
  exact c.rank_U_ge_of_adj_R0 hz hy_mem hu₀ hu₀_ne

/-! ### 5. Lemma B (`clopen_clique_or_biclique_of_R0`): Block Structure on `R₀` -/

/-- `S_block a := NH a ∪ NH (μ₁ a)` for `a ∈ R₀`. -/
noncomputable def S_block (a : Fin n) : Finset (Fin n) :=
  c.NH a ∪ c.NH (c.μ₁.val a)

lemma mates_adj_of_adj_R0 {z y : Fin n} (hz : z ∈ c.R₀) (hy : y ∈ c.NH z) :
    c.μ₁.val y ∈ c.NH (c.μ₁.val z) := by
  rcases c.mem_NH_iff.mp hy with ⟨hyR, hzy⟩
  by_cases hym : y = c.μ₁.val z
  · subst hym
    rw [c.μ₁.prop z]
    exact c.mem_NH_iff.mpr ⟨c.R₀_subset_R hz, (c.isHkEdge_mate (c.R₀_subset_R hz)).symm⟩
  · have h4 := c.exposable4_mates (c.R₀_subset_R hz) hyR hzy.1.symm hym
    have hexp : c.Exposable2 (c.μ₁.val z) (c.μ₁.val y) := h4.perm_2134.pair_middle hzy
    exact c.mem_NH_iff.mpr ⟨c.closed_R hyR,
      (c.exposable2_iff_adj_of_R0 (c.closed_R₀ hz) (c.closed_R hyR)).mp hexp⟩

lemma dH_mate_eq_of_R0 {z : Fin n} (hz : z ∈ c.R₀) : c.dH (c.μ₁.val z) = c.dH z := by
  dsimp [dH]
  symm
  refine Finset.card_bij (fun y _ ↦ c.μ₁.val y)
    (fun y hy ↦ c.mates_adj_of_adj_R0 hz hy)
    (fun y₁ _ y₂ _ h ↦ c.μ₁.val.injective h) ?_
  intro w' hw'
  refine ⟨c.μ₁.val w', ?_, c.μ₁.prop w'⟩
  have h := c.mates_adj_of_adj_R0 (c.closed_R₀ hz) hw'
  rwa [c.μ₁.prop z] at h

lemma self_mem_S_block {a : Fin n} (ha : a ∈ c.R) : a ∈ c.S_block a := by
  refine Finset.mem_union_right _ ?_
  exact c.mem_NH_iff.mpr ⟨ha, (c.isHkEdge_mate ha).symm⟩

lemma mate_mem_S_block {a : Fin n} (ha : a ∈ c.R) : c.μ₁.val a ∈ c.S_block a :=
  Finset.mem_union_left _ (c.mate_mem_NH ha)

lemma S_block_mate_eq (a : Fin n) : c.S_block (c.μ₁.val a) = c.S_block a := by
  dsimp [S_block]
  rw [c.μ₁.prop a, Finset.union_comm]

lemma S_block_subset_R₀ {a : Fin n} (ha : a ∈ c.R₀) : c.S_block a ⊆ c.R₀ :=
  Finset.union_subset (c.NH_subset_R₀ ha) (c.NH_subset_R₀ (c.closed_R₀ ha))

lemma S_block_subset_R {a : Fin n} (ha : a ∈ c.R₀) : c.S_block a ⊆ c.R :=
  (c.S_block_subset_R₀ ha).trans c.R₀_subset_R

lemma S_block_mate_closed {a x : Fin n} (ha : a ∈ c.R₀) (hx : x ∈ c.S_block a) :
    c.μ₁.val x ∈ c.S_block a := by
  rcases Finset.mem_union.mp hx with h1 | h2
  · exact Finset.mem_union_right _ (c.mates_adj_of_adj_R0 ha h1)
  · have h := c.mates_adj_of_adj_R0 (c.closed_R₀ ha) h2
    rw [c.μ₁.prop a] at h
    exact Finset.mem_union_left _ h

/-- `S_block a` is clopen in `H_k`: no `H_k`-edge crosses out of `S_block a`. -/
lemma S_block_clopen {a x z : Fin n} (ha : a ∈ c.R₀) (hx : x ∈ c.S_block a)
    (hzR : z ∈ c.R) (hxz : c.IsHkEdge x z) : z ∈ c.S_block a := by
  have step_NH : ∀ a₀ x₀ z₀ : Fin n, a₀ ∈ c.R₀ → x₀ ∈ c.NH a₀ → z₀ ∈ c.R →
      c.IsHkEdge x₀ z₀ → z₀ ∈ c.S_block a₀ := by
    intro a₀ x₀ z₀ ha₀ hx₀ hz₀R h_xz
    set b₀ := c.μ₁.val a₀
    have ha₀R := c.R₀_subset_R ha₀
    rcases c.mem_NH_iff.mp hx₀ with ⟨hx₀R, hax₀⟩
    by_cases hxb : x₀ = b₀
    · subst hxb; exact Finset.mem_union_right _ (c.mem_NH_iff.mpr ⟨hz₀R, h_xz⟩)
    · by_contra hz_not
      set x₀' := c.μ₁.val x₀
      set z₀' := c.μ₁.val z₀
      have hz'_not : z₀' ∉ c.S_block a₀ := fun hm ↦ by
        have := c.S_block_mate_closed ha₀ hm
        rw [c.μ₁.prop z₀] at this
        exact hz_not this
      have hx₀_S : x₀ ∈ c.S_block a₀ := Finset.mem_union_left _ hx₀
      have hx₀'_S : x₀' ∈ c.S_block a₀ := c.S_block_mate_closed ha₀ hx₀_S
      have ha₀_S : a₀ ∈ c.S_block a₀ := c.self_mem_S_block ha₀R
      have hb₀_S : b₀ ∈ c.S_block a₀ := c.mate_mem_S_block ha₀R
      have ne_S_z : ∀ w' ∈ c.S_block a₀, w' ≠ z₀ ∧ w' ≠ z₀' :=
        fun w' hw' ↦ ⟨fun h ↦ hz_not (h ▸ hw'), fun h ↦ hz'_not (h ▸ hw')⟩
      have h_bx' : c.IsHkEdge b₀ x₀' :=
        (c.mem_NH_iff.mp (c.mates_adj_of_adj_R0 ha₀ hx₀)).2
      have hx₀_ne_a : x₀ ≠ a₀ := hax₀.1.symm
      have hx₀'_ne_a : x₀' ≠ a₀ := fun h ↦ hxb (by
        have := congrArg c.μ₁.val h; rwa [c.μ₁.prop x₀] at this)
      have hexp : c.Exposable2 a₀ z₀' :=
        c.exposable2_of_three_mates_reconfig ha₀R hx₀R hz₀R
          (ne_S_z a₀ ha₀_S).2
          ⟨(c.mate_ne_self ha₀R).symm, hx₀'_ne_a.symm, hx₀_ne_a.symm, (ne_S_z a₀ ha₀_S).1⟩
          ⟨(ne_S_z b₀ hb₀_S).2.symm, (ne_S_z x₀' hx₀'_S).2.symm,
           (ne_S_z x₀ hx₀_S).2.symm, c.mate_ne_self hz₀R⟩
          ⟨Ne.symm hxb, (ne_S_z b₀ hb₀_S).1, c.mate_ne_self hx₀R, (ne_S_z x₀' hx₀'_S).1⟩
          h_bx' h_xz
          (by
            ext w'
            simp +zetaDelta only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp +zetaDelta)
      have hadj : c.IsHkEdge a₀ z₀' := (c.exposable2_iff_adj_of_R0 ha₀ (c.closed_R hz₀R)).mp hexp
      exact hz'_not (Finset.mem_union_left _ (c.mem_NH_iff.mpr ⟨c.closed_R hz₀R, hadj⟩))
  rcases Finset.mem_union.mp hx with h1 | h2
  · exact step_NH a x z ha h1 hzR hxz
  · rw [← c.S_block_mate_eq a]
    exact step_NH (c.μ₁.val a) x z (c.closed_R₀ ha) h2 hzR hxz

lemma NH_subset_S_block {a x : Fin n} (ha : a ∈ c.R₀) (hx : x ∈ c.S_block a) :
    c.NH x ⊆ c.S_block a := by
  intro z hz
  rcases c.mem_NH_iff.mp hz with ⟨hzR, hxz⟩
  exact c.S_block_clopen ha hx hzR hxz

private lemma indep_NH_of_disjoint_mates {z₀ : Fin n} (hz₀ : z₀ ∈ c.R₀)
    (hd : Disjoint (c.NH z₀) (c.NH (c.μ₁.val z₀))) :
    ∀ q₁ ∈ c.NH z₀, ∀ q₂ ∈ c.NH z₀, ¬ c.IsHkEdge q₁ q₂ := by
  intro q₁ hq₁ q₂ hq₂ h_edge
  set w₀ := c.μ₁.val z₀
  have hz₀R := c.R₀_subset_R hz₀
  have hq₁R := (c.mem_NH_iff.mp hq₁).1
  have hq₂R := (c.mem_NH_iff.mp hq₂).1
  have hq₁_ne_w : q₁ ≠ w₀ := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp hd hq₂ (c.mem_NH_iff.mpr ⟨hq₂R, h_edge⟩)
  have hq₂_ne_w : q₂ ≠ w₀ := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp hd hq₁ (c.mem_NH_iff.mpr ⟨hq₁R, h_edge.symm⟩)
  set p₁ := c.μ₁.val q₁
  set p₂ := c.μ₁.val q₂
  have hp₁_mem : p₁ ∈ c.NH w₀ := c.mates_adj_of_adj_R0 hz₀ hq₁
  have hp₂_mem : p₂ ∈ c.NH w₀ := c.mates_adj_of_adj_R0 hz₀ hq₂
  have ne_QP : ∀ q ∈ c.NH z₀, ∀ p ∈ c.NH w₀, q ≠ p :=
    fun q hq p hp h ↦ Finset.disjoint_left.mp hd hq (h ▸ hp)
  have hz₀_P : z₀ ∈ c.NH w₀ := c.mem_NH_iff.mpr ⟨hz₀R, (c.isHkEdge_mate hz₀R).symm⟩
  have hw₀_Q : w₀ ∈ c.NH z₀ := c.mate_mem_NH hz₀R
  have hp₁_ne_z : p₁ ≠ z₀ := fun h ↦ hq₁_ne_w (by
    have := congrArg c.μ₁.val h; rwa [c.μ₁.prop q₁] at this)
  have hp₂_ne_z : p₂ ≠ z₀ := fun h ↦ hq₂_ne_w (by
    have := congrArg c.μ₁.val h; rwa [c.μ₁.prop q₂] at this)
  have hp₁_ne_p₂ : p₁ ≠ p₂ := c.μ₁.val.injective.ne h_edge.1
  have hexp : c.Exposable2 z₀ p₂ :=
    c.exposable2_of_three_mates_reconfig hz₀R hq₁R hq₂R
      hp₂_ne_z.symm
      ⟨(ne_QP q₁ hq₁ z₀ hz₀_P).symm, (ne_QP q₂ hq₂ z₀ hz₀_P).symm,
       (c.mate_ne_self hz₀R).symm, hp₁_ne_z.symm⟩
      ⟨(ne_QP q₁ hq₁ p₂ hp₂_mem).symm, c.mate_ne_self hq₂R,
       (ne_QP w₀ hw₀_Q p₂ hp₂_mem).symm, hp₁_ne_p₂.symm⟩
      ⟨hq₁_ne_w, ne_QP q₁ hq₁ p₁ hp₁_mem, hq₂_ne_w, ne_QP q₂ hq₂ p₁ hp₁_mem⟩
      h_edge (c.mem_NH_iff.mp hp₁_mem).2
      (by
        ext s
        simp +zetaDelta only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp +zetaDelta)
  have hadj : c.IsHkEdge z₀ p₂ :=
    (c.exposable2_iff_adj_of_R0 hz₀ (c.closed_R hq₂R)).mp hexp
  exact Finset.disjoint_left.mp hd (c.mem_NH_iff.mpr ⟨c.closed_R hq₂R, hadj⟩) hp₂_mem

private lemma biclique_of_R0_disjoint {a : Fin n} (ha : a ∈ c.R₀)
    (hdisj : Disjoint (c.NH a) (c.NH (c.μ₁.val a))) :
    Disjoint (c.NH a) (c.NH (c.μ₁.val a)) ∧
      (c.NH (c.μ₁.val a)).card = c.dH a ∧
      (c.NH a).card = c.dH a ∧
      (c.S_block a).card = 2 * c.dH a ∧
      (∀ p₁ ∈ c.NH (c.μ₁.val a), ∀ p₂ ∈ c.NH (c.μ₁.val a), ¬ c.IsHkEdge p₁ p₂) ∧
      (∀ q₁ ∈ c.NH a, ∀ q₂ ∈ c.NH a, ¬ c.IsHkEdge q₁ q₂) ∧
      (∀ p ∈ c.NH (c.μ₁.val a), ∀ q ∈ c.NH a, c.IsHkEdge p q) ∧
      (∀ z ∈ c.S_block a, c.dH z = c.dH a ∧ c.S_block z = c.S_block a) := by
  set b := c.μ₁.val a
  have haR := c.R₀_subset_R ha
  have hb₀ : b ∈ c.R₀ := c.closed_R₀ ha
  have hd_eq : (c.NH b).card = c.dH a := c.dH_mate_eq_of_R0 ha
  set P := c.NH b
  set Q := c.NH a
  have hdQ : Q.card = c.dH a := rfl
  have haP : a ∈ P := c.mem_NH_iff.mpr ⟨haR, (c.isHkEdge_mate haR).symm⟩
  have hbQ : b ∈ Q := c.mate_mem_NH haR
  have hdisj_PQ : Disjoint P Q := hdisj.symm
  have ne_PQ : ∀ p ∈ P, ∀ q ∈ Q, p ≠ q :=
    fun p hp q hq h ↦ Finset.disjoint_left.mp hdisj_PQ hp (h ▸ hq)
  have hQ_indep := c.indep_NH_of_disjoint_mates ha hdisj
  have hP_indep : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ¬ c.IsHkEdge p₁ p₂ := by
    have hd_b : Disjoint (c.NH b) (c.NH (c.μ₁.val b)) := by rw [c.μ₁.prop a]; exact hdisj.symm
    exact c.indep_NH_of_disjoint_mates hb₀ hd_b
  have hPQ_adj : ∀ p ∈ P, ∀ q ∈ Q, c.IsHkEdge p q := by
    intro p hp q hq
    by_cases hpa : p = a
    · subst hpa; exact (c.mem_NH_iff.mp hq).2
    · by_cases hqb : q = b
      · subst hqb; exact (c.mem_NH_iff.mp hp).2.symm
      · set q_p := c.μ₁.val p
        set p_q := c.μ₁.val q
        by_cases hqq : q = q_p
        · subst hqq; exact c.isHkEdge_mate (c.mem_NH_iff.mp hp).1
        · have hpR := (c.mem_NH_iff.mp hp).1
          have hqR := (c.mem_NH_iff.mp hq).1
          have hqp_Q : q_p ∈ Q := by
            have h := c.mates_adj_of_adj_R0 hb₀ hp
            rwa [c.μ₁.prop a] at h
          have hpq_P : p_q ∈ P := c.mates_adj_of_adj_R0 ha hq
          have hqp_ne_b : q_p ≠ b := fun h ↦ hpa (by
            have := congrArg c.μ₁.val h; rw [c.μ₁.prop p, c.μ₁.prop a] at this; exact this)
          have hpq_ne_a : p_q ≠ a := fun h ↦ hqb (by
            have := congrArg c.μ₁.val h; rwa [c.μ₁.prop q] at this)
          have hp_ne_pq : p ≠ p_q := fun h ↦ by
            have := congrArg c.μ₁.val h; rw [c.μ₁.prop q] at this; exact hqq this.symm
          have hexp : c.Exposable2 p q :=
            c.exposable2_of_three_mates_reconfig haR hpR hqR
              (ne_PQ p hp q hq)
              ⟨Ne.symm (Ne.symm hpa), (c.mate_ne_self hpR).symm, ne_PQ p hp b hbQ, hp_ne_pq⟩
              ⟨(ne_PQ a haP q hq).symm, hqq, hqb, (c.mate_ne_self hqR).symm⟩
              ⟨ne_PQ a haP b hbQ, hpq_ne_a.symm, hqp_ne_b, (ne_PQ p_q hpq_P q_p hqp_Q).symm⟩
              (c.mem_NH_iff.mp hqp_Q).2 (c.mem_NH_iff.mp hpq_P).2
              (by
                ext s
                simp +zetaDelta only [Finset.mem_insert, Finset.mem_singleton]
                constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp +zetaDelta)
          exact (c.exposable2_iff_adj_of_R0 (c.NH_subset_R₀ hb₀ hp) hqR).mp hexp
  have hNH_P : ∀ p ∈ P, c.NH p = Q := by
    intro p hp
    ext w'
    constructor
    · intro hw'
      have hw'_S : w' ∈ c.S_block a := c.NH_subset_S_block ha (Finset.mem_union_right _ hp) hw'
      rcases Finset.mem_union.mp hw'_S with hQ | hP
      · exact hQ
      · exact (hP_indep p hp w' hP (c.mem_NH_iff.mp hw').2).elim
    · intro hq
      exact c.mem_NH_iff.mpr ⟨(c.mem_NH_iff.mp hq).1, hPQ_adj p hp w' hq⟩
  have hNH_Q : ∀ q ∈ Q, c.NH q = P := by
    intro q hq
    ext w'
    constructor
    · intro hw'
      have hw'_S : w' ∈ c.S_block a := c.NH_subset_S_block ha (Finset.mem_union_left _ hq) hw'
      rcases Finset.mem_union.mp hw'_S with hQ | hP
      · exact (hQ_indep q hq w' hQ (c.mem_NH_iff.mp hw').2).elim
      · exact hP
    · intro hp
      exact c.mem_NH_iff.mpr ⟨(c.mem_NH_iff.mp hp).1, (hPQ_adj w' hp q hq).symm⟩
  have hS_card : (c.S_block a).card = 2 * c.dH a := by
    dsimp [S_block]
    rw [Finset.card_union_of_disjoint hdisj, hdQ, hd_eq]; omega
  refine ⟨hdisj, hd_eq, hdQ, hS_card, hP_indep, hQ_indep, hPQ_adj, ?_⟩
  intro z hz
  rcases Finset.mem_union.mp hz with hQ | hP
  · have hp_mate : c.μ₁.val z ∈ P := c.mates_adj_of_adj_R0 ha hQ
    refine ⟨by unfold dH; rw [hNH_Q z hQ, hd_eq]; rfl, ?_⟩
    dsimp [S_block]
    rw [hNH_Q z hQ, hNH_P _ hp_mate, Finset.union_comm]
  · have hq_mate : c.μ₁.val z ∈ Q := by
      have h := c.mates_adj_of_adj_R0 hb₀ hP; rwa [c.μ₁.prop a] at h
    refine ⟨by unfold dH; rw [hNH_P z hP], ?_⟩
    dsimp [S_block]
    rw [hNH_P z hP, hNH_Q _ hq_mate]

private lemma sub_NH_of_common_neighbor {a₀ x₀ : Fin n} (ha₀ : a₀ ∈ c.R₀)
    (hx₀A : x₀ ∈ c.NH a₀) (hx₀B : x₀ ∈ c.NH (c.μ₁.val a₀)) :
    ∀ p ∈ c.NH (c.μ₁.val a₀), p ≠ a₀ → p ∈ c.NH a₀ := by
  intro p hpB hpa
  set b₀ := c.μ₁.val a₀
  set x₀' := c.μ₁.val x₀
  have ha₀R := c.R₀_subset_R ha₀
  have hx₀R := (c.mem_NH_iff.mp hx₀A).1
  have hpR := (c.mem_NH_iff.mp hpB).1
  have hx₀'B : x₀' ∈ c.NH b₀ := c.mates_adj_of_adj_R0 ha₀ hx₀A
  have hx₀'A : x₀' ∈ c.NH a₀ := by
    have h := c.mates_adj_of_adj_R0 (c.closed_R₀ ha₀) hx₀B; rwa [c.μ₁.prop a₀] at h
  by_cases hpx : p = x₀
  · subst hpx; exact hx₀A
  · by_cases hpx' : p = x₀'
    · subst hpx'; exact hx₀'A
    · set q := c.μ₁.val p
      have hqA : q ∈ c.NH a₀ := by
        have h := c.mates_adj_of_adj_R0 (c.closed_R₀ ha₀) hpB; rwa [c.μ₁.prop a₀] at h
      have hpb : p ≠ b₀ := (c.mem_NH_iff.mp hpB).2.1.symm
      have hqa : q ≠ a₀ := (c.mem_NH_iff.mp hqA).2.1.symm
      have hqb : q ≠ b₀ := fun h ↦ hpa (by
        have := congrArg c.μ₁.val h; rw [c.μ₁.prop p, c.μ₁.prop a₀] at this; exact this)
      have hqx : q ≠ x₀ := fun h ↦ hpx' (by
        have := congrArg c.μ₁.val h; rwa [c.μ₁.prop p] at this)
      have hqx' : q ≠ x₀' := c.μ₁.val.injective.ne hpx
      have hx₀_ne_a : x₀ ≠ a₀ := (c.mem_NH_iff.mp hx₀A).2.1.symm
      have hx₀_ne_b : x₀ ≠ b₀ := (c.mem_NH_iff.mp hx₀B).2.1.symm
      have hx₀'_ne_a : x₀' ≠ a₀ := (c.mem_NH_iff.mp hx₀'A).2.1.symm
      have hx₀'_ne_b : x₀' ≠ b₀ := (c.mem_NH_iff.mp hx₀'B).2.1.symm
      have hxx₀' : x₀ ≠ x₀' := (c.mate_ne_self hx₀R).symm
      have hpq : p ≠ q := (c.mate_ne_self hpR).symm
      have hexp1 : c.Exposable2 x₀' q :=
        c.exposable2_of_three_mates_reconfig ha₀R hx₀R hpR
          hqx'.symm
          ⟨hx₀'_ne_a, hxx₀'.symm, hx₀'_ne_b, Ne.symm hpx'⟩
          ⟨hqa, hqx, hqb, hpq.symm⟩
          ⟨(c.mate_ne_self ha₀R).symm, hpa.symm, hx₀_ne_b, Ne.symm hpx⟩
          (c.mem_NH_iff.mp hx₀A).2 (c.mem_NH_iff.mp hpB).2
          (by
            ext s
            simp +zetaDelta only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp +zetaDelta)
      have hx'q : c.IsHkEdge x₀' q :=
        (c.exposable2_iff_adj_of_R0 (c.NH_subset_R₀ ha₀ hx₀'A) (c.closed_R hpR)).mp hexp1
      have hexp2 : c.Exposable2 a₀ p :=
        c.exposable2_of_three_mates_reconfig ha₀R hx₀R hpR
          hpa.symm
          ⟨(c.mate_ne_self ha₀R).symm, hx₀_ne_a.symm, hx₀'_ne_a.symm, hqa.symm⟩
          ⟨hpb, hpx, hpx', hpq⟩
          ⟨hx₀'_ne_b.symm, hqb.symm, hxx₀', hqx.symm⟩
          (c.mem_NH_iff.mp hx₀B).2 hx'q
          (by
            ext s
            simp +zetaDelta only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp +zetaDelta)
      exact c.mem_NH_iff.mpr ⟨hpR, (c.exposable2_iff_adj_of_R0 ha₀ hpR).mp hexp2⟩

private lemma clique_of_R0_not_disjoint {a : Fin n} (ha : a ∈ c.R₀)
    (hdisj : ¬ Disjoint (c.NH a) (c.NH (c.μ₁.val a))) :
    ¬ Disjoint (c.NH a) (c.NH (c.μ₁.val a)) ∧
      c.S_block a = insert a (c.NH a) ∧
      (c.S_block a).card = c.dH a + 1 ∧
      (∀ u ∈ c.S_block a, ∀ v ∈ c.S_block a, u ≠ v → c.IsHkEdge u v) ∧
      (∀ z ∈ c.S_block a, c.NH z = (c.S_block a).erase z ∧
        c.dH z = c.dH a ∧ c.S_block z = c.S_block a) := by
  set b := c.μ₁.val a
  have haR := c.R₀_subset_R ha
  have hb₀ : b ∈ c.R₀ := c.closed_R₀ ha
  have hbR := c.R₀_subset_R hb₀
  have hab : a ≠ b := (c.mate_ne_self haR).symm
  obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.mp hdisj
  have hSb_eq_a : c.S_block a = insert a (c.NH a) := by
    ext w'
    simp only [S_block, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (hA | hB)
      · exact Or.inr hA
      · by_cases hwa : w' = a
        · exact Or.inl hwa
        · exact Or.inr (c.sub_NH_of_common_neighbor ha hxA hxB w' hB hwa)
    · rintro (rfl | hA)
      · exact Or.inr (c.mem_NH_iff.mpr ⟨haR, (c.isHkEdge_mate haR).symm⟩)
      · exact Or.inl hA
  have hSb_eq_b : c.S_block a = insert b (c.NH b) := by
    rw [← c.S_block_mate_eq a]
    ext w'
    simp only [S_block, Finset.mem_union, Finset.mem_insert]
    have hx_b1 : x ∈ c.NH b := hxB
    have hx_b2 : x ∈ c.NH (c.μ₁.val b) := by rwa [c.μ₁.prop a]
    constructor
    · rintro (hB | hA)
      · exact Or.inr hB
      · by_cases hwb : w' = b
        · exact Or.inl hwb
        · exact Or.inr (c.sub_NH_of_common_neighbor hb₀ hx_b1 hx_b2 w' hA hwb)
    · rintro (rfl | hB)
      · exact Or.inr (c.mem_NH_iff.mpr ⟨hbR, (c.isHkEdge_mate hbR).symm⟩)
      · exact Or.inl hB
  have hS_card : (c.S_block a).card = c.dH a + 1 := by
    rw [hSb_eq_a, Finset.card_insert_of_notMem (c.self_not_mem_NH a)]; rfl
  have ha_adj_all : ∀ w' ∈ c.S_block a, w' ≠ a → c.IsHkEdge a w' := by
    intro w' hw' hne
    rw [hSb_eq_a, Finset.mem_insert] at hw'
    exact (c.mem_NH_iff.mp (hw'.resolve_left hne)).2
  have hb_adj_all : ∀ w' ∈ c.S_block a, w' ≠ b → c.IsHkEdge b w' := by
    intro w' hw' hne
    rw [hSb_eq_b, Finset.mem_insert] at hw'
    exact (c.mem_NH_iff.mp (hw'.resolve_left hne)).2
  have hclique : ∀ u ∈ c.S_block a, ∀ v ∈ c.S_block a, u ≠ v → c.IsHkEdge u v := by
    intro u hu v hv huv
    by_cases hua : u = a
    · subst hua; exact ha_adj_all v hv huv.symm
    · by_cases hub : u = b
      · subst hub; exact hb_adj_all v hv huv.symm
      · by_cases hva : v = a
        · subst hva; exact (ha_adj_all u hu hua).symm
        · by_cases hvb : v = b
          · subst hvb; exact (hb_adj_all u hu hub).symm
          · set u' := c.μ₁.val u
            set v' := c.μ₁.val v
            by_cases hvu' : v = u'
            · subst hvu'; exact c.isHkEdge_mate (c.S_block_subset_R ha hu)
            · have huR := c.S_block_subset_R ha hu
              have hvR := c.S_block_subset_R ha hv
              have hu'S := c.S_block_mate_closed ha hu
              have hv'S := c.S_block_mate_closed ha hv
              have hu'_ne_a : u' ≠ a := fun h ↦ hub (by
                have := congrArg c.μ₁.val h; rwa [c.μ₁.prop u] at this)
              have hu'_ne_b : u' ≠ b := c.μ₁.val.injective.ne hua
              have hv'_ne_b : v' ≠ b := c.μ₁.val.injective.ne hva
              have hv'_ne_a : v' ≠ a := fun h ↦ hvb (by
                have := congrArg c.μ₁.val h; rwa [c.μ₁.prop v] at this)
              have huv' : u ≠ v' := fun h ↦ by
                have := congrArg c.μ₁.val h; rw [c.μ₁.prop v] at this; exact hvu' this.symm
              have hexp : c.Exposable2 u v :=
                c.exposable2_of_three_mates_reconfig haR huR hvR huv
                  ⟨hua, (c.mate_ne_self huR).symm, hub, huv'⟩
                  ⟨hva, hvu', hvb, (c.mate_ne_self hvR).symm⟩
                  ⟨hab, hv'_ne_a.symm, hu'_ne_b, c.μ₁.val.injective.ne huv⟩
                  (ha_adj_all u' hu'S hu'_ne_a) (hb_adj_all v' hv'S hv'_ne_b)
                  (by
                    ext s
                    simp +zetaDelta only [Finset.mem_insert, Finset.mem_singleton]
                    constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp +zetaDelta)
              exact (c.exposable2_iff_adj_of_R0 (c.S_block_subset_R₀ ha hu) hvR).mp hexp
  refine ⟨hdisj, hSb_eq_a, hS_card, hclique, ?_⟩
  intro z hz
  have hNHz : c.NH z = (c.S_block a).erase z := by
    ext w'
    simp only [Finset.mem_erase]
    constructor
    · intro hw'
      exact ⟨(c.mem_NH_iff.mp hw').2.1.symm, c.NH_subset_S_block ha hz hw'⟩
    · rintro ⟨hne, hw'⟩
      exact c.mem_NH_iff.mpr ⟨c.S_block_subset_R ha hw', hclique z hz w' hw' hne.symm⟩
  have hdHz : c.dH z = c.dH a := by
    unfold dH at hS_card ⊢
    rw [hNHz, Finset.card_erase_of_mem hz, hS_card]; omega
  have hSz : c.S_block z = c.S_block a := by
    have hmz := c.S_block_mate_closed ha hz
    have hNH_mz : c.NH (c.μ₁.val z) = (c.S_block a).erase (c.μ₁.val z) := by
      ext w'
      simp only [Finset.mem_erase]
      exact ⟨fun hw' ↦ ⟨(c.mem_NH_iff.mp hw').2.1.symm, c.NH_subset_S_block ha hmz hw'⟩,
        fun ⟨hne, hw'⟩ ↦ c.mem_NH_iff.mpr ⟨c.S_block_subset_R ha hw', hclique _ hmz w' hw' hne.symm⟩⟩
    ext w'
    simp only [S_block, hNHz, hNH_mz, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (⟨_, hw'⟩ | ⟨_, hw'⟩) <;> exact hw'
    · intro hw'
      by_cases hwz : w' = z
      · subst hwz; exact Or.inr ⟨(c.mate_ne_self (c.S_block_subset_R ha hz)).symm, hw'⟩
      · exact Or.inl ⟨hwz, hw'⟩
  exact ⟨hNHz, hdHz, hSz⟩

/-- **Lemma B (Sharp Dichotomy — `clopen_clique_or_biclique_of_R0`)**:
For every `a ∈ R₀` (`b := μ₁ a`, `d := dH a`), either `S_block a` is a balanced biclique `K_{d, d}`
or a clique `K_{d + 1}`. -/
lemma clopen_clique_or_biclique_of_R0 {a : Fin n} (ha : a ∈ c.R₀) :
    (Disjoint (c.NH a) (c.NH (c.μ₁.val a)) ∧
      (c.NH (c.μ₁.val a)).card = c.dH a ∧
      (c.NH a).card = c.dH a ∧
      (c.S_block a).card = 2 * c.dH a ∧
      (∀ p₁ ∈ c.NH (c.μ₁.val a), ∀ p₂ ∈ c.NH (c.μ₁.val a), ¬ c.IsHkEdge p₁ p₂) ∧
      (∀ q₁ ∈ c.NH a, ∀ q₂ ∈ c.NH a, ¬ c.IsHkEdge q₁ q₂) ∧
      (∀ p ∈ c.NH (c.μ₁.val a), ∀ q ∈ c.NH a, c.IsHkEdge p q) ∧
      (∀ z ∈ c.S_block a, c.dH z = c.dH a ∧ c.S_block z = c.S_block a)) ∨
    (¬ Disjoint (c.NH a) (c.NH (c.μ₁.val a)) ∧
      c.S_block a = insert a (c.NH a) ∧
      (c.S_block a).card = c.dH a + 1 ∧
      (∀ u ∈ c.S_block a, ∀ v ∈ c.S_block a, u ≠ v → c.IsHkEdge u v) ∧
      (∀ z ∈ c.S_block a, c.NH z = (c.S_block a).erase z ∧
        c.dH z = c.dH a ∧ c.S_block z = c.S_block a)) := by
  by_cases hdisj : Disjoint (c.NH a) (c.NH (c.μ₁.val a))
  · exact Or.inl (c.biclique_of_R0_disjoint ha hdisj)
  · exact Or.inr (c.clique_of_R0_not_disjoint ha hdisj)

lemma dH_eq_on_S_block {a z : Fin n} (ha : a ∈ c.R₀) (hz : z ∈ c.S_block a) :
    c.dH z = c.dH a ∧ c.S_block z = c.S_block a := by
  rcases c.clopen_clique_or_biclique_of_R0 ha with hbi | hcl
  · exact hbi.2.2.2.2.2.2.2 z hz
  · exact (hcl.2.2.2.2 z hz).2

lemma S_block_eq_or_disjoint {a₁ a₂ : Fin n} (ha₁ : a₁ ∈ c.R₀) (ha₂ : a₂ ∈ c.R₀) :
    c.S_block a₁ = c.S_block a₂ ∨ Disjoint (c.S_block a₁) (c.S_block a₂) := by
  by_cases hd : Disjoint (c.S_block a₁) (c.S_block a₂)
  · exact Or.inr hd
  · obtain ⟨z, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp hd
    exact Or.inl ((c.dH_eq_on_S_block ha₁ hz₁).2.symm.trans (c.dH_eq_on_S_block ha₂ hz₂).2)

/-- **Biclique `Exposable4` Lemma**: When `S_block a` (`a ∈ R₀`) is in the biclique branch
(`Disjoint (NH a) (NH (μ₁ a))`), any two distinct `v₁ ≠ v₂ ∈ NH a` and any two distinct
`z ≠ x ∈ NH (μ₁ a)` satisfy `Exposable4 v₁ v₂ z x`. -/
lemma exposable4_of_biclique {a v₁ v₂ z x : Fin n} (ha : a ∈ c.R₀)
    (hdisj : Disjoint (c.NH a) (c.NH (c.μ₁.val a)))
    (hv₁ : v₁ ∈ c.NH a) (hv₂ : v₂ ∈ c.NH a) (hv₁₂ : v₁ ≠ v₂)
    (hz : z ∈ c.NH (c.μ₁.val a)) (hx : x ∈ c.NH (c.μ₁.val a)) (hzx : z ≠ x) :
    c.Exposable4 v₁ v₂ z x := by
  obtain ⟨_, hdP, hdQ, _, _, _, hPQ_adj, _⟩ := c.biclique_of_R0_disjoint ha hdisj
  set P := c.NH (c.μ₁.val a)
  set Q := c.NH a
  have ne_QP : ∀ q ∈ Q, ∀ p ∈ P, q ≠ p :=
    fun q hq p hp h ↦ Finset.disjoint_left.mp hdisj hq (h ▸ hp)
  let P' := (P.erase z).erase x
  let Q' := (Q.erase v₁).erase v₂
  let C' := c.R \ c.S_block a
  have hP'_card : P'.card = c.dH a - 2 := by
    have hx_er : x ∈ P.erase z := Finset.mem_erase.mpr ⟨hzx.symm, hx⟩
    rw [Finset.card_erase_of_mem hx_er, Finset.card_erase_of_mem hz, hdP]; omega
  have hQ'_card : Q'.card = c.dH a - 2 := by
    have hv₂_er : v₂ ∈ Q.erase v₁ := Finset.mem_erase.mpr ⟨hv₁₂.symm, hv₂⟩
    rw [Finset.card_erase_of_mem hv₂_er, Finset.card_erase_of_mem hv₁, hdQ]; omega
  let e : P' ≃ Q' := Finset.equivOfCardEq (hP'_card.trans hQ'_card.symm)
  have hC'_closed : ∀ w' ∈ C', c.μ₁.val w' ∈ C' ∧ c.IsHkEdge w' (c.μ₁.val w') := by
    intro w' hw'
    rcases Finset.mem_sdiff.mp hw' with ⟨hw'R, hw'_not⟩
    have he := c.isHkEdge_mate hw'R
    exact ⟨Finset.mem_sdiff.mpr ⟨c.closed_R hw'R, fun hm ↦ hw'_not (c.S_block_clopen ha hm hw'R he.symm)⟩, he⟩
  have hdisj_PQ' : ∀ w', w' ∈ P' → w' ∉ Q' := fun w' hp hq ↦
    ne_QP w' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
      w' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)) rfl
  have hdisj_PC' : ∀ w', w' ∈ P' → w' ∉ C' := fun w' hp hc ↦
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_right _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
  have hdisj_QC' : ∀ w', w' ∈ Q' → w' ∉ C' := fun w' hq hc ↦
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)))
  let f : Fin n → Fin n := fun w' ↦
    if hp : w' ∈ P' then (e ⟨w', hp⟩).val
    else if hq : w' ∈ Q' then (e.symm ⟨w', hq⟩).val
    else if w' ∈ C' then c.μ₁.val w'
    else w'
  have hf_inv : Function.Involutive f := by
    intro w'
    by_cases hp : w' ∈ P'
    · have hfw : f w' = (e ⟨w', hp⟩).val := by simp only [f, hp, ↓reduceDIte]
      rw [hfw]
      have hq_mem : (e ⟨w', hp⟩).val ∈ Q' := (e ⟨w', hp⟩).prop
      have hq_notP : (e ⟨w', hp⟩).val ∉ P' := fun h ↦ hdisj_PQ' _ h hq_mem
      have hfw2 : f (e ⟨w', hp⟩).val = (e.symm ⟨(e ⟨w', hp⟩).val, hq_mem⟩).val := by
        simp only [f, hq_notP, hq_mem, ↓reduceDIte]
      rw [hfw2]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨w', hp⟩)
    · by_cases hq : w' ∈ Q'
      · have hfw : f w' = (e.symm ⟨w', hq⟩).val := by simp only [f, hp, hq, ↓reduceDIte]
        rw [hfw]
        have hp_mem : (e.symm ⟨w', hq⟩).val ∈ P' := (e.symm ⟨w', hq⟩).prop
        have hfw2 : f (e.symm ⟨w', hq⟩).val = (e ⟨(e.symm ⟨w', hq⟩).val, hp_mem⟩).val := by
          simp only [f, hp_mem, ↓reduceDIte]
        rw [hfw2]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨w', hq⟩)
      · by_cases hc : w' ∈ C'
        · have hmc := (hC'_closed w' hc).1
          have hmc_notP : c.μ₁.val w' ∉ P' := fun h ↦ hdisj_PC' _ h hmc
          have hmc_notQ : c.μ₁.val w' ∉ Q' := fun h ↦ hdisj_QC' _ h hmc
          simp only [f, hp, hq, hc, hmc, hmc_notP, hmc_notQ, ↓reduceDIte, ↓reduceIte, c.μ₁.prop w']
        · simp only [f, hp, hq, hc, ↓reduceDIte, ↓reduceIte]
  let S4 := (((c.R.erase v₁).erase v₂).erase z).erase x
  have hS4_iff : ∀ w', w' ∈ S4 ↔ w' ∈ P' ∨ w' ∈ Q' ∨ w' ∈ C' := by
    intro w'
    constructor
    · intro hw'
      have h4 := Finset.ne_of_mem_erase hw'
      have h3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw')
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw'))
      have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw')))
      have hw'R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw')))
      by_cases hw'S : w' ∈ c.S_block a
      · rcases Finset.mem_union.mp hw'S with hQ | hP
        · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hQ⟩⟩))
        · exact Or.inl (Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3, hP⟩⟩)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hw'R, hw'S⟩))
    · rintro (hp | hq | hc)
      · rcases Finset.mem_erase.mp hp with ⟨h4, hp2⟩
        rcases Finset.mem_erase.mp hp2 with ⟨h3, hw'P⟩
        exact Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3,
          Finset.mem_erase.mpr ⟨(ne_QP v₂ hv₂ w' hw'P).symm,
            Finset.mem_erase.mpr ⟨(ne_QP v₁ hv₁ w' hw'P).symm, (c.mem_NH_iff.mp hw'P).1⟩⟩⟩⟩
      · rcases Finset.mem_erase.mp hq with ⟨h2, hq2⟩
        rcases Finset.mem_erase.mp hq2 with ⟨h1, hw'Q⟩
        exact Finset.mem_erase.mpr ⟨ne_QP w' hw'Q x hx, Finset.mem_erase.mpr ⟨ne_QP w' hw'Q z hz,
          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, (c.mem_NH_iff.mp hw'Q).1⟩⟩⟩⟩
      · rcases Finset.mem_sdiff.mp hc with ⟨hw'R, hw'_not⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ hw'_not (h ▸ Finset.mem_union_right _ hx),
          Finset.mem_erase.mpr ⟨fun h ↦ hw'_not (h ▸ Finset.mem_union_right _ hz),
            Finset.mem_erase.mpr ⟨fun h ↦ hw'_not (h ▸ Finset.mem_union_left _ hv₂),
              Finset.mem_erase.mpr ⟨fun h ↦ hw'_not (h ▸ Finset.mem_union_left _ hv₁), hw'R⟩⟩⟩⟩
  refine ⟨(c.mem_NH_iff.mp hv₁).1, (c.mem_NH_iff.mp hv₂).1,
    (c.mem_NH_iff.mp hz).1, (c.mem_NH_iff.mp hx).1,
    hv₁₂, ne_QP v₁ hv₁ z hz, ne_QP v₁ hv₁ x hx,
    ne_QP v₂ hv₂ z hz, ne_QP v₂ hv₂ x hx, hzx,
    ⟨hf_inv.toPerm f, fun w' ↦ by simpa using hf_inv w'⟩, ?_, ?_⟩
  · intro w' hw'
    rw [Function.Involutive.coe_toPerm]
    have hnot := mt (hS4_iff w').mpr hw'
    push Not at hnot
    rcases hnot with ⟨hnp, hnq, hnc⟩
    simp only [f, hnp, hnq, hnc, ↓reduceDIte, ↓reduceIte]
  · intro w' hw'
    rw [Function.Involutive.coe_toPerm]
    by_cases hp : w' ∈ P'
    · have hq_mem : (e ⟨w', hp⟩).val ∈ Q' := (e ⟨w', hp⟩).prop
      have hw'P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
      have hqQ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_mem)
      simp only [f, hp, ↓reduceDIte]
      exact ⟨(hS4_iff _).mpr (Or.inr (Or.inl hq_mem)), hPQ_adj w' hw'P _ hqQ⟩
    · by_cases hq : w' ∈ Q'
      · have hp_mem : (e.symm ⟨w', hq⟩).val ∈ P' := (e.symm ⟨w', hq⟩).prop
        have hw'Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
        have hpP := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_mem)
        simp only [f, hp, hq, ↓reduceDIte]
        exact ⟨(hS4_iff _).mpr (Or.inl hp_mem), (hPQ_adj _ hpP w' hw'Q).symm⟩
      · have hc : w' ∈ C' := ((hS4_iff w').mp hw').resolve_left hp |>.resolve_left hq
        obtain ⟨hmc, hk⟩ := hC'_closed w' hc
        simp only [f, hp, hq, hc, ↓reduceDIte, ↓reduceIte]
        exact ⟨(hS4_iff _).mpr (Or.inr (Or.inr hmc)), hk⟩

end OddCounterexampleCtx

end Roommates

end
