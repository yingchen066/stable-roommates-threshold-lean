/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import StableRoommatesThreshold.EvenMid

@[expose] public section

/-!
# Exact Even-Market Thresholds for $N = 8, 9, 10$ ($K(8) = 3,\; K(9) = K(10) = 4$)

Building on `EvenMid`, this module closes all remaining `(m, |U|)` cases for `m ∈ {4, 5}` (as well
as `(m = 6, |U| = 6)`) over `c.U.card ∈ {4, 6}`:

1. **Unconditional Double Miracle on `U'` (`partnerRank_inv_g_eq_m` and `partnerRank_g_eq_one`)**:
   - Every `u, v ∈ c.U'` with `c.g u = v` satisfies `c.p.partnerRank v u = m`;
   - Every `v ∈ c.U'` satisfies `c.p.partnerRank v (c.g v) = 1` (with **zero** exceptions!).
2. **Universal Absence of Live-to-Red Blockers (`not_erase_blocks_R`)**:
   No vertex `v ∈ c.U'.erase u₁` in any canonical `g`-path split `μ₀` can ever `(m - 1)`-block with
   any red agent `y ∈ c.R`! Consequently:
   - `c.U'` and `c.R` share **zero** mutual `H_{m-1}`-edges (`no_hk_UR`);
   - Every `x ∈ c.R` ranks at most **one** vertex of `c.U'` in `{1, ..., m - 1}`, namely
     `c.med (c.μ₁.val x)` (`eq_med_mate_of_rank_le_k`, `card_B_le_one`).
3. **Surgical Obstruction Lemmas (`obstruction_oneEdge`, `obstruction_twoEdge`, `obstruction_adjHk`,
   `not_p3_rank_ge_m_sub_two_in_zeroR`)** and complete elimination of `EvenCounterexampleCtx` for
   `m = 4` ($K(8) = 3$) and `m = 5` ($K(9) = K(10) = 4$).
-/

namespace Roommates

namespace EvenCounterexampleCtx

variable {n m : ℕ} (c : EvenCounterexampleCtx n m)

/-! ### 1. Pure-`U` Split Matching and the Unconditional Double Miracle on `U'` -/

/-- Unified existence of a canonical `g`-path split when `c.U.card = 4 ∨ c.U.card = 6`. -/
lemma exists_isGPathSplit_of_four_or_six (hU : c.U.card = 4 ∨ c.U.card = 6)
    {u₁ : Fin n} (hu₁ : u₁ ∈ c.U') :
    ∃ μ₀ : Matching (Fin n), c.IsGPathSplit u₁ μ₀ := by
  rcases hU with h4 | h6
  · exact c.exists_isGPathSplit_of_card_four h4 hu₁
  · exact c.exists_isGPathSplit_of_card_six h6 hu₁

/-- Pure-`U` matching extending `μ₀` (`IsGPathSplit u₁ μ₀`) by pairing `c.pariah ↔ u₁` and keeping
`c.μ₁` on `c.R`. -/
private noncomputable def pureSplitMatching {u₁ : Fin n} {μ₀ : Matching (Fin n)}
    (hsplit : c.IsGPathSplit u₁ μ₀) : Matching (Fin n) :=
  have hu₁U' : u₁ ∈ c.U' := hsplit.1
  have hu₁p : c.pariah ≠ u₁ := (c.mem_U'_iff.mp hu₁U').1.symm
  have hp_not : c.pariah ∉ c.U'.erase u₁ := fun h ↦
    c.pariah_not_mem_U' (Finset.mem_of_mem_erase h)
  have hu₁_not : u₁ ∉ c.U'.erase u₁ := Finset.notMem_erase u₁ _
  let μ_U := μ₀.pairSingles hu₁p (hsplit.2.1 c.pariah hp_not) (hsplit.2.1 u₁ hu₁_not)
  have hfix_U : ∀ x ∉ c.U, μ_U.val x = x := by
    intro x hx
    have hxp : x ≠ c.pariah := fun h ↦ hx (h ▸ c.pariah_mem)
    have hxu₁ : x ≠ u₁ := fun h ↦ hx (h ▸ (c.mem_U'_iff.mp hu₁U').2)
    rw [Matching.pairSingles_of_ne μ₀ hu₁p _ _ hxp hxu₁]
    exact hsplit.2.1 x (fun h ↦ hx (c.mem_U'_iff.mp (Finset.mem_of_mem_erase h)).2)
  Matching.disjointComp c.U c.μ₁ μ_U (fun x hx ↦ c.fix_U hx) hfix_U

private lemma pureSplitMatching_apply_pariah {u₁ : Fin n} {μ₀ : Matching (Fin n)}
    (hsplit : c.IsGPathSplit u₁ μ₀) :
    (c.pureSplitMatching hsplit).val c.pariah = u₁ := by
  unfold pureSplitMatching
  rw [Matching.disjointComp_apply_mem _ _ _ _ _ c.pariah_mem]
  exact Matching.pairSingles_left _ _ _ _

private lemma pureSplitMatching_apply_u₁ {u₁ : Fin n} {μ₀ : Matching (Fin n)}
    (hsplit : c.IsGPathSplit u₁ μ₀) :
    (c.pureSplitMatching hsplit).val u₁ = c.pariah := by
  unfold pureSplitMatching
  rw [Matching.disjointComp_apply_mem _ _ _ _ _ (c.mem_U'_iff.mp hsplit.1).2]
  exact Matching.pairSingles_right _ _ _ _

private lemma pureSplitMatching_apply_mem_erase {u₁ : Fin n} {μ₀ : Matching (Fin n)}
    (hsplit : c.IsGPathSplit u₁ μ₀) {x : Fin n} (hx : x ∈ c.U'.erase u₁) :
    (c.pureSplitMatching hsplit).val x = μ₀.val x := by
  have hxU' : x ∈ c.U' := Finset.mem_of_mem_erase hx
  have hxp : x ≠ c.pariah := (c.mem_U'_iff.mp hxU').1
  have hxu₁ : x ≠ u₁ := Finset.ne_of_mem_erase hx
  unfold pureSplitMatching
  rw [Matching.disjointComp_apply_mem _ _ _ _ _ (c.mem_U'_iff.mp hxU').2]
  exact Matching.pairSingles_of_ne _ _ _ _ hxp hxu₁

private lemma pureSplitMatching_apply_R {u₁ : Fin n} {μ₀ : Matching (Fin n)}
    (hsplit : c.IsGPathSplit u₁ μ₀) {x : Fin n} (hxR : x ∈ c.R) :
    (c.pureSplitMatching hsplit).val x = c.μ₁.val x := by
  unfold pureSplitMatching
  exact Matching.disjointComp_apply_not_mem _ _ _ _ _ (Finset.disjoint_left.mp c.disj_RU hxR)

attribute [irreducible] pureSplitMatching

/-- **Miracle 1 (`partnerRank_inv_g_eq_m`)**:
When `c.U.card ∈ {4, 6}`, every `u, v ∈ c.U'` with `c.g u = v` satisfies `c.p.partnerRank v u = m`. -/
theorem partnerRank_inv_g_eq_m (hU : c.U.card = 4 ∨ c.U.card = 6)
    {u v : Fin n} (hu : u ∈ c.U') (hv : v ∈ c.U') (hgu : c.g u = v) :
    c.p.partnerRank v u = m := by
  have hm4 := c.hm
  have hgv_ne_u : u ≠ c.g v := fun h ↦ c.g_g_ne_self hu (by rw [hgu, ← h])
  have hge_m : m ≤ c.p.partnerRank v u := (c.g_spec hv).2.2.2 u hu hgv_ne_u
  by_contra hne_m
  have hge_succ : m + 1 ≤ c.p.partnerRank v u := by omega
  obtain ⟨μ₀, hsplit⟩ := c.exists_isGPathSplit_of_four_or_six hU hv
  let μ := c.pureSplitMatching hsplit
  refine c.hno_stable μ ⟨isAcceptable_top _, fun i j hblk ↦ ?_⟩
  have hR_dead : ∀ x ∈ c.R, ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ x q := by
    intro x hxR q
    apply c.p.not_isKBlockingPair_of_le μ _ q
    rw [c.pureSplitMatching_apply_R hsplit hxR]
    exact c.hμ₁_good x (c.mem_R_iff.mp hxR)
  have hrk_er : ∀ x ∈ c.U'.erase v, c.p.partnerRank x (μ.val x) ≤ 2 * m - 2 := by
    intro x hx
    rw [c.pureSplitMatching_apply_mem_erase hsplit hx]
    obtain ⟨hm_x, hne_x, _⟩ := hsplit.2.2 x hx
    exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hne_x
      (by rw [c.w_eq_pariah (Finset.mem_of_mem_erase hx)]
          exact (c.mem_U'_iff.mp (Finset.mem_of_mem_erase hm_x)).1)
  have not_v_blk : ∀ q ∈ c.U, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ v q := by
    intro q hqU ⟨hadj, hne_mu, hgv_q, hgq_v⟩
    have hvq : v ≠ q := (SimpleGraph.top_adj _ _).1 hadj
    by_cases hqp : q = c.pariah
    · subst hqp; exact hne_mu (c.pureSplitMatching_apply_u₁ hsplit)
    · have hq_er : q ∈ c.U'.erase v := Finset.mem_erase.mpr ⟨hvq.symm, c.mem_U'_iff.mpr ⟨hqp, hqU⟩⟩
      by_cases hqu : q = u
      · subst hqu
        rw [c.pureSplitMatching_apply_u₁ hsplit, c.partnerRank_pariah_of_mem_U' hv] at hgv_q
        omega
      · have hgq_ne_v : v ≠ c.g q := fun h ↦
          hqu (c.g_injOn_U' (Finset.mem_of_mem_erase hq_er) hu (h.symm.trans hgu.symm))
        have hge_qv : m ≤ c.p.partnerRank q v :=
          (c.g_spec (Finset.mem_of_mem_erase hq_er)).2.2.2 v hv hgq_ne_v
        have hle_qm := hrk_er q hq_er
        omega
  rcases c.mem_R_or_U i with hiR | hiU
  · exact hR_dead i hiR j hblk
  · rcases c.mem_R_or_U j with hjR | hjU
    · exact hR_dead j hjR i hblk.symm
    · by_cases hiv : i = v
      · subst hiv; exact not_v_blk j hjU hblk
      · by_cases hjv : j = v
        · subst hjv; exact not_v_blk i hiU hblk.symm
        · rcases hblk with ⟨hadj, _, hgi, hgj⟩
          have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hadj
          by_cases hip : i = c.pariah
          · subst hip
            have hj_er : j ∈ c.U'.erase v :=
              Finset.mem_erase.mpr ⟨hjv, c.mem_U'_iff.mpr ⟨hij.symm, hjU⟩⟩
            have := c.partnerRank_pariah_of_mem_U' (Finset.mem_of_mem_erase hj_er)
            have := hrk_er j hj_er
            omega
          · by_cases hjp : j = c.pariah
            · subst hjp
              have hi_er : i ∈ c.U'.erase v :=
                Finset.mem_erase.mpr ⟨hiv, c.mem_U'_iff.mpr ⟨hip, hiU⟩⟩
              have := c.partnerRank_pariah_of_mem_U' (Finset.mem_of_mem_erase hi_er)
              have := hrk_er i hi_er
              omega
            · have hi_er : i ∈ c.U'.erase v :=
                Finset.mem_erase.mpr ⟨hiv, c.mem_U'_iff.mpr ⟨hip, hiU⟩⟩
              have hj_er : j ∈ c.U'.erase v :=
                Finset.mem_erase.mpr ⟨hjv, c.mem_U'_iff.mpr ⟨hjp, hjU⟩⟩
              have hbi := hrk_er i hi_er
              have hbj := hrk_er j hj_er
              rcases c.indep_U hiU hjU hij with hge | hge <;> omega

/-- **Miracle 2 (`partnerRank_g_eq_one`)**:
When `c.U.card ∈ {4, 6}`, **every** `v ∈ c.U'` ranks `c.g v` at `1` (`c.p.partnerRank v (c.g v) = 1`,
with zero exceptions!). -/
theorem partnerRank_g_eq_one (hU : c.U.card = 4 ∨ c.U.card = 6)
    {v : Fin n} (hv : v ∈ c.U') :
    c.p.partnerRank v (c.g v) = 1 := by
  have hm4 := c.hm
  set u₁ := c.g v
  have hu₁ : u₁ ∈ c.U' := (c.g_spec hv).1
  have hv_ne_u₁ : v ≠ u₁ := (c.g_spec hv).2.1.symm
  have hv_er : v ∈ c.U'.erase u₁ := Finset.mem_erase.mpr ⟨hv_ne_u₁, hv⟩
  obtain ⟨μ₀, hsplit⟩ := c.exists_isGPathSplit_of_four_or_six hU hu₁
  obtain ⟨hm_v, _, hor_v⟩ := hsplit.2.2 v hv_er
  have hm_ne_u₁ : μ₀.val v ≠ u₁ := Finset.ne_of_mem_erase hm_v
  have hg_mv : c.g (μ₀.val v) = v := hor_v.resolve_left hm_ne_u₁
  have hrk_v_mv : c.p.partnerRank v (μ₀.val v) = m :=
    c.partnerRank_inv_g_eq_m hU (Finset.mem_of_mem_erase hm_v) hv hg_mv
  have hpos : 1 ≤ c.p.partnerRank v u₁ := c.p.partnerRank_pos v u₁
  by_contra hne1
  have hge2 : 2 ≤ c.p.partnerRank v u₁ := by omega
  let μ := c.pureSplitMatching hsplit
  refine c.hno_stable μ ⟨isAcceptable_top _, fun i j hblk ↦ ?_⟩
  have hR_dead : ∀ x ∈ c.R, ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ x q := by
    intro x hxR q
    apply c.p.not_isKBlockingPair_of_le μ _ q
    rw [c.pureSplitMatching_apply_R hsplit hxR]
    exact c.hμ₁_good x (c.mem_R_iff.mp hxR)
  have hrk_er : ∀ x ∈ c.U'.erase u₁, c.p.partnerRank x (μ.val x) ≤ 2 * m - 2 := by
    intro x hx
    rw [c.pureSplitMatching_apply_mem_erase hsplit hx]
    obtain ⟨hm_x, hne_x, _⟩ := hsplit.2.2 x hx
    exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hne_x
      (by rw [c.w_eq_pariah (Finset.mem_of_mem_erase hx)]
          exact (c.mem_U'_iff.mp (Finset.mem_of_mem_erase hm_x)).1)
  have not_u₁_blk : ∀ q ∈ c.U, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ u₁ q := by
    intro q hqU ⟨hadj, hne_mu, _, hgq⟩
    have hu₁q : u₁ ≠ q := (SimpleGraph.top_adj _ _).1 hadj
    by_cases hqp : q = c.pariah
    · subst hqp; exact hne_mu (c.pureSplitMatching_apply_u₁ hsplit)
    · have hq_er : q ∈ c.U'.erase u₁ := Finset.mem_erase.mpr ⟨hu₁q.symm, c.mem_U'_iff.mpr ⟨hqp, hqU⟩⟩
      by_cases hqv : q = v
      · subst hqv
        rw [c.pureSplitMatching_apply_mem_erase hsplit hv_er] at hgq
        omega
      · have hgq_ne : u₁ ≠ c.g q := fun h ↦ hqv (c.g_injOn_U' (Finset.mem_of_mem_erase hq_er) hv h.symm)
        have hge_m : m ≤ c.p.partnerRank q u₁ :=
          (c.g_spec (Finset.mem_of_mem_erase hq_er)).2.2.2 u₁ hu₁ hgq_ne
        have hle_qm := hrk_er q hq_er
        omega
  rcases c.mem_R_or_U i with hiR | hiU
  · exact hR_dead i hiR j hblk
  · rcases c.mem_R_or_U j with hjR | hjU
    · exact hR_dead j hjR i hblk.symm
    · by_cases hiu₁ : i = u₁
      · subst hiu₁; exact not_u₁_blk j hjU hblk
      · by_cases hju₁ : j = u₁
        · subst hju₁; exact not_u₁_blk i hiU hblk.symm
        · rcases hblk with ⟨hadj, _, hgi, hgj⟩
          have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hadj
          by_cases hip : i = c.pariah
          · subst hip
            have hj_er : j ∈ c.U'.erase u₁ :=
              Finset.mem_erase.mpr ⟨hju₁, c.mem_U'_iff.mpr ⟨hij.symm, hjU⟩⟩
            have := c.partnerRank_pariah_of_mem_U' (Finset.mem_of_mem_erase hj_er)
            have := hrk_er j hj_er
            omega
          · by_cases hjp : j = c.pariah
            · subst hjp
              have hi_er : i ∈ c.U'.erase u₁ :=
                Finset.mem_erase.mpr ⟨hiu₁, c.mem_U'_iff.mpr ⟨hip, hiU⟩⟩
              have := c.partnerRank_pariah_of_mem_U' (Finset.mem_of_mem_erase hi_er)
              have := hrk_er i hi_er
              omega
            · have hi_er : i ∈ c.U'.erase u₁ :=
                Finset.mem_erase.mpr ⟨hiu₁, c.mem_U'_iff.mpr ⟨hip, hiU⟩⟩
              have hj_er : j ∈ c.U'.erase u₁ :=
                Finset.mem_erase.mpr ⟨hju₁, c.mem_U'_iff.mpr ⟨hjp, hjU⟩⟩
              have hbi := hrk_er i hi_er
              have hbj := hrk_er j hj_er
              rcases c.indep_U hiU hjU hij with hge | hge <;> omega

/-! ### 2. Zero Live-to-Red Blockers and Surgical Obstructions -/

/-- **Universal Absence of Live-to-Red Blockers**:
In any matching `μ` agreeing with a canonical `g`-path split `μ₀` at `v ∈ c.U'.erase u₁`,
`{v, y}` (`y ∈ c.R`) can **never** `(m - 1)`-block `μ`! -/
theorem not_erase_blocks_R (hU : c.U.card = 4 ∨ c.U.card = 6)
    {u₁ : Fin n} {μ₀ μ : Matching (Fin n)} (hsplit : c.IsGPathSplit u₁ μ₀)
    {v y : Fin n} (hv_er : v ∈ c.U'.erase u₁) (hyR : y ∈ c.R)
    (hμv : μ.val v = μ₀.val v) :
    ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ v y := by
  intro hblk
  have hm4 := c.hm
  have hvU' : v ∈ c.U' := Finset.mem_of_mem_erase hv_er
  obtain ⟨hm_v, _, hor_v⟩ := hsplit.2.2 v hv_er
  rcases hor_v with hdead | hlive
  · exact c.p.not_isKBlockingPair_of_le μ (by rw [hμv, hdead]; exact (c.g_spec hvU').2.2.1) y hblk
  · have hrk_mv : c.p.partnerRank v (μ.val v) = m := by
      rw [hμv]
      exact c.partnerRank_inv_g_eq_m hU (Finset.mem_of_mem_erase hm_v) hvU' hlive
    rcases hblk with ⟨_, _, hgv, _⟩
    have hpos := c.p.partnerRank_pos v y
    have hrk1 : c.p.partnerRank v y = 1 := by omega
    have hrk_gv : c.p.partnerRank v (c.g v) = 1 := c.partnerRank_g_eq_one hU hvU'
    have hy_eq_gv : y = c.g v := c.p.partnerRank_injective v (hrk1.trans hrk_gv.symm)
    exact c.ne_of_U_R (c.mem_U'_iff.mp (c.g_spec hvU').1).2 hyR hy_eq_gv.symm

/-- **One-Edge Surgical Obstruction (`obstruction_oneEdge`)**:
For every `u₁ ∈ c.U'` and `a ∈ c.R` (`b := c.μ₁.val a`), at least one of `{u₁, b}`, `{pariah, a}`,
or `{a, b}` `(m - 1)`-blocks `surgeryOneEdge u₁ a μ₀`! -/
theorem obstruction_oneEdge (hU : c.U.card = 4 ∨ c.U.card = 6)
    {u₁ a : Fin n} (hu₁ : u₁ ∈ c.U') (ha : a ∈ c.R) :
    (c.p.partnerRank u₁ (c.μ₁.val a) ≤ m - 1 ∧
      m ≤ c.p.partnerRank u₁ a ∧
      c.p.partnerRank (c.μ₁.val a) u₁ + (m - 1) ≤ c.p.partnerRank (c.μ₁.val a) c.pariah) ∨
    (c.p.partnerRank c.pariah a + (m - 1) ≤ c.p.partnerRank c.pariah (c.μ₁.val a) ∧
      c.p.partnerRank a c.pariah = m ∧
      c.p.partnerRank a u₁ = 2 * m - 1) ∨
    (c.p.partnerRank a (c.μ₁.val a) + (m - 1) ≤ c.p.partnerRank a u₁ ∧
      c.p.partnerRank (c.μ₁.val a) a + (m - 1) ≤ c.p.partnerRank (c.μ₁.val a) c.pariah) := by
  have hm4 := c.hm
  obtain ⟨μ₀, hsplit⟩ := c.exists_isGPathSplit_of_four_or_six hU hu₁
  let μ := c.surgeryOneEdge hu₁ ha μ₀ hsplit.2.1
  set b := c.μ₁.val a
  have hbR : b ∈ c.R := c.closed_R ha
  by_contra hnone
  refine c.hno_stable μ ⟨isAcceptable_top _, fun i j hblk ↦ ?_⟩
  have hR_other_dead : ∀ z ∈ c.R, z ≠ a → z ≠ b →
      ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ z q := by
    intro z hzR hza hzb q
    apply c.p.not_isKBlockingPair_of_le μ _ q
    rw [c.surgeryOneEdge_apply_R_other hu₁ ha μ₀ hsplit.2.1 hzR hza hzb]
    exact c.hμ₁_good z (c.mem_R_iff.mp hzR)
  have hrk_U' : ∀ x ∈ c.U', c.p.partnerRank x (μ.val x) ≤ 2 * m - 2 := by
    intro x hxU'
    by_cases hxu₁ : x = u₁
    · subst hxu₁
      rw [c.surgeryOneEdge_apply_u hu₁ ha μ₀ hsplit.2.1]
      exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w
        (c.ne_of_U_R (c.mem_U'_iff.mp hu₁).2 ha).symm
        (by rw [c.w_eq_pariah hu₁]; exact (c.ne_of_U_R c.pariah_mem ha).symm)
    · have hx_er : x ∈ c.U'.erase u₁ := Finset.mem_erase.mpr ⟨hxu₁, hxU'⟩
      rw [c.surgeryOneEdge_apply_mem_erase hu₁ ha μ₀ hsplit.2.1 hx_er]
      obtain ⟨hm_x, hne_x, _⟩ := hsplit.2.2 x hx_er
      exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hne_x
        (by rw [c.w_eq_pariah hxU']; exact (c.mem_U'_iff.mp (Finset.mem_of_mem_erase hm_x)).1)
  have not_U_U : ∀ x ∈ c.U, ∀ y ∈ c.U, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ x y := by
    intro x hxU y hyU ⟨hadj, _, hgx, hgy⟩
    have hxy : x ≠ y := (SimpleGraph.top_adj _ _).1 hadj
    by_cases hxp : x = c.pariah
    · subst hxp
      have hyU' : y ∈ c.U' := c.mem_U'_iff.mpr ⟨hxy.symm, hyU⟩
      have := c.partnerRank_pariah_of_mem_U' hyU'
      have := hrk_U' y hyU'
      omega
    · by_cases hyp : y = c.pariah
      · subst hyp
        have hxU' : x ∈ c.U' := c.mem_U'_iff.mpr ⟨hxp, hxU⟩
        have := c.partnerRank_pariah_of_mem_U' hxU'
        have := hrk_U' x hxU'
        omega
      · have hbx := hrk_U' x (c.mem_U'_iff.mpr ⟨hxp, hxU⟩)
        have hby := hrk_U' y (c.mem_U'_iff.mpr ⟨hyp, hyU⟩)
        rcases c.indep_U hxU hyU hxy with hge | hge <;> omega
  have not_a_blk : ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ a q := by
    intro q hbk
    rcases c.mem_R_or_U q with hqR | hqU
    · have hqa : q ≠ a := ((SimpleGraph.top_adj _ _).1 hbk.1).symm
      by_cases hqb : q = b
      · rw [hqb] at hbk
        rcases hbk with ⟨_, _, hga, hgb⟩
        rw [c.surgeryOneEdge_apply_a hu₁ ha μ₀ hsplit.2.1] at hga
        rw [c.surgeryOneEdge_apply_mate hu₁ ha μ₀ hsplit.2.1] at hgb
        exact hnone (Or.inr (Or.inr ⟨hga, hgb⟩))
      · exact hR_other_dead q hqR hqa hqb a hbk.symm
    · by_cases hqp : q = c.pariah
      · rw [hqp] at hbk
        rcases hbk with ⟨_, _, hga, hgp⟩
        rw [c.surgeryOneEdge_apply_a hu₁ ha μ₀ hsplit.2.1] at hga
        rw [c.surgeryOneEdge_apply_pariah hu₁ ha μ₀ hsplit.2.1] at hgp
        have hge_ap : m ≤ c.p.partnerRank a c.pariah := c.not_rank_pariah_le_k ha
        have hle_au₁ : c.p.partnerRank a u₁ ≤ 2 * m - 1 :=
          c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R (c.mem_U'_iff.mp hu₁).2 ha)
        exact hnone (Or.inr (Or.inl ⟨hgp, by omega, by omega⟩))
      · by_cases hqu₁ : q = u₁
        · rw [hqu₁] at hbk
          exact hbk.2.1 (c.surgeryOneEdge_apply_a hu₁ ha μ₀ hsplit.2.1)
        · have hq_er : q ∈ c.U'.erase u₁ := Finset.mem_erase.mpr ⟨hqu₁, c.mem_U'_iff.mpr ⟨hqp, hqU⟩⟩
          exact c.not_erase_blocks_R hU hsplit hq_er ha
            (c.surgeryOneEdge_apply_mem_erase hu₁ ha μ₀ hsplit.2.1 hq_er) hbk.symm
  have not_b_blk : ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ b q := by
    intro q hbk
    rcases c.mem_R_or_U q with hqR | hqU
    · have hqb : q ≠ b := ((SimpleGraph.top_adj _ _).1 hbk.1).symm
      by_cases hqa : q = a
      · rw [hqa] at hbk; exact not_a_blk b hbk.symm
      · exact hR_other_dead q hqR hqa hqb b hbk.symm
    · by_cases hqp : q = c.pariah
      · rw [hqp] at hbk; exact hbk.2.1 (c.surgeryOneEdge_apply_mate hu₁ ha μ₀ hsplit.2.1)
      · by_cases hqu₁ : q = u₁
        · rw [hqu₁] at hbk
          rcases hbk with ⟨_, _, hgb, hgu₁⟩
          rw [c.surgeryOneEdge_apply_mate hu₁ ha μ₀ hsplit.2.1] at hgb
          rw [c.surgeryOneEdge_apply_u hu₁ ha μ₀ hsplit.2.1] at hgu₁
          have hle_u₁a : c.p.partnerRank u₁ a ≤ 2 * m - 2 := by
            have := hrk_U' u₁ hu₁
            rwa [c.surgeryOneEdge_apply_u hu₁ ha μ₀ hsplit.2.1] at this
          have hpos_u₁b := c.p.partnerRank_pos u₁ b
          exact hnone (Or.inl ⟨by omega, by omega, hgb⟩)
        · have hq_er : q ∈ c.U'.erase u₁ := Finset.mem_erase.mpr ⟨hqu₁, c.mem_U'_iff.mpr ⟨hqp, hqU⟩⟩
          exact c.not_erase_blocks_R hU hsplit hq_er hbR
            (c.surgeryOneEdge_apply_mem_erase hu₁ ha μ₀ hsplit.2.1 hq_er) hbk.symm
  rcases c.mem_R_or_U i with hiR | hiU
  · by_cases hia : i = a
    · subst hia; exact not_a_blk j hblk
    · by_cases hib : i = b
      · subst hib; exact not_b_blk j hblk
      · exact hR_other_dead i hiR hia hib j hblk
  · rcases c.mem_R_or_U j with hjR | hjU
    · by_cases hja : j = a
      · subst hja; exact not_a_blk i hblk.symm
      · by_cases hjb : j = b
        · subst hjb; exact not_b_blk i hblk.symm
        · exact hR_other_dead j hjR hja hjb i hblk.symm
    · exact not_U_U i hiU j hjU hblk

/-- **Zero `H_{m-1}` Edges Between `U'` and `R`**:
When `c.U.card ∈ {4, 6}`, no `u ∈ c.U'` and `a ∈ c.R` form a mutual top-`(m - 1)` pair! -/
theorem no_hk_UR (hU : c.U.card = 4 ∨ c.U.card = 6)
    {u a : Fin n} (hu : u ∈ c.U') (ha : a ∈ c.R)
    (hua : c.p.partnerRank u a ≤ m - 1) (hau : c.p.partnerRank a u ≤ m - 1) : False := by
  have hm4 := c.hm
  have hpos := c.p.partnerRank_pos a (c.μ₁.val a)
  rcases c.obstruction_oneEdge hU hu ha with ⟨_, hge, _⟩ | ⟨_, _, heq⟩ | ⟨hgain, _⟩ <;> omega

/-- **Unique Top-`(m - 1)` Black Candidate for Red Agents**:
If `a ∈ c.R` and `u ∈ c.U'` satisfy `c.p.partnerRank a u ≤ m - 1`, then `u = c.med (c.μ₁.val a)`,
`c.μ₁.val a ∈ c.A u`, `a ∉ c.A u`, and `c.p.partnerRank (c.μ₁.val a) c.pariah = 2 * m - 1`! -/
theorem eq_med_mate_of_rank_le_k (hU : c.U.card = 4 ∨ c.U.card = 6)
    {a u : Fin n} (ha : a ∈ c.R) (hu : u ∈ c.U') (hau : c.p.partnerRank a u ≤ m - 1) :
    u = c.med (c.μ₁.val a) ∧
    c.p.partnerRank u (c.μ₁.val a) ≤ m - 1 ∧
    m ≤ c.p.partnerRank u a ∧
    c.p.partnerRank (c.μ₁.val a) c.pariah = 2 * m - 1 := by
  have hm4 := c.hm
  have hbR : c.μ₁.val a ∈ c.R := c.closed_R ha
  have hpos_ab := c.p.partnerRank_pos a (c.μ₁.val a)
  rcases c.obstruction_oneEdge hU hu ha with ⟨hub, hua_ge, hbu_gain⟩ | ⟨_, _, heq⟩ | ⟨hgain, _⟩
  · have hbp_le : c.p.partnerRank (c.μ₁.val a) c.pariah ≤ 2 * m - 1 :=
      c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem hbR)
    have hbu_ge : m ≤ c.p.partnerRank (c.μ₁.val a) u := by
      by_contra hlt
      exact c.no_hk_UR hU hu hbR hub (by omega)
    have hbu_eq : c.p.partnerRank (c.μ₁.val a) u = m := by omega
    exact ⟨(c.eq_med_iff (c.μ₁.val a) u).mpr hbu_eq, hub, hua_ge, by omega⟩
  · omega
  · omega

/-- Every `a ∈ c.R` ranks at most **one** vertex of `c.U'` in `{1, ..., m - 1}`! -/
theorem card_B_le_one (hU : c.U.card = 4 ∨ c.U.card = 6) {a : Fin n} (ha : a ∈ c.R) :
    (c.U'.filter (fun u ↦ c.p.partnerRank a u ≤ m - 1)).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun u₁ hu₁ u₂ hu₂ ↦ ?_)
  rcases Finset.mem_filter.mp hu₁ with ⟨hu₁U', h1⟩
  rcases Finset.mem_filter.mp hu₂ with ⟨hu₂U', h2⟩
  exact (c.eq_med_mate_of_rank_le_k hU ha hu₁U' h1).1.trans
    (c.eq_med_mate_of_rank_le_k hU ha hu₂U' h2).1.symm

/-- **Two-Edge Surgical Obstruction (`obstruction_twoEdge`)**:
When `a₁, a₂ ∈ c.R` lie on distinct `M₁`-edges (`b₁ = μ₁ a₁`, `b₂ = μ₁ a₂`) with
`c.p.partnerRank b₁ b₂ ≤ m - 1`, for every `u₁ ∈ c.U'` with split `μ₀`, at least one of
`{u₁, a₁}`, `{pariah, a₂}`, `{a₁, a₂}`, or a `b₂`-pair (`m ≤ rk[b₂][b₁]`) blocks! -/
theorem obstruction_twoEdge (hU : c.U.card = 4 ∨ c.U.card = 6)
    {u₁ a₁ a₂ : Fin n} (hu₁ : u₁ ∈ c.U') (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    {μ₀ : Matching (Fin n)} (hsplit : c.IsGPathSplit u₁ μ₀)
    (hb₁₂ : c.p.partnerRank (c.μ₁.val a₁) (c.μ₁.val a₂) ≤ m - 1) :
    (c.p.partnerRank u₁ a₁ ≤ m - 1 ∧
      m ≤ c.p.partnerRank u₁ a₂ ∧
      c.p.partnerRank a₁ u₁ + (m - 1) ≤ c.p.partnerRank a₁ c.pariah) ∨
    (c.p.partnerRank c.pariah a₂ + (m - 1) ≤ c.p.partnerRank c.pariah a₁ ∧
      c.p.partnerRank a₂ c.pariah = m ∧
      c.p.partnerRank a₂ u₁ = 2 * m - 1) ∨
    (c.p.partnerRank a₂ a₁ + (m - 1) ≤ c.p.partnerRank a₂ u₁ ∧
      c.p.partnerRank a₁ a₂ + (m - 1) ≤ c.p.partnerRank a₁ c.pariah) ∨
    (m ≤ c.p.partnerRank (c.μ₁.val a₂) (c.μ₁.val a₁) ∧
      ∃ q, IsKBlockingPair ⊤ c.p.partnerRank (m - 1)
        (c.surgeryTwoEdge hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1) (c.μ₁.val a₂) q) := by
  have hm4 := c.hm
  let μ := c.surgeryTwoEdge hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1
  set b₁ := c.μ₁.val a₁
  set b₂ := c.μ₁.val a₂
  have hb₁R : b₁ ∈ c.R := c.closed_R ha₁
  have hb₂R : b₂ ∈ c.R := c.closed_R ha₂
  by_contra hnone
  refine c.hno_stable μ ⟨isAcceptable_top _, fun i j hblk ↦ ?_⟩
  have hR_other_dead : ∀ z ∈ c.R, z ≠ a₁ → z ≠ b₁ → z ≠ a₂ → z ≠ b₂ →
      ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ z q := by
    intro z hzR h1 h2 h3 h4 q
    apply c.p.not_isKBlockingPair_of_le μ _ q
    rw [c.surgeryTwoEdge_apply_R_other hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1 hzR h1 h2 h3 h4]
    exact c.hμ₁_good z (c.mem_R_iff.mp hzR)
  have hb₁_dead : ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ b₁ q := by
    intro q
    apply c.p.not_isKBlockingPair_of_le μ _ q
    rw [c.surgeryTwoEdge_apply_mate₁ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1]
    exact hb₁₂
  have not_b₂_blk : ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ b₂ q := by
    intro q hbk
    by_cases hge : m ≤ c.p.partnerRank b₂ b₁
    · exact hnone (Or.inr (Or.inr (Or.inr ⟨hge, q, hbk⟩)))
    · exact c.p.not_isKBlockingPair_of_le μ
        (by rw [c.surgeryTwoEdge_apply_mate₂ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1]; dsimp [b₁] at hge; omega) q hbk
  have hrk_U' : ∀ x ∈ c.U', c.p.partnerRank x (μ.val x) ≤ 2 * m - 2 := by
    intro x hxU'
    by_cases hxu₁ : x = u₁
    · subst hxu₁
      rw [c.surgeryTwoEdge_apply_u₁ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1]
      exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w
        (c.ne_of_U_R (c.mem_U'_iff.mp hu₁).2 ha₂).symm
        (by rw [c.w_eq_pariah hu₁]; exact (c.ne_of_U_R c.pariah_mem ha₂).symm)
    · have hx_er : x ∈ c.U'.erase u₁ := Finset.mem_erase.mpr ⟨hxu₁, hxU'⟩
      rw [c.surgeryTwoEdge_apply_mem_erase hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1 hx_er]
      obtain ⟨hm_x, hne_x, _⟩ := hsplit.2.2 x hx_er
      exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hne_x
        (by rw [c.w_eq_pariah hxU']; exact (c.mem_U'_iff.mp (Finset.mem_of_mem_erase hm_x)).1)
  have not_U_U : ∀ x ∈ c.U, ∀ y ∈ c.U, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ x y := by
    intro x hxU y hyU ⟨hadj, _, hgx, hgy⟩
    have hxy : x ≠ y := (SimpleGraph.top_adj _ _).1 hadj
    by_cases hxp : x = c.pariah
    · subst hxp
      have hyU' : y ∈ c.U' := c.mem_U'_iff.mpr ⟨hxy.symm, hyU⟩
      have := c.partnerRank_pariah_of_mem_U' hyU'
      have := hrk_U' y hyU'
      omega
    · by_cases hyp : y = c.pariah
      · subst hyp
        have hxU' : x ∈ c.U' := c.mem_U'_iff.mpr ⟨hxp, hxU⟩
        have := c.partnerRank_pariah_of_mem_U' hxU'
        have := hrk_U' x hxU'
        omega
      · have hbx := hrk_U' x (c.mem_U'_iff.mpr ⟨hxp, hxU⟩)
        have hby := hrk_U' y (c.mem_U'_iff.mpr ⟨hyp, hyU⟩)
        rcases c.indep_U hxU hyU hxy with hge | hge <;> omega
  have not_a₂_blk : ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ a₂ q := by
    intro q hbk
    rcases c.mem_R_or_U q with hqR | hqU
    · have hqa₂ : q ≠ a₂ := ((SimpleGraph.top_adj _ _).1 hbk.1).symm
      by_cases hqa₁ : q = a₁
      · rw [hqa₁] at hbk
        rcases hbk with ⟨_, _, hga₂, hga₁⟩
        rw [c.surgeryTwoEdge_apply_a₂ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1] at hga₂
        rw [c.surgeryTwoEdge_apply_a₁ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1] at hga₁
        exact hnone (Or.inr (Or.inr (Or.inl ⟨hga₂, hga₁⟩)))
      · by_cases hqb₁ : q = b₁
        · rw [hqb₁] at hbk; exact hb₁_dead a₂ hbk.symm
        · by_cases hqb₂ : q = b₂
          · rw [hqb₂] at hbk; exact not_b₂_blk a₂ hbk.symm
          · exact hR_other_dead q hqR hqa₁ hqb₁ hqa₂ hqb₂ a₂ hbk.symm
    · by_cases hqp : q = c.pariah
      · rw [hqp] at hbk
        rcases hbk with ⟨_, _, hga₂, hgp⟩
        rw [c.surgeryTwoEdge_apply_a₂ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1] at hga₂
        rw [c.surgeryTwoEdge_apply_pariah hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1] at hgp
        have hge_ap : m ≤ c.p.partnerRank a₂ c.pariah := c.not_rank_pariah_le_k ha₂
        have hle_au₁ : c.p.partnerRank a₂ u₁ ≤ 2 * m - 1 :=
          c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R (c.mem_U'_iff.mp hu₁).2 ha₂)
        exact hnone (Or.inr (Or.inl ⟨hgp, by omega, by omega⟩))
      · by_cases hqu₁ : q = u₁
        · rw [hqu₁] at hbk; exact hbk.2.1 (c.surgeryTwoEdge_apply_a₂ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1)
        · have hq_er : q ∈ c.U'.erase u₁ := Finset.mem_erase.mpr ⟨hqu₁, c.mem_U'_iff.mpr ⟨hqp, hqU⟩⟩
          exact c.not_erase_blocks_R hU hsplit hq_er ha₂
            (c.surgeryTwoEdge_apply_mem_erase hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1 hq_er) hbk.symm
  have not_a₁_blk : ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ a₁ q := by
    intro q hbk
    rcases c.mem_R_or_U q with hqR | hqU
    · have hqa₁ : q ≠ a₁ := ((SimpleGraph.top_adj _ _).1 hbk.1).symm
      by_cases hqa₂ : q = a₂
      · rw [hqa₂] at hbk; exact not_a₂_blk a₁ hbk.symm
      · by_cases hqb₁ : q = b₁
        · rw [hqb₁] at hbk; exact hb₁_dead a₁ hbk.symm
        · by_cases hqb₂ : q = b₂
          · rw [hqb₂] at hbk; exact not_b₂_blk a₁ hbk.symm
          · exact hR_other_dead q hqR hqa₁ hqb₁ hqa₂ hqb₂ a₁ hbk.symm
    · by_cases hqp : q = c.pariah
      · rw [hqp] at hbk; exact hbk.2.1 (c.surgeryTwoEdge_apply_a₁ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1)
      · by_cases hqu₁ : q = u₁
        · rw [hqu₁] at hbk
          rcases hbk with ⟨_, _, hga₁, hgu₁⟩
          rw [c.surgeryTwoEdge_apply_a₁ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1] at hga₁
          rw [c.surgeryTwoEdge_apply_u₁ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1] at hgu₁
          have hle_u₁a₂ : c.p.partnerRank u₁ a₂ ≤ 2 * m - 2 := by
            have := hrk_U' u₁ hu₁
            rwa [c.surgeryTwoEdge_apply_u₁ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1] at this
          have hpos_u₁a₁ := c.p.partnerRank_pos u₁ a₁
          exact hnone (Or.inl ⟨by omega, by omega, hga₁⟩)
        · have hq_er : q ∈ c.U'.erase u₁ := Finset.mem_erase.mpr ⟨hqu₁, c.mem_U'_iff.mpr ⟨hqp, hqU⟩⟩
          exact c.not_erase_blocks_R hU hsplit hq_er ha₁
            (c.surgeryTwoEdge_apply_mem_erase hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1 hq_er) hbk.symm
  rcases c.mem_R_or_U i with hiR | hiU
  · by_cases hia₁ : i = a₁
    · subst hia₁; exact not_a₁_blk j hblk
    · by_cases hib₁ : i = b₁
      · subst hib₁; exact hb₁_dead j hblk
      · by_cases hia₂ : i = a₂
        · subst hia₂; exact not_a₂_blk j hblk
        · by_cases hib₂ : i = b₂
          · subst hib₂; exact not_b₂_blk j hblk
          · exact hR_other_dead i hiR hia₁ hib₁ hia₂ hib₂ j hblk
  · rcases c.mem_R_or_U j with hjR | hjU
    · by_cases hja₁ : j = a₁
      · subst hja₁; exact not_a₁_blk i hblk.symm
      · by_cases hjb₁ : j = b₁
        · subst hjb₁; exact hb₁_dead i hblk.symm
        · by_cases hja₂ : j = a₂
          · subst hja₂; exact not_a₂_blk i hblk.symm
          · by_cases hjb₂ : j = b₂
            · subst hjb₂; exact not_b₂_blk i hblk.symm
            · exact hR_other_dead j hjR hja₁ hjb₁ hja₂ hjb₂ i hblk.symm
    · exact not_U_U i hiU j hjU hblk

/-! ### 3. Elimination of `(m = 5, |U| = 6)` -/

theorem not_card_U_six_of_five (hm5 : m = 5) (hU6 : c.U.card = 6) : False := by
  have hU : c.U.card = 4 ∨ c.U.card = 6 := Or.inr hU6
  have hR4 : c.R.card = 4 := by have := c.card_RU; omega
  -- Every `z ∈ c.R` has `1` top-4 element in `c.U'` (`c.med (μ₁ z)`) and ranks all `3` elements of
  -- `c.R.erase z` in `{1, ..., 4}`!
  have hall_R : ∀ z ∈ c.R,
      (∃ u ∈ c.U', c.p.partnerRank z u ≤ m - 1) ∧
      (∀ y ∈ c.R.erase z, c.p.partnerRank z y ≤ m - 1) := by
    intro z hzR
    let TopK := (Finset.univ : Finset (Fin n)).filter (fun y ↦ c.p.partnerRank z y ≤ m - 1)
    have hcard_TopK : TopK.card = 4 := by
      rw [c.p.card_partnerRank_le z (by have := c.hn; omega)]; omega
    let Bz := c.U'.filter (fun u ↦ c.p.partnerRank z u ≤ m - 1)
    let Rz := (c.R.erase z).filter (fun y ↦ c.p.partnerRank z y ≤ m - 1)
    have hsub : TopK ⊆ Rz ∪ Bz := by
      intro y hy
      have hle : c.p.partnerRank z y ≤ m - 1 := (Finset.mem_filter.mp hy).2
      rcases c.mem_R_or_U y with hyR | hyU
      · have hyz : y ≠ z := fun h ↦ by subst h; rw [c.p.partnerRank_self, c.hn] at hle; omega
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyz, hyR⟩, hle⟩))
      · have hyp : y ≠ c.pariah := fun h ↦ by subst h; have := c.not_rank_pariah_le_k hzR; omega
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨c.mem_U'_iff.mpr ⟨hyp, hyU⟩, hle⟩))
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hBz_le : Bz.card ≤ 1 := c.card_B_le_one hU hzR
    have hRz_le : Rz.card ≤ 3 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (by rw [Finset.card_erase_of_mem hzR, hR4])
    have hBz_pos : 0 < Bz.card := by omega
    have hRz_eq3 : Rz.card = 3 := by omega
    obtain ⟨u, huBz⟩ := Finset.card_pos.mp hBz_pos
    have hRz_all : Rz = c.R.erase z :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [hRz_eq3, Finset.card_erase_of_mem hzR, hR4])
    refine ⟨⟨u, (Finset.mem_filter.mp huBz).1, (Finset.mem_filter.mp huBz).2⟩, fun y hy ↦ ?_⟩
    have hyRz : y ∈ Rz := by rwa [hRz_all]
    exact (Finset.mem_filter.mp hyRz).2
  obtain ⟨a₂, ha₂R⟩ := Finset.card_pos.mp (show 0 < c.R.card by omega)
  let b₂ := c.μ₁.val a₂
  have hb₂R : b₂ ∈ c.R := c.closed_R ha₂R
  have hab₂ : a₂ ≠ b₂ := fun h ↦ (c.mem_R_iff.mp ha₂R) h.symm
  have hcard_rem : ((c.R.erase a₂).erase b₂).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab₂.symm, hb₂R⟩),
      Finset.card_erase_of_mem ha₂R, hR4]
  obtain ⟨a₁, ha₁_rem⟩ := Finset.card_pos.mp (show 0 < ((c.R.erase a₂).erase b₂).card by omega)
  have ha₁_ne_b₂ : a₁ ≠ b₂ := Finset.ne_of_mem_erase ha₁_rem
  have ha₁_ne_a₂ : a₁ ≠ a₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha₁_rem)
  have ha₁R : a₁ ∈ c.R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₁_rem)
  let b₁ := c.μ₁.val a₁
  have hb₁R : b₁ ∈ c.R := c.closed_R ha₁R
  have hb₁_ne_a₂ : b₁ ≠ a₂ := fun h ↦ ha₁_ne_b₂ (by
    have := congrArg c.μ₁.val h; rwa [c.μ₁.prop a₁] at this)
  have hb₁_ne_b₂ : b₁ ≠ b₂ := fun h ↦ ha₁_ne_a₂ (c.μ₁.val.injective h)
  obtain ⟨⟨u₁, hu₁U', ha₂_u₁⟩, _⟩ := hall_R a₂ ha₂R
  obtain ⟨μ₀, hsplit⟩ := c.exists_isGPathSplit_of_four_or_six hU hu₁U'
  -- Step A: Apply `obstruction_twoEdge` to `(u₁, a₁, a₂)` (`b₁ ↔ b₂` in `H_4`, `a₂ ↔ u₁` dead!):
  have hb₁₂ : c.p.partnerRank b₁ b₂ ≤ m - 1 :=
    (hall_R b₁ hb₁R).2 b₂ (Finset.mem_erase.mpr ⟨hb₁_ne_b₂.symm, hb₂R⟩)
  have hb₂₁ : c.p.partnerRank b₂ b₁ ≤ m - 1 :=
    (hall_R b₂ hb₂R).2 b₁ (Finset.mem_erase.mpr ⟨hb₁_ne_b₂, hb₁R⟩)
  have hpos_a₂a₁ := c.p.partnerRank_pos a₂ a₁
  have hu₁_eq_med_a₁ : u₁ = c.med a₁ := by
    rcases c.obstruction_twoEdge hU hu₁U' ha₁R ha₂R ha₁_ne_a₂ ha₁_ne_b₂ hsplit hb₁₂ with
        ⟨hu₁a₁, _, ha₁_gain⟩ | ⟨_, _, heq⟩ | ⟨hgain, _⟩ | ⟨hge, _⟩
    · have ha₁p_le : c.p.partnerRank a₁ c.pariah ≤ 2 * m - 1 :=
        c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem ha₁R)
      have ha₁u₁_ge : m ≤ c.p.partnerRank a₁ u₁ := by
        by_contra hlt; exact c.no_hk_UR hU hu₁U' ha₁R hu₁a₁ (by omega)
      exact (c.eq_med_iff a₁ u₁).mpr (by omega)
    · omega
    · omega
    · dsimp [b₁, b₂] at hb₂₁; omega
  -- Step B: Apply `obstruction_twoEdge` to `(u₁, b₁, a₂)` (`μ₁ b₁ = a₁`, `{a₁, b₂} ∈ H_4`!):
  have ha₁b₂ : c.p.partnerRank (c.μ₁.val b₁) b₂ ≤ m - 1 := by
    rw [c.μ₁.prop a₁]
    exact (hall_R a₁ ha₁R).2 b₂ (Finset.mem_erase.mpr ⟨ha₁_ne_b₂.symm, hb₂R⟩)
  have hb₂a₁ : c.p.partnerRank b₂ (c.μ₁.val b₁) ≤ m - 1 := by
    rw [c.μ₁.prop a₁]
    exact (hall_R b₂ hb₂R).2 a₁ (Finset.mem_erase.mpr ⟨ha₁_ne_b₂, ha₁R⟩)
  have hpos_a₂b₁ := c.p.partnerRank_pos a₂ b₁
  have hu₁_b₁_le : c.p.partnerRank u₁ b₁ ≤ m - 1 := by
    rcases c.obstruction_twoEdge hU hu₁U' hb₁R ha₂R hb₁_ne_a₂ hb₁_ne_b₂ hsplit ha₁b₂ with
        ⟨hu₁b₁, _, _⟩ | ⟨_, _, heq⟩ | ⟨hgain, _⟩ | ⟨hge, _⟩
    · exact hu₁b₁
    · omega
    · omega
    · dsimp [b₂] at hb₂a₁; omega
  -- Contradiction: `b₁`'s unique top-4 element in `U'` is `c.med a₁ = u₁`, which requires `m ≤ rk[u₁][b₁]`!
  obtain ⟨⟨u_b₁, hu_b₁U', hb₁_u⟩, _⟩ := hall_R b₁ hb₁R
  obtain ⟨heq_med, _, hm_le_u_b₁, _⟩ := c.eq_med_mate_of_rank_le_k hU hb₁R hu_b₁U' hb₁_u
  rw [c.μ₁.prop a₁, ← hu₁_eq_med_a₁] at heq_med
  subst heq_med
  omega

/-! ### 4. Mutual-Cross Propagation, Existence of Mutual Cross-Edges, and `|U'| = m - 1` -/

/-- **Mutual-Cross Mate Propagation**:
Whenever `{μ₁ a₁, μ₁ a₂} ∈ H_{m-1}` is a mutual cross-edge between distinct `M₁`-edges, `{a₁, a₂}`
is ALSO a mutual `H_{m-1}` cross-edge (`c.p.partnerRank a₁ a₂ ≤ m - 1`)! -/
theorem mutual_cross_mate (hU : c.U.card = 4 ∨ c.U.card = 6)
    {a₁ a₂ : Fin n} (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    (hb₁₂ : c.p.partnerRank (c.μ₁.val a₁) (c.μ₁.val a₂) ≤ m - 1)
    (hb₂₁ : c.p.partnerRank (c.μ₁.val a₂) (c.μ₁.val a₁) ≤ m - 1) :
    c.p.partnerRank a₁ a₂ ≤ m - 1 := by
  have hm4 := c.hm
  have hne_m' : a₂ ≠ c.μ₁.val a₁ := fun h ↦
    hne_m (by have := congrArg c.μ₁.val h; rw [c.μ₁.prop a₁] at this; exact this.symm)
  have hcard3 := c.three_le_card_U'
  have hc1 : c.U'.card - 1 ≤ (c.U'.erase (c.med a₂)).card := Finset.pred_card_le_card_erase
  have hc2 : (c.U'.erase (c.med a₂)).card - 1 ≤
      ((c.U'.erase (c.med a₂)).erase (c.w a₁)).card := Finset.pred_card_le_card_erase
  obtain ⟨u₀, hu₀_mem⟩ := Finset.card_pos.mp
    (show 0 < ((c.U'.erase (c.med a₂)).erase (c.w a₁)).card by omega)
  have hu₀_ne_w : u₀ ≠ c.w a₁ := Finset.ne_of_mem_erase hu₀_mem
  have hu₀_ne_med : u₀ ≠ c.med a₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu₀_mem)
  have hu₀U' : u₀ ∈ c.U' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₀_mem)
  obtain ⟨μ₀, hsplit⟩ := c.exists_isGPathSplit_of_four_or_six hU hu₀U'
  have hrk_a₁u₀_le : c.p.partnerRank a₁ u₀ ≤ 2 * m - 2 :=
    c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w
      (c.ne_of_U_R (c.mem_U'_iff.mp hu₀U').2 ha₁) hu₀_ne_w
  rcases c.obstruction_twoEdge hU hu₀U' ha₂ ha₁ hne_a.symm hne_m' hsplit hb₂₁ with
      ⟨hu₀a₂, _, ha₂_gain⟩ | ⟨_, _, heq_w⟩ | ⟨hgain, _⟩ | ⟨hge, _⟩
  · exfalso
    have ha₂p_le : c.p.partnerRank a₂ c.pariah ≤ 2 * m - 1 :=
      c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem ha₂)
    have ha₂u₀_ge : m ≤ c.p.partnerRank a₂ u₀ := by
      by_contra hlt; exact c.no_hk_UR hU hu₀U' ha₂ hu₀a₂ (by omega)
    exact hu₀_ne_med ((c.eq_med_iff a₂ u₀).mpr (by omega))
  · omega
  · omega
  · omega

/-- **Mutual-Cross Zero-`B` Theorem**:
Whenever `{μ₁ a₁, μ₁ a₂} ∈ H_{m-1}` is a mutual cross-edge between distinct `M₁`-edges, `a₂` ranks
**every** vertex of `c.U'` at `≥ m` (`B(a₂) = ∅`)! -/
theorem mutual_cross_zero_B (hU : c.U.card = 4 ∨ c.U.card = 6)
    {a₁ a₂ : Fin n} (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    (hb₁₂ : c.p.partnerRank (c.μ₁.val a₁) (c.μ₁.val a₂) ≤ m - 1)
    (hb₂₁ : c.p.partnerRank (c.μ₁.val a₂) (c.μ₁.val a₁) ≤ m - 1)
    {u₁ : Fin n} (hu₁ : u₁ ∈ c.U') :
    m ≤ c.p.partnerRank a₂ u₁ := by
  have hm4 := c.hm
  have hne_m' : a₂ ≠ c.μ₁.val a₁ := fun h ↦
    hne_m (by have := congrArg c.μ₁.val h; rw [c.μ₁.prop a₁] at this; exact this.symm)
  by_contra hlt
  have hau₁ : c.p.partnerRank a₂ u₁ ≤ m - 1 := by omega
  obtain ⟨_, _, hm_u₁a₂, _⟩ := c.eq_med_mate_of_rank_le_k hU ha₂ hu₁ hau₁
  obtain ⟨μ₀, hsplit⟩ := c.exists_isGPathSplit_of_four_or_six hU hu₁
  have hpos_a₂a₁ := c.p.partnerRank_pos a₂ a₁
  have ha₁_props : c.p.partnerRank u₁ a₁ ≤ m - 1 ∧ c.p.partnerRank a₁ u₁ = m := by
    rcases c.obstruction_twoEdge hU hu₁ ha₁ ha₂ hne_a hne_m hsplit hb₁₂ with
        ⟨hu₁a₁, _, ha₁_gain⟩ | ⟨_, _, heq⟩ | ⟨hgain, _⟩ | ⟨hge, _⟩
    · have ha₁p_le : c.p.partnerRank a₁ c.pariah ≤ 2 * m - 1 :=
        c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem ha₁)
      have ha₁u₁_ge : m ≤ c.p.partnerRank a₁ u₁ := by
        by_contra hlt'; exact c.no_hk_UR hU hu₁ ha₁ hu₁a₁ (by omega)
      exact ⟨hu₁a₁, by omega⟩
    · omega
    · omega
    · omega
  rcases ha₁_props with ⟨hu₁a₁, ha₁u₁_eq⟩
  have hpos_a₁b₁ := c.p.partnerRank_pos a₁ (c.μ₁.val a₁)
  have hrk_b₁_eq1 : c.p.partnerRank a₁ (c.μ₁.val a₁) = 1 := by
    rcases c.obstruction_oneEdge hU hu₁ ha₁ with ⟨_, hge, _⟩ | ⟨_, _, heq⟩ | ⟨hgain, _⟩ <;> omega
  have hpos_a₁a₂ := c.p.partnerRank_pos a₁ a₂
  have hrk_a₂_eq1 : c.p.partnerRank a₁ a₂ = 1 := by
    rcases c.obstruction_twoEdge hU hu₁ ha₂ ha₁ hne_a.symm hne_m' hsplit hb₂₁ with
        ⟨hge, _, _⟩ | ⟨_, _, heq⟩ | ⟨hgain, _⟩ | ⟨hge, _⟩ <;> omega
  exact hne_m' (c.p.partnerRank_injective a₁ (hrk_a₂_eq1.trans hrk_b₁_eq1.symm))

/-- **Master One-Sided Two-Edge Lemma**:
If `c.p.partnerRank (μ₁ a₁) (μ₁ a₂) ≤ m - 1` and `c.p.partnerRank a₂ u₁ ≤ m - 1` (`u₁ ∈ c.U'`),
then either `{μ₁ a₁, μ₁ a₂} ∈ H_{m-1}`, `{a₁, μ₁ a₂} ∈ H_{m-1}`, `u₁ = c.med a₁`, or
`μ₁ a₂ = c.med a₁`! -/
theorem master_oneSided_twoEdge (hU : c.U.card = 4 ∨ c.U.card = 6)
    {a₁ a₂ u₁ : Fin n} (ha₁ : a₁ ∈ c.R) (ha₂ : a₂ ∈ c.R)
    (hne_a : a₁ ≠ a₂) (hne_m : a₁ ≠ c.μ₁.val a₂)
    (hu₁ : u₁ ∈ c.U') (hau₁ : c.p.partnerRank a₂ u₁ ≤ m - 1)
    (hb₁₂ : c.p.partnerRank (c.μ₁.val a₁) (c.μ₁.val a₂) ≤ m - 1) :
    c.p.partnerRank (c.μ₁.val a₂) (c.μ₁.val a₁) ≤ m - 1 ∨
    (c.p.partnerRank a₁ (c.μ₁.val a₂) ≤ m - 1 ∧ c.p.partnerRank (c.μ₁.val a₂) a₁ ≤ m - 1) ∨
    (u₁ = c.med a₁ ∧ c.p.partnerRank u₁ a₁ ≤ m - 1 ∧ c.p.partnerRank a₁ c.pariah = 2 * m - 1) ∨
    (c.μ₁.val a₂ = c.med a₁ ∧ c.p.partnerRank (c.μ₁.val a₂) a₁ ≤ m - 1 ∧
      c.p.partnerRank a₁ c.pariah = 2 * m - 1) := by
  have hm4 := c.hm
  by_cases hb₂₁ : c.p.partnerRank (c.μ₁.val a₂) (c.μ₁.val a₁) ≤ m - 1
  · exact Or.inl hb₂₁
  · right
    by_cases ha₁b₂_hk :
        c.p.partnerRank a₁ (c.μ₁.val a₂) ≤ m - 1 ∧ c.p.partnerRank (c.μ₁.val a₂) a₁ ≤ m - 1
    · exact Or.inl ha₁b₂_hk
    · right
      obtain ⟨_, _, _, hb₂p_eq⟩ := c.eq_med_mate_of_rank_le_k hU ha₂ hu₁ hau₁
      have hb₁R : c.μ₁.val a₁ ∈ c.R := c.closed_R ha₁
      have hb₂R : c.μ₁.val a₂ ∈ c.R := c.closed_R ha₂
      have hb₂b₁_le : c.p.partnerRank (c.μ₁.val a₂) (c.μ₁.val a₁) ≤ 2 * m - 2 :=
        c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w
          (fun h ↦ hne_a (c.μ₁.val.injective h.symm).symm)
          (by rw [(c.eq_w_iff (c.μ₁.val a₂) c.pariah).mpr hb₂p_eq |>.symm]
              exact (c.ne_of_U_R c.pariah_mem hb₁R).symm)
      obtain ⟨μ₀, hsplit⟩ := c.exists_isGPathSplit_of_four_or_six hU hu₁
      have hpos_a₂a₁ := c.p.partnerRank_pos a₂ a₁
      rcases c.obstruction_twoEdge hU hu₁ ha₁ ha₂ hne_a hne_m hsplit hb₁₂ with
          ⟨hu₁a₁, _, ha₁_gain⟩ | ⟨_, _, heq⟩ | ⟨hgain, _⟩ | ⟨_, q, hbk⟩
      · left
        have ha₁p_le : c.p.partnerRank a₁ c.pariah ≤ 2 * m - 1 :=
          c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem ha₁)
        have ha₁u₁_ge : m ≤ c.p.partnerRank a₁ u₁ := by
          by_contra hlt; exact c.no_hk_UR hU hu₁ ha₁ hu₁a₁ (by omega)
        exact ⟨(c.eq_med_iff a₁ u₁).mpr (by omega), hu₁a₁, by omega⟩
      · omega
      · omega
      · right
        let μ := c.surgeryTwoEdge hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1
        change IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ (c.μ₁.val a₂) q at hbk
        rcases c.mem_R_or_U q with hqR | hqU
        · by_cases hqa₁ : q = a₁
          · rw [hqa₁] at hbk
            rcases hbk with ⟨_, _, hgb₂, hga₁⟩
            rw [c.surgeryTwoEdge_apply_mate₂ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1] at hgb₂
            rw [c.surgeryTwoEdge_apply_a₁ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1] at hga₁
            have hb₂a₁_le : c.p.partnerRank (c.μ₁.val a₂) a₁ ≤ m - 1 := by omega
            have ha₁b₂_ge : m ≤ c.p.partnerRank a₁ (c.μ₁.val a₂) := by
              by_contra hlt; exact ha₁b₂_hk ⟨by omega, hb₂a₁_le⟩
            have ha₁p_le : c.p.partnerRank a₁ c.pariah ≤ 2 * m - 1 :=
              c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem ha₁)
            exact ⟨(c.eq_med_iff a₁ (c.μ₁.val a₂)).mpr (by omega), hb₂a₁_le, by omega⟩
          · exfalso
            by_cases hqb₁ : q = c.μ₁.val a₁
            · rw [hqb₁] at hbk
              exact hbk.2.1 (c.surgeryTwoEdge_apply_mate₂ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1)
            · by_cases hqa₂ : q = a₂
              · rw [hqa₂] at hbk
                exact c.p.not_isKBlockingPair_of_le μ
                  (by rw [c.surgeryTwoEdge_apply_a₂ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1]; exact hau₁)
                  (c.μ₁.val a₂) hbk.symm
              · by_cases hqb₂ : q = c.μ₁.val a₂
                · rw [hqb₂] at hbk; exact ((SimpleGraph.top_adj _ _).1 hbk.1) rfl
                · exact c.p.not_isKBlockingPair_of_le μ
                    (by rw [c.surgeryTwoEdge_apply_R_other hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1
                          hqR hqa₁ hqb₁ hqa₂ hqb₂]
                        exact c.hμ₁_good q (c.mem_R_iff.mp hqR))
                    (c.μ₁.val a₂) hbk.symm
        · exfalso
          by_cases hqp : q = c.pariah
          · rw [hqp] at hbk
            rcases hbk with ⟨_, _, hgb₂, _⟩
            rw [c.surgeryTwoEdge_apply_mate₂ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1] at hgb₂
            omega
          · by_cases hqu₁ : q = u₁
            · rw [hqu₁] at hbk
              rcases hbk with ⟨_, _, hgb₂, hgu₁⟩
              rw [c.surgeryTwoEdge_apply_mate₂ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1] at hgb₂
              rw [c.surgeryTwoEdge_apply_u₁ hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1] at hgu₁
              have hle_u₁a₂ : c.p.partnerRank u₁ a₂ ≤ 2 * m - 2 :=
                c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w
                  (c.ne_of_U_R (c.mem_U'_iff.mp hu₁).2 ha₂).symm
                  (by rw [c.w_eq_pariah hu₁]; exact (c.ne_of_U_R c.pariah_mem ha₂).symm)
              exact c.no_hk_UR hU hu₁ hb₂R (by omega) (by omega)
            · have hq_er : q ∈ c.U'.erase u₁ := Finset.mem_erase.mpr ⟨hqu₁, c.mem_U'_iff.mpr ⟨hqp, hqU⟩⟩
              exact c.not_erase_blocks_R hU hsplit hq_er hb₂R
                (c.surgeryTwoEdge_apply_mem_erase hu₁ ha₁ ha₂ hne_a hne_m μ₀ hsplit.2.1 hq_er) hbk.symm

/-- **Existence of Mutual `H_{m-1}` Cross-Edges**:
When `c.U.card = 4` (any `m ≥ 4`) or `(c.U.card = 6 ∧ m = 6)`, `c.R` contains at least one mutual
`H_{m-1}` cross-edge `{b₁, b₂}` between distinct `M₁`-edges! -/
theorem exists_mutual_cross_Hk (hcase : c.U.card = 4 ∨ (c.U.card = 6 ∧ m = 6)) :
    ∃ b₁ ∈ c.R, ∃ b₂ ∈ c.R, b₁ ≠ b₂ ∧ b₁ ≠ c.μ₁.val b₂ ∧
      c.p.partnerRank b₁ b₂ ≤ m - 1 ∧ c.p.partnerRank b₂ b₁ ≤ m - 1 := by
  have hm4 := c.hm
  have hU : c.U.card = 4 ∨ c.U.card = 6 := hcase.imp id And.left
  by_contra hno_mut
  push Not at hno_mut
  let Out := fun x : Fin n ↦
    ((c.R.erase x).erase (c.μ₁.val x)).filter (fun y ↦ c.p.partnerRank x y ≤ m - 1)
  let B := fun x : Fin n ↦ c.U'.filter (fun u ↦ c.p.partnerRank x u ≤ m - 1)
  have hout_ge : ∀ x ∈ c.R, m - 3 ≤ (Out x).card ∧ (m - 3 = (Out x).card → 1 ≤ (B x).card) := by
    intro x hxR
    let TopK := (Finset.univ : Finset (Fin n)).filter (fun y ↦ c.p.partnerRank x y ≤ m - 1)
    have hcard_TopK : TopK.card = m - 1 := c.p.card_partnerRank_le x (by have := c.hn; omega)
    have hsub : TopK ⊆ insert (c.μ₁.val x) (Out x ∪ B x) := by
      intro y hy
      have hle : c.p.partnerRank x y ≤ m - 1 := (Finset.mem_filter.mp hy).2
      by_cases hym : y = c.μ₁.val x
      · exact Finset.mem_insert.mpr (Or.inl hym)
      · refine Finset.mem_insert.mpr (Or.inr ?_)
        rcases c.mem_R_or_U y with hyR | hyU
        · have hyx : y ≠ x := fun h ↦ by subst h; rw [c.p.partnerRank_self, c.hn] at hle; omega
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hym, Finset.mem_erase.mpr ⟨hyx, hyR⟩⟩, hle⟩))
        · have hyp : y ≠ c.pariah := fun h ↦ by subst h; have := c.not_rank_pariah_le_k hxR; omega
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨c.mem_U'_iff.mpr ⟨hyp, hyU⟩, hle⟩))
    have hcard_le := (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
    have hBx_le : (B x).card ≤ 1 := c.card_B_le_one hU hxR
    rw [hcard_TopK] at hcard_le
    exact ⟨by omega, fun heq ↦ by omega⟩
  let CrossPairs := (c.R ×ˢ c.R).filter (fun p ↦ p.2 ≠ p.1 ∧ p.2 ≠ c.μ₁.val p.1)
  let DirCross := CrossPairs.filter (fun p ↦ c.p.partnerRank p.1 p.2 ≤ m - 1)
  have hcard_CP : CrossPairs.card = c.R.card * (c.R.card - 2) := by
    have heq : CrossPairs = c.R.biUnion (fun x ↦
        ((c.R.erase x).erase (c.μ₁.val x)).image (fun y ↦ (x, y))) := by
      ext ⟨x, y⟩
      simp only [CrossPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxR, hyR⟩, hne1, hne2⟩
        exact ⟨x, hxR, y, ⟨hne2, hne1, hyR⟩, rfl, rfl⟩
      · rintro ⟨x', hx'R, y', ⟨hne2, hne1, hy'R⟩, rfl, rfl⟩
        exact ⟨⟨hx'R, hy'R⟩, hne1, hne2⟩
    rw [heq, Finset.card_biUnion]
    · have hterm : ∀ x ∈ c.R, (((c.R.erase x).erase (c.μ₁.val x)).image (fun y ↦ (x, y))).card =
          c.R.card - 2 := by
        intro x hxR
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
        have hmx_er : c.μ₁.val x ∈ c.R.erase x :=
          Finset.mem_erase.mpr ⟨(c.mem_R_iff.mp hxR), c.closed_R hxR⟩
        rw [Finset.card_erase_of_mem hmx_er, Finset.card_erase_of_mem hxR]
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj heq2).1.symm
  have hcard_DC : DirCross.card = ∑ x ∈ c.R, (Out x).card := by
    have heq : DirCross = c.R.biUnion (fun x ↦ (Out x).image (fun y ↦ (x, y))) := by
      ext ⟨x, y⟩
      simp only [DirCross, CrossPairs, Out, Finset.mem_filter, Finset.mem_product,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hxR, hyR⟩, hne1, hne2⟩, hle⟩
        exact ⟨x, hxR, y, ⟨⟨hne2, hne1, hyR⟩, hle⟩, rfl, rfl⟩
      · rintro ⟨x', hx'R, y', ⟨⟨hne2, hne1, hy'R⟩, hle⟩, rfl, rfl⟩
        exact ⟨⟨⟨hx'R, hy'R⟩, hne1, hne2⟩, hle⟩
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      exact Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj heq2).1.symm
  let SwapDC := DirCross.image Prod.swap
  have hcard_Swap : SwapDC.card = DirCross.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hSwap_sub : SwapDC ⊆ CrossPairs := by
    intro ⟨y, x⟩ hp
    obtain ⟨⟨x', y'⟩, hmem, heq⟩ := Finset.mem_image.mp hp
    dsimp only [Prod.swap] at heq
    rcases Prod.mk.inj heq with ⟨hy', hx'⟩
    rw [hy', hx'] at hmem
    obtain ⟨hprod, hne1, hne2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1
    obtain ⟨hx'R, hy'R⟩ := Finset.mem_product.mp hprod
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy'R, hx'R⟩, hne1.symm, fun h ↦ hne2 ?_⟩
    have := congrArg c.μ₁.val h; rw [c.μ₁.prop y] at this; exact this.symm
  have hdisj_DC : Disjoint DirCross SwapDC := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    obtain ⟨⟨x', y'⟩, h1', heq⟩ := Finset.mem_image.mp h2
    dsimp only [Prod.swap] at heq
    rcases Prod.mk.inj heq with ⟨hy', hx'⟩
    rw [hy', hx'] at h1'
    obtain ⟨hcp, hxy⟩ := Finset.mem_filter.mp h1
    obtain ⟨hprod, hne1, hne2⟩ := Finset.mem_filter.mp hcp
    obtain ⟨hxR, hyR⟩ := Finset.mem_product.mp hprod
    have hyx : c.p.partnerRank y x ≤ m - 1 := (Finset.mem_filter.mp h1').2
    have hne_m' : x ≠ c.μ₁.val y := fun h ↦ hne2 (by have := congrArg c.μ₁.val h; rw [c.μ₁.prop y] at this; exact this.symm)
    have hgt := hno_mut x hxR y hyR hne1.symm hne_m' hxy
    omega
  have hunion_sub : DirCross ∪ SwapDC ⊆ CrossPairs :=
    Finset.union_subset (Finset.filter_subset _ _) hSwap_sub
  have htwo_DC_le : 2 * DirCross.card ≤ CrossPairs.card := by
    have := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_DC, hcard_Swap] at this
    omega
  have hsum_aux : ∀ s : Finset (Fin n), (∀ z ∈ s, m - 3 ≤ (Out z).card) →
      s.card * (m - 3) ≤ ∑ z ∈ s, (Out z).card ∧
      (∑ z ∈ s, (Out z).card = s.card * (m - 3) → ∀ z ∈ s, m - 3 = (Out z).card) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.card_cons, Nat.add_one_mul]
      have h1 := hs a (Finset.mem_cons_self a s)
      obtain ⟨h2, h2_eq⟩ := ih (fun z hz ↦ hs z (Finset.mem_cons.mpr (Or.inr hz)))
      refine ⟨by omega, fun heq z hz ↦ ?_⟩
      rcases Finset.mem_cons.mp hz with rfl | hzs
      · omega
      · exact h2_eq (by omega) z hzs
  have hsum_ge : c.R.card * (m - 3) ≤ DirCross.card := by
    rw [hcard_DC]
    exact (hsum_aux c.R (fun x hx ↦ (hout_ge x hx).1)).1
  rcases hcase with hU4 | ⟨hU6, hm6⟩
  · -- `c.U.card = 4`: exact equality `CrossPairs.card = 2 * c.R.card * (m - 3)`!
    have hR_eq : c.R.card = 2 * m - 4 := by have := c.card_RU; omega
    have hCP_eq_two : CrossPairs.card = 2 * (c.R.card * (m - 3)) := by
      rw [hcard_CP, show c.R.card - 2 = 2 * (m - 3) by omega, Nat.mul_left_comm]
    have hDC_eq : DirCross.card = c.R.card * (m - 3) := by omega
    have hunion_eq : DirCross ∪ SwapDC = CrossPairs :=
      Finset.eq_of_subset_of_card_le hunion_sub
        (by rw [Finset.card_union_of_disjoint hdisj_DC, hcard_Swap]; omega)
    -- Every `x ∈ c.R` has `(Out x).card = m - 3`, hence `(B x)` nonempty!
    have hall_B : ∀ x ∈ c.R, ∃ u ∈ c.U', c.p.partnerRank x u ≤ m - 1 := by
      intro x hxR
      have hout_eq := (hsum_aux c.R (fun z hz ↦ (hout_ge z hz).1)).2 (by omega) x hxR
      obtain ⟨u, huB⟩ := Finset.card_pos.mp ((hout_ge x hxR).2 hout_eq)
      exact ⟨u, (Finset.mem_filter.mp huB).1, (Finset.mem_filter.mp huB).2⟩
    -- Hence for every `y ∈ c.R`, `c.med y ∈ c.U'` and `c.med y ≠ c.med (c.μ₁.val y)`!
    have hmed_props : ∀ y ∈ c.R, c.med y ∈ c.U' ∧ c.med y ≠ c.med (c.μ₁.val y) := by
      intro y hyR
      obtain ⟨u, huU', hle⟩ := hall_B (c.μ₁.val y) (c.closed_R hyR)
      obtain ⟨heq_u, huy_le, _, _⟩ := c.eq_med_mate_of_rank_le_k hU (c.closed_R hyR) huU' hle
      rw [c.μ₁.prop y] at heq_u huy_le
      obtain ⟨u', hu'U', hle'⟩ := hall_B y hyR
      obtain ⟨heq_u', _, hm_le_y, _⟩ := c.eq_med_mate_of_rank_le_k hU hyR hu'U' hle'
      refine ⟨heq_u ▸ huU', fun heq_m ↦ ?_⟩
      rw [heq_u, heq_m, ← heq_u'] at huy_le
      omega
    -- Every cross-arc `(x, y)` (`rk[x][y] ≤ m - 1`) forces `c.med y = c.med (c.μ₁.val x)`!
    have harc_med : ∀ x ∈ c.R, ∀ y ∈ c.R, y ≠ x → y ≠ c.μ₁.val x →
        c.p.partnerRank x y ≤ m - 1 → c.med y = c.med (c.μ₁.val x) := by
      intro x hxR y hyR hyx hym hxy
      let a₁ := c.μ₁.val x
      let a₂ := c.μ₁.val y
      have ha₁R : a₁ ∈ c.R := c.closed_R hxR
      have ha₂R : a₂ ∈ c.R := c.closed_R hyR
      have hbx : c.μ₁.val a₁ = x := c.μ₁.prop x
      have hby : c.μ₁.val a₂ = y := c.μ₁.prop y
      have hne_a : a₁ ≠ a₂ := fun h ↦ hyx (c.μ₁.val.injective h.symm)
      have hne_m : a₁ ≠ c.μ₁.val a₂ := by rw [hby]; intro h; exact hym h.symm
      obtain ⟨u₁, hu₁U', hau₁⟩ := hall_B a₂ ha₂R
      obtain ⟨hu₁_eq, _, _, _⟩ := c.eq_med_mate_of_rank_le_k hU ha₂R hu₁U' hau₁
      rw [hby] at hu₁_eq
      rcases c.master_oneSided_twoEdge hU ha₁R ha₂R hne_a hne_m hu₁U' hau₁
          (by rwa [hbx, hby]) with h1 | ⟨h2a, h2b⟩ | ⟨h3, _, _⟩ | ⟨h4, _, _⟩
      · rw [hbx, hby] at h1
        have hgt := hno_mut x hxR y hyR hyx.symm
          (fun h ↦ hym (by have := congrArg c.μ₁.val h; rw [c.μ₁.prop y] at this; exact this.symm)) hxy
        omega
      · rw [hby] at h2a h2b
        have ha₁_ne_y : a₁ ≠ y := by rwa [← hby]
        have ha₁_ne_my : a₁ ≠ c.μ₁.val y := by rw [← hby, c.μ₁.prop a₂]; exact hne_a
        have hgt := hno_mut a₁ ha₁R y hyR ha₁_ne_y ha₁_ne_my h2a
        omega
      · exact hu₁_eq.symm.trans h3
      · rw [hby] at h4
        exact absurd h4 (c.ne_of_U_R (c.mem_U'_iff.mp (hmed_props a₁ ha₁R).1).2 hyR).symm
    -- Every cross-pair `(x, y)` is a tournament edge (`rk[x][y] ≤ m - 1 ∨ rk[y][x] ≤ m - 1`)!
    have htour : ∀ x ∈ c.R, ∀ y ∈ c.R, y ≠ x → y ≠ c.μ₁.val x →
        c.p.partnerRank x y ≤ m - 1 ∨ c.p.partnerRank y x ≤ m - 1 := by
      intro x hxR y hyR hyx hym
      have hcp : (x, y) ∈ CrossPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxR, hyR⟩, hyx, hym⟩
      rw [← hunion_eq, Finset.mem_union] at hcp
      rcases hcp with h1 | h2
      · exact Or.inl (Finset.mem_filter.mp h1).2
      · obtain ⟨⟨y', x'⟩, h2', heq⟩ := Finset.mem_image.mp h2
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inr (Finset.mem_filter.mp h2').2
    -- Pick two distinct `M₁`-edges `{a₁, b₁}` and `{a₂, b₂}` (`c.R.card ≥ 4`):
    obtain ⟨b₁, hb₁R⟩ := Finset.card_pos.mp (show 0 < c.R.card by omega)
    let a₁ := c.μ₁.val b₁
    have ha₁R : a₁ ∈ c.R := c.closed_R hb₁R
    have hb₁a₁ : b₁ ≠ a₁ := (c.mem_R_iff.mp hb₁R).symm
    obtain ⟨b₂, hb₂_rem⟩ := Finset.card_pos.mp (show 0 < ((c.R.erase b₁).erase a₁).card by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb₁a₁.symm, ha₁R⟩),
        Finset.card_erase_of_mem hb₁R]; omega)
    have hb₂_ne_a₁ : b₂ ≠ a₁ := Finset.ne_of_mem_erase hb₂_rem
    have hb₂_ne_b₁ : b₂ ≠ b₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb₂_rem)
    have hb₂R : b₂ ∈ c.R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₂_rem)
    let a₂ := c.μ₁.val b₂
    have ha₂R : a₂ ∈ c.R := c.closed_R hb₂R
    have ha₂_ne_b₁ : a₂ ≠ b₁ := fun h ↦ hb₂_ne_a₁ (by have := congrArg c.μ₁.val h; rwa [c.μ₁.prop b₂] at this)
    have ha₂_ne_a₁ : a₂ ≠ a₁ := fun h ↦ hb₂_ne_b₁ (c.μ₁.val.injective h)
    rcases htour b₁ hb₁R b₂ hb₂R hb₂_ne_b₁ hb₂_ne_a₁ with hb₁₂ | hb₂₁
    · have hm1 : c.med b₂ = c.med a₁ := harc_med b₁ hb₁R b₂ hb₂R hb₂_ne_b₁ hb₂_ne_a₁ hb₁₂
      rcases htour b₁ hb₁R a₂ ha₂R ha₂_ne_b₁ ha₂_ne_a₁ with hb₁a₂ | ha₂b₁
      · have hm2 : c.med a₂ = c.med a₁ := harc_med b₁ hb₁R a₂ ha₂R ha₂_ne_b₁ ha₂_ne_a₁ hb₁a₂
        exact (hmed_props b₂ hb₂R).2 (hm1.trans hm2.symm)
      · have hm2 : c.med b₁ = c.med b₂ := by
          have := harc_med a₂ ha₂R b₁ hb₁R ha₂_ne_b₁.symm (by rw [c.μ₁.prop b₂]; exact hb₂_ne_b₁.symm) ha₂b₁
          rwa [c.μ₁.prop b₂] at this
        exact (hmed_props b₁ hb₁R).2 (hm2.trans hm1)
    · have hm1 : c.med b₁ = c.med a₂ := harc_med b₂ hb₂R b₁ hb₁R hb₂_ne_b₁.symm ha₂_ne_b₁.symm hb₂₁
      rcases htour b₂ hb₂R a₁ ha₁R hb₂_ne_a₁.symm ha₂_ne_a₁.symm with hb₂a₁ | ha₁b₂
      · have hm2 : c.med a₁ = c.med a₂ := harc_med b₂ hb₂R a₁ ha₁R hb₂_ne_a₁.symm ha₂_ne_a₁.symm hb₂a₁
        exact (hmed_props b₁ hb₁R).2 (hm1.trans hm2.symm)
      · have hm2 : c.med b₂ = c.med b₁ := by
          have := harc_med a₁ ha₁R b₂ hb₂R hb₂_ne_a₁ (by rw [c.μ₁.prop b₁]; exact hb₂_ne_b₁) ha₁b₂
          rwa [c.μ₁.prop b₁] at this
        exact (hmed_props b₂ hb₂R).2 (hm2.trans hm1)
  · -- `c.U.card = 6 ∧ m = 6`: `c.R.card = 6`, `2 * (6 * 3) = 36 ≤ 24`, contradiction!
    have hR6 : c.R.card = 6 := by have := c.card_RU; omega
    rw [hcard_CP, hR6] at htwo_DC_le
    rw [hR6, hm6] at hsum_ge
    omega

/-- Helper for `not_card_U_eq_m`: when `c.U'.card = m - 1` and `c.R.card = m`, no `μ₁`-invariant
`4`-element subset `Q ⊆ c.R` can have `∀ z ∈ Q, ∀ u ∈ c.U', m ≤ rk[z][u]`! -/
private lemma not_four_zero_B_of_card_U_eq_m (hU : c.U.card = 4 ∨ c.U.card = 6)
    (hU'_card : c.U'.card = m - 1) (hR_card : c.R.card = m)
    {Q : Finset (Fin n)} (hQ_sub_R : Q ⊆ c.R) (hcard_Q : Q.card = 4)
    (hQ_closed : ∀ z ∈ Q, c.μ₁.val z ∈ Q)
    (hzero_Q : ∀ z ∈ Q, ∀ u ∈ c.U', m ≤ c.p.partnerRank z u) :
    False := by
  have hm4 := c.hm
  have hcard3 := c.three_le_card_U'
  have hK4 : ∀ z ∈ Q, ∀ y ∈ c.R.erase z, c.p.partnerRank z y ≤ m - 1 := by
    intro z hzQ
    have hzR : z ∈ c.R := hQ_sub_R hzQ
    let TopK := (Finset.univ : Finset (Fin n)).filter (fun y ↦ c.p.partnerRank z y ≤ m - 1)
    have hcard_TopK : TopK.card = m - 1 := c.p.card_partnerRank_le z (by have := c.hn; omega)
    have hsub : TopK ⊆ c.R.erase z := by
      intro y hy
      have hle : c.p.partnerRank z y ≤ m - 1 := (Finset.mem_filter.mp hy).2
      rcases c.mem_R_or_U y with hyR | hyU
      · have hyz : y ≠ z := fun h ↦ by subst h; rw [c.p.partnerRank_self, c.hn] at hle; omega
        exact Finset.mem_erase.mpr ⟨hyz, hyR⟩
      · exfalso
        by_cases hyp : y = c.pariah
        · subst hyp; have := c.not_rank_pariah_le_k hzR; omega
        · have := hzero_Q z hzQ y (c.mem_U'_iff.mpr ⟨hyp, hyU⟩); omega
    have heq : TopK = c.R.erase z :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_TopK, Finset.card_erase_of_mem hzR, hR_card])
    intro y hy
    have hyTop : y ∈ TopK := by rwa [heq]
    exact (Finset.mem_filter.mp hyTop).2
  obtain ⟨z_max, hz_maxQ, hz_max_ge⟩ :=
    Q.exists_max_image (c.p.partnerRank c.pariah) (Finset.card_pos.mp (by omega))
  have hz_maxR : z_max ∈ c.R := hQ_sub_R hz_maxQ
  have hcard_Qz : (Q.erase z_max).card = 3 := by rw [Finset.card_erase_of_mem hz_maxQ, hcard_Q]
  obtain ⟨y_star, hy_starQz, hy_star_ge⟩ :=
    (Q.erase z_max).exists_max_image (c.p.partnerRank z_max) (Finset.card_pos.mp (by omega))
  have hy_star_ne : y_star ≠ z_max := Finset.ne_of_mem_erase hy_starQz
  have hy_starQ : y_star ∈ Q := Finset.mem_of_mem_erase hy_starQz
  have hy_starR : y_star ∈ c.R := hQ_sub_R hy_starQ
  have hrk_p_lt : c.p.partnerRank c.pariah y_star < c.p.partnerRank c.pariah z_max :=
    lt_of_le_of_ne (hz_max_ge y_star hy_starQ)
      (fun h ↦ hy_star_ne (c.p.partnerRank_injective c.pariah h))
  have hrk_ge3 : 3 ≤ c.p.partnerRank z_max y_star := by
    let Img := (Q.erase z_max).image (fun y ↦ c.p.partnerRank z_max y - 1)
    have hinj : Set.InjOn (fun y ↦ c.p.partnerRank z_max y - 1) ↑(Q.erase z_max) := by
      intro y₁ _ y₂ _ heq
      dsimp only at heq
      have hp1 := c.p.partnerRank_pos z_max y₁
      have hp2 := c.p.partnerRank_pos z_max y₂
      exact c.p.partnerRank_injective z_max (by omega)
    have hcard_Img : Img.card = 3 := by rw [Finset.card_image_of_injOn hinj, hcard_Qz]
    have hsub_Img : Img ⊆ Finset.range (c.p.partnerRank z_max y_star) := by
      intro r hr
      obtain ⟨y, hyQz, rfl⟩ := Finset.mem_image.mp hr
      have hp := c.p.partnerRank_pos z_max y
      have hle := hy_star_ge y hyQz
      exact Finset.mem_range.mpr (by omega)
    have := Finset.card_le_card hsub_Img
    rw [hcard_Img, Finset.card_range] at this
    omega
  have hall_bot : (∀ u ∈ c.U'.erase (c.med y_star), m + 2 ≤ c.p.partnerRank z_max u) ∧
      m + 2 ≤ c.p.partnerRank z_max c.pariah := by
    by_cases hym : y_star = c.μ₁.val z_max
    · refine ⟨fun u hu_er ↦ ?_, ?_⟩
      · have huU' : u ∈ c.U' := Finset.mem_of_mem_erase hu_er
        have hu_ne : u ≠ c.med y_star := Finset.ne_of_mem_erase hu_er
        rcases c.obstruction_oneEdge hU huU' hz_maxR with ⟨huy, _, hy_gain⟩ | ⟨h0, _, _⟩ | ⟨hgain, _⟩
        · exfalso
          rw [← hym] at huy hy_gain
          have hyp_le := c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem hy_starR)
          have hyu_ge : m ≤ c.p.partnerRank y_star u := by
            by_contra hlt; exact c.no_hk_UR hU huU' hy_starR huy (by omega)
          exact hu_ne ((c.eq_med_iff y_star u).mpr (by omega))
        · rw [← hym] at h0; omega
        · rw [← hym] at hgain; omega
      · have hc1 : c.U'.card - 1 ≤ (c.U'.erase (c.med z_max)).card := Finset.pred_card_le_card_erase
        have hc2 : (c.U'.erase (c.med z_max)).card - 1 ≤
            ((c.U'.erase (c.med z_max)).erase (c.w y_star)).card := Finset.pred_card_le_card_erase
        obtain ⟨u₀, hu₀_mem⟩ := Finset.card_pos.mp
          (show 0 < ((c.U'.erase (c.med z_max)).erase (c.w y_star)).card by omega)
        have hu₀_ne_w : u₀ ≠ c.w y_star := Finset.ne_of_mem_erase hu₀_mem
        have hu₀_ne_med : u₀ ≠ c.med z_max := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu₀_mem)
        have hu₀U' : u₀ ∈ c.U' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₀_mem)
        have hy_mate : c.μ₁.val y_star = z_max := by rw [hym, c.μ₁.prop z_max]
        rcases c.obstruction_oneEdge hU hu₀U' hy_starR with ⟨huz, _, hz_gain⟩ | ⟨_, _, heq_w⟩ | ⟨_, hgain_z⟩
        · exfalso
          rw [hy_mate] at huz hz_gain
          have hzp_le := c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem hz_maxR)
          have hzu_ge : m ≤ c.p.partnerRank z_max u₀ := by
            by_contra hlt; exact c.no_hk_UR hU hu₀U' hz_maxR huz (by omega)
          exact hu₀_ne_med ((c.eq_med_iff z_max u₀).mpr (by omega))
        · exact absurd ((c.eq_w_iff y_star u₀).mpr heq_w) hu₀_ne_w
        · rw [hy_mate] at hgain_z; omega
    · have hm_yQ : c.μ₁.val y_star ∈ Q := hQ_closed y_star hy_starQ
      have hm_zQ : c.μ₁.val z_max ∈ Q := hQ_closed z_max hz_maxQ
      have hm_ne : c.μ₁.val y_star ≠ c.μ₁.val z_max := fun h ↦ hy_star_ne (c.μ₁.val.injective h)
      have hhk1 : c.p.partnerRank (c.μ₁.val y_star) (c.μ₁.val z_max) ≤ m - 1 :=
        hK4 _ hm_yQ _ (Finset.mem_erase.mpr ⟨hm_ne.symm, hQ_sub_R hm_zQ⟩)
      have hhk2 : c.p.partnerRank (c.μ₁.val z_max) (c.μ₁.val y_star) ≤ m - 1 :=
        hK4 _ hm_zQ _ (Finset.mem_erase.mpr ⟨hm_ne, hQ_sub_R hm_yQ⟩)
      have hy_ne_mz : y_star ≠ c.μ₁.val z_max := hym
      have hz_ne_my : z_max ≠ c.μ₁.val y_star := fun h ↦
        hy_ne_mz (by have := congrArg c.μ₁.val h; rw [c.μ₁.prop y_star] at this; exact this.symm)
      refine ⟨fun u hu_er ↦ ?_, ?_⟩
      · have huU' : u ∈ c.U' := Finset.mem_of_mem_erase hu_er
        have hu_ne : u ≠ c.med y_star := Finset.ne_of_mem_erase hu_er
        obtain ⟨μ₀, hsplit⟩ := c.exists_isGPathSplit_of_four_or_six hU huU'
        rcases c.obstruction_twoEdge hU huU' hy_starR hz_maxR hy_star_ne hy_ne_mz hsplit hhk1 with
            ⟨huy, _, hy_gain⟩ | ⟨h0, _, _⟩ | ⟨hgain, _⟩ | ⟨hge, _⟩
        · exfalso
          have hyp_le := c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem hy_starR)
          have hyu_ge : m ≤ c.p.partnerRank y_star u := by
            by_contra hlt; exact c.no_hk_UR hU huU' hy_starR huy (by omega)
          exact hu_ne ((c.eq_med_iff y_star u).mpr (by omega))
        · omega
        · omega
        · omega
      · have hc1 : c.U'.card - 1 ≤ (c.U'.erase (c.med z_max)).card := Finset.pred_card_le_card_erase
        have hc2 : (c.U'.erase (c.med z_max)).card - 1 ≤
            ((c.U'.erase (c.med z_max)).erase (c.w y_star)).card := Finset.pred_card_le_card_erase
        obtain ⟨u₀, hu₀_mem⟩ := Finset.card_pos.mp
          (show 0 < ((c.U'.erase (c.med z_max)).erase (c.w y_star)).card by omega)
        have hu₀_ne_w : u₀ ≠ c.w y_star := Finset.ne_of_mem_erase hu₀_mem
        have hu₀_ne_med : u₀ ≠ c.med z_max := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu₀_mem)
        have hu₀U' : u₀ ∈ c.U' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₀_mem)
        obtain ⟨μ₀, hsplit⟩ := c.exists_isGPathSplit_of_four_or_six hU hu₀U'
        rcases c.obstruction_twoEdge hU hu₀U' hz_maxR hy_starR hy_star_ne.symm hz_ne_my hsplit hhk2 with
            ⟨huz, _, hz_gain⟩ | ⟨_, _, heq_w⟩ | ⟨_, hgain_z⟩ | ⟨hge, _⟩
        · exfalso
          have hzp_le := c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem hz_maxR)
          have hzu_ge : m ≤ c.p.partnerRank z_max u₀ := by
            by_contra hlt; exact c.no_hk_UR hU hu₀U' hz_maxR huz (by omega)
          exact hu₀_ne_med ((c.eq_med_iff z_max u₀).mpr (by omega))
        · exact absurd ((c.eq_w_iff y_star u₀).mpr heq_w) hu₀_ne_w
        · omega
        · omega
  let Bot := insert c.pariah (c.U'.erase (c.med y_star))
  have hp_not_er : c.pariah ∉ c.U'.erase (c.med y_star) := fun h ↦
    c.pariah_not_mem_U' (Finset.mem_of_mem_erase h)
  have hcard_Bot : m - 1 ≤ Bot.card := by
    rw [Finset.card_insert_of_notMem hp_not_er]
    have hc_er : c.U'.card - 1 ≤ (c.U'.erase (c.med y_star)).card := Finset.pred_card_le_card_erase
    omega
  let Tail := (Finset.univ : Finset (Fin n)).filter
    (fun v ↦ m + 2 ≤ c.p.partnerRank z_max v ∧ c.p.partnerRank z_max v ≤ 2 * m - 1)
  have hBot_sub : Bot ⊆ Tail := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv_er
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_bot.2,
        c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem hz_maxR)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_bot.1 v hv_er,
        c.partnerRank_le_two_m_sub_one_of_ne
          (c.ne_of_U_R (c.mem_U'_iff.mp (Finset.mem_of_mem_erase hv_er)).2 hz_maxR)⟩
  let TopAll := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c.p.partnerRank z_max v ≤ 2 * m - 1)
  let TopMid := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c.p.partnerRank z_max v ≤ m + 1)
  have hMid_sub : TopMid ⊆ TopAll := by
    intro v hv; simp only [TopMid, TopAll, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega
  have hTail_eq : Tail = TopAll \ TopMid := by
    ext v; simp only [Tail, TopAll, TopMid, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hcard_Tail : Tail.card = m - 2 := by
    rw [hTail_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hMid_sub,
      c.p.card_partnerRank_le z_max (by have := c.hn; omega),
      c.p.card_partnerRank_le z_max (by have := c.hn; omega)]
    omega
  have := Finset.card_le_card hBot_sub
  omega

/-- **Unified Elimination of `|U'| = m - 1` (`(m = 4, |U| = 4)` and `(m = 6, |U| = 6)`)**:
When `c.U.card = m` (`m ∈ {4, 6}`), a mutual `H_{m-1}` cross-edge forces its `4`-element `M₁`-pair
set `Q` to have `B = ∅` and hence form a `K_4`-clique in `H_{m-1}`, whose `pariah`-last vertex
`z_max` needs `m - 1` slots inside `{m + 2, ..., 2m - 1}` (`m - 2` slots)! -/
theorem not_card_U_eq_m (hm_case : (m = 4 ∧ c.U.card = 4) ∨ (m = 6 ∧ c.U.card = 6)) :
    False := by
  have hm4 := c.hm
  have hU : c.U.card = 4 ∨ c.U.card = 6 := hm_case.imp And.right And.right
  have hcase_cross : c.U.card = 4 ∨ (c.U.card = 6 ∧ m = 6) :=
    hm_case.imp And.right (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)
  have hU'_card : c.U'.card = m - 1 := by
    unfold U'; rw [Finset.card_erase_of_mem c.pariah_mem]; rcases hm_case with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hR_card : c.R.card = m := by
    have := c.card_RU; rcases hm_case with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  obtain ⟨b₁, hb₁R, b₂, hb₂R, hb₁₂_ne, hb₁_ne_a₂, hb₁₂, hb₂₁⟩ :=
    c.exists_mutual_cross_Hk hcase_cross
  set a₁ := c.μ₁.val b₁
  set a₂ := c.μ₁.val b₂
  have hb₁_eq : c.μ₁.val a₁ = b₁ := c.μ₁.prop b₁
  have hb₂_eq : c.μ₁.val a₂ = b₂ := c.μ₁.prop b₂
  have ha₁R : a₁ ∈ c.R := c.closed_R hb₁R
  have ha₂R : a₂ ∈ c.R := c.closed_R hb₂R
  have hab₁ : a₁ ≠ b₁ := c.mem_R_iff.mp hb₁R
  have hab₂ : a₂ ≠ b₂ := c.mem_R_iff.mp hb₂R
  have hne_a : a₁ ≠ a₂ := fun h ↦ hb₁₂_ne (c.μ₁.val.injective h)
  have ha₁_ne_b₂ : a₁ ≠ b₂ := fun h ↦
    hb₁_ne_a₂ (by have := congrArg c.μ₁.val h; rw [c.μ₁.prop b₁] at this; exact this)
  have hne_m : a₁ ≠ c.μ₁.val a₂ := by rwa [hb₂_eq]
  have ha₂_ne_m : a₂ ≠ c.μ₁.val a₁ := by rw [hb₁_eq]; exact hb₁_ne_a₂.symm
  have ha₁₂ : c.p.partnerRank a₁ a₂ ≤ m - 1 :=
    c.mutual_cross_mate hU ha₁R ha₂R hne_a hne_m (by rwa [hb₁_eq, hb₂_eq]) (by rwa [hb₁_eq, hb₂_eq])
  have ha₂₁ : c.p.partnerRank a₂ a₁ ≤ m - 1 :=
    c.mutual_cross_mate hU ha₂R ha₁R hne_a.symm ha₂_ne_m (by rwa [hb₂_eq, hb₁_eq]) (by rwa [hb₁_eq, hb₂_eq])
  refine c.not_four_zero_B_of_card_U_eq_m hU hU'_card hR_card (Q := {a₁, b₁, a₂, b₂}) ?_ ?_ ?_ ?_
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · simp [hab₁, hne_a, ha₁_ne_b₂, hb₁_ne_a₂, hb₁₂_ne, hab₂]
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl hb₁_eq)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr hb₂_eq))
    · exact Or.inr (Or.inr (Or.inl rfl))
  · intro z hz u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact c.mutual_cross_zero_B hU ha₂R ha₁R hne_a.symm ha₂_ne_m
        (by rwa [hb₂_eq, hb₁_eq]) (by rwa [hb₁_eq, hb₂_eq]) hu
    · exact c.mutual_cross_zero_B hU hb₂R hb₁R hb₁₂_ne.symm ha₁_ne_b₂.symm
        (by dsimp [a₁, a₂] at ha₂₁; exact ha₂₁) (by dsimp [a₁, a₂] at ha₁₂; exact ha₁₂) hu
    · exact c.mutual_cross_zero_B hU ha₁R ha₂R hne_a hne_m
        (by rwa [hb₁_eq, hb₂_eq]) (by rwa [hb₂_eq, hb₁_eq]) hu
    · exact c.mutual_cross_zero_B hU hb₁R hb₂R hb₁₂_ne hb₁_ne_a₂
        (by dsimp [a₁, a₂] at ha₁₂; exact ha₁₂) (by dsimp [a₁, a₂] at ha₂₁; exact ha₂₁) hu

include c in
/-- **Complete Elimination of `m = 4` (`K(8) = 3`)**: No `EvenCounterexampleCtx 8 4` exists! -/
theorem not_evenCounterexample_four (hm4 : m = 4) : False := by
  have hle5 : c.U.card ≤ 5 := by have := c.card_U_le_m_add_one; omega
  have hge4 := c.four_le_card_U
  obtain ⟨r, hr⟩ := c.even_U
  have hU4 : c.U.card = 4 := by omega
  exact c.not_card_U_eq_m (Or.inl ⟨hm4, hU4⟩)

/-! ### 5. Unified `H_{m-1}`-Edge Obstruction and Complete Elimination of `m = 5` (`K(9) = K(10) = 4`) -/

/-- **Unified `H_{m-1}`-Edge Obstruction (`obstruction_adjHk`)**:
For **any** mutual `H_{m-1}`-edge `{x, y}` inside `c.R` (whether `y = μ₁ x` is `x`'s `M₁`-mate or a
mutual cross-edge `{x, y}`), every `u₁ ∈ c.U'` satisfies the exact 3-way obstruction of
`obstruction_oneEdge`! -/
theorem obstruction_adjHk (hU : c.U.card = 4 ∨ c.U.card = 6)
    {x y u₁ : Fin n} (hxR : x ∈ c.R) (hyR : y ∈ c.R) (hxy_ne : x ≠ y)
    (hxy_hk : c.p.partnerRank x y ≤ m - 1) (hyx_hk : c.p.partnerRank y x ≤ m - 1)
    (hu₁ : u₁ ∈ c.U') :
    (c.p.partnerRank u₁ y ≤ m - 1 ∧
      m ≤ c.p.partnerRank u₁ x ∧
      c.p.partnerRank y u₁ + (m - 1) ≤ c.p.partnerRank y c.pariah) ∨
    (c.p.partnerRank c.pariah x + (m - 1) ≤ c.p.partnerRank c.pariah y ∧
      c.p.partnerRank x c.pariah = m ∧
      c.p.partnerRank x u₁ = 2 * m - 1) ∨
    (c.p.partnerRank x y + (m - 1) ≤ c.p.partnerRank x u₁ ∧
      c.p.partnerRank y x + (m - 1) ≤ c.p.partnerRank y c.pariah) := by
  have hm4 := c.hm
  by_cases hym : y = c.μ₁.val x
  · subst hym
    exact c.obstruction_oneEdge hU hu₁ hxR
  · have hmxR : c.μ₁.val x ∈ c.R := c.closed_R hxR
    have hmyR : c.μ₁.val y ∈ c.R := c.closed_R hyR
    have hm_ne : c.μ₁.val x ≠ c.μ₁.val y := fun h ↦ hxy_ne (c.μ₁.val.injective h)
    have hmx_ne_y : c.μ₁.val x ≠ c.μ₁.val (c.μ₁.val y) := by
      rw [c.μ₁.prop y]; exact fun h ↦ hym h.symm
    have hmxy : c.p.partnerRank (c.μ₁.val x) (c.μ₁.val y) ≤ m - 1 :=
      c.mutual_cross_mate hU hmxR hmyR hm_ne hmx_ne_y
        (by rwa [c.μ₁.prop x, c.μ₁.prop y]) (by rwa [c.μ₁.prop y, c.μ₁.prop x])
    have hmy_ne_x : c.μ₁.val y ≠ c.μ₁.val (c.μ₁.val x) := by
      rw [c.μ₁.prop x]
      exact fun h ↦ hym (by have := congrArg c.μ₁.val h; rwa [c.μ₁.prop y] at this)
    have hmyx : c.p.partnerRank (c.μ₁.val y) (c.μ₁.val x) ≤ m - 1 :=
      c.mutual_cross_mate hU hmyR hmxR hm_ne.symm hmy_ne_x
        (by rwa [c.μ₁.prop y, c.μ₁.prop x]) (by rwa [c.μ₁.prop x, c.μ₁.prop y])
    obtain ⟨μ₀, hsplit⟩ := c.exists_isGPathSplit_of_four_or_six hU hu₁
    rcases c.obstruction_twoEdge hU hu₁ hyR hxR hxy_ne.symm hym hsplit hmyx with
        h1 | h2 | h3 | ⟨hge, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · omega

/-- **Rank-1 Uniqueness Lemma (`rk_eq_one_of_mem_A_med_adjHk`)**:
Whenever `b ∈ c.R` has `u_* ∈ c.U'` with `rk[u_*][b] ≤ m - 1`, `rk[b][u_*] = m`, and
`rk[b][pariah] = 2 * m - 1`, **every** `H_{m-1}`-neighbour `x ∈ c.R` of `b` satisfies
`c.p.partnerRank b x = 1`! -/
lemma rk_eq_one_of_mem_A_med_adjHk (hU : c.U.card = 4 ∨ c.U.card = 6)
    {b x u_star : Fin n} (hbR : b ∈ c.R) (hxR : x ∈ c.R) (hbx_ne : b ≠ x)
    (hbx_hk : c.p.partnerRank b x ≤ m - 1) (hxb_hk : c.p.partnerRank x b ≤ m - 1)
    (hu_star : u_star ∈ c.U') (hub : c.p.partnerRank u_star b ≤ m - 1)
    (hbu : c.p.partnerRank b u_star = m) (hbp : c.p.partnerRank b c.pariah = 2 * m - 1) :
    c.p.partnerRank b x = 1 := by
  have hm4 := c.hm
  have hpos := c.p.partnerRank_pos b x
  rcases c.obstruction_adjHk hU hbR hxR hbx_ne hbx_hk hxb_hk hu_star with
      ⟨_, hge, _⟩ | ⟨_, hp_eq, _⟩ | ⟨hgain, _⟩ <;> omega

/-- **Universal `P_3` Degree-Bound Theorem (`not_p3_rank_ge_m_sub_two_in_zeroR`)**:
When `c.U.card = 4`, no vertex `a ∈ ZeroR` can have an `H_{m-1}`-neighbour `b ∈ c.R` at rank
`m - 2 ≤ rk[a][b]` if `b` also has a second `H_{m-1}`-neighbour `t ≠ a`! -/
theorem not_p3_rank_ge_m_sub_two_in_zeroR (hU4 : c.U.card = 4)
    {a b t : Fin n} (haR : a ∈ c.R) (hbR : b ∈ c.R) (htR : t ∈ c.R)
    (hab_ne : a ≠ b) (hbt_ne : b ≠ t) (hat_ne : a ≠ t)
    (ha_zero : ∀ u ∈ c.U', m ≤ c.p.partnerRank a u)
    (hab_hk : c.p.partnerRank a b ≤ m - 1) (hba_hk : c.p.partnerRank b a ≤ m - 1)
    (hbt_hk : c.p.partnerRank b t ≤ m - 1) (htb_hk : c.p.partnerRank t b ≤ m - 1)
    (hab_ge : m - 2 ≤ c.p.partnerRank a b) :
    False := by
  have hm4 := c.hm
  have hU : c.U.card = 4 ∨ c.U.card = 6 := Or.inl hU4
  have hU'3 : c.U'.card = 3 := by
    unfold U'; rw [Finset.card_erase_of_mem c.pariah_mem]; omega
  -- Step A: `2 * m - 3 ≤ rk[a][pariah]`
  have hap_ge : 2 * m - 3 ≤ c.p.partnerRank a c.pariah := by
    have hc1 : c.U'.card - 1 ≤ (c.U'.erase (c.med a)).card := Finset.pred_card_le_card_erase
    have hc2 : (c.U'.erase (c.med a)).card - 1 ≤
        ((c.U'.erase (c.med a)).erase (c.w b)).card := Finset.pred_card_le_card_erase
    obtain ⟨u₀, hu₀_mem⟩ := Finset.card_pos.mp
      (show 0 < ((c.U'.erase (c.med a)).erase (c.w b)).card by omega)
    have hu₀_ne_wb : u₀ ≠ c.w b := Finset.ne_of_mem_erase hu₀_mem
    have hu₀_ne_ma : u₀ ≠ c.med a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu₀_mem)
    have hu₀U' : u₀ ∈ c.U' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₀_mem)
    rcases c.obstruction_adjHk hU hbR haR hab_ne.symm hba_hk hab_hk hu₀U' with
        ⟨_, _, ha_gain⟩ | ⟨_, _, hwb⟩ | ⟨_, ha_gain⟩
    · exfalso
      have hap_le := c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem haR)
      have hau_ge := ha_zero u₀ hu₀U'
      exact hu₀_ne_ma ((c.eq_med_iff a u₀).mpr (by omega))
    · exact absurd ((c.eq_w_iff b u₀).mpr hwb) hu₀_ne_wb
    · omega
  -- Step B: `∀ u ∈ c.U'.erase (c.med b), 2 * m - 3 ≤ rk[a][u]`
  have hau_ge : ∀ u ∈ c.U'.erase (c.med b), 2 * m - 3 ≤ c.p.partnerRank a u := by
    intro u hu_er
    have hu_ne : u ≠ c.med b := Finset.ne_of_mem_erase hu_er
    have huU' : u ∈ c.U' := Finset.mem_of_mem_erase hu_er
    rcases c.obstruction_adjHk hU haR hbR hab_ne hab_hk hba_hk huU' with
        ⟨hub, _, hb_gain⟩ | ⟨_, _, hwa⟩ | ⟨hgain, _⟩
    · exfalso
      have hbp_le := c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem hbR)
      have hbu_ge : m ≤ c.p.partnerRank b u := by
        by_contra hlt; exact c.no_hk_UR hU huU' hbR hub (by omega)
      exact hu_ne ((c.eq_med_iff b u).mpr (by omega))
    · omega
    · omega
  -- Step C: `Tail := {v | 2*m - 3 ≤ rk[a][v] ≤ 2*m - 1}` has card `3`, forcing `c.med b ∈ c.U'`!
  let Tail := (Finset.univ : Finset (Fin n)).filter
    (fun v ↦ 2 * m - 3 ≤ c.p.partnerRank a v ∧ c.p.partnerRank a v ≤ 2 * m - 1)
  let TopAll := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c.p.partnerRank a v ≤ 2 * m - 1)
  let TopMid := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c.p.partnerRank a v ≤ 2 * m - 4)
  have hMid_sub : TopMid ⊆ TopAll := by
    intro v hv; simp only [TopMid, TopAll, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega
  have hTail_eq : Tail = TopAll \ TopMid := by
    ext v; simp only [Tail, TopAll, TopMid, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hcard_Tail : Tail.card = 3 := by
    rw [hTail_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hMid_sub,
      c.p.card_partnerRank_le a (by have := c.hn; omega),
      c.p.card_partnerRank_le a (by have := c.hn; omega)]
    omega
  let Bot := insert c.pariah (c.U'.erase (c.med b))
  have hp_not_er : c.pariah ∉ c.U'.erase (c.med b) := fun h ↦
    c.pariah_not_mem_U' (Finset.mem_of_mem_erase h)
  have hBot_sub : Bot ⊆ Tail := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv_er
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hap_ge,
        c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem haR)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau_ge v hv_er,
        c.partnerRank_le_two_m_sub_one_of_ne
          (c.ne_of_U_R (c.mem_U'_iff.mp (Finset.mem_of_mem_erase hv_er)).2 haR)⟩
  have hmed_mem : c.med b ∈ c.U' := by
    by_contra hnot
    have hcard_Bot : Bot.card = 4 := by
      rw [Finset.card_insert_of_notMem hp_not_er, Finset.erase_eq_of_notMem hnot, hU'3]
    have := Finset.card_le_card hBot_sub
    omega
  have hcard_Bot : Bot.card = 3 := by
    rw [Finset.card_insert_of_notMem hp_not_er, Finset.card_erase_of_mem hmed_mem, hU'3]
  have hBot_eq : Bot = Tail :=
    Finset.eq_of_subset_of_card_le hBot_sub (by omega)
  have hmed_not_Tail : c.med b ∉ Tail := by
    rw [← hBot_eq]
    intro hm
    rcases Finset.mem_insert.mp hm with heq | her
    · exact (c.mem_U'_iff.mp hmed_mem).1 heq
    · exact Finset.notMem_erase _ _ her
  have ha_med_le : c.p.partnerRank a (c.med b) ≤ 2 * m - 4 := by
    have hle := c.partnerRank_le_two_m_sub_one_of_ne
      (c.ne_of_U_R (c.mem_U'_iff.mp hmed_mem).2 haR)
    by_contra hgt
    exact hmed_not_Tail (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hle⟩)
  -- Step D: Apply `obstruction_adjHk` at `c.med b` to force `b ∈ A(c.med b)` and `rk[b][pariah] = 2*m - 1`,
  -- then apply `rk_eq_one_of_mem_A_med_adjHk` to `(b, a)` and `(b, t)`!
  have hb_props : c.p.partnerRank (c.med b) b ≤ m - 1 ∧
      c.p.partnerRank b c.pariah = 2 * m - 1 := by
    rcases c.obstruction_adjHk hU haR hbR hab_ne hab_hk hba_hk hmed_mem with
        ⟨hub, _, hb_gain⟩ | ⟨_, _, hwa⟩ | ⟨hgain, _⟩
    · have hbu_eq := c.partnerRank_med b
      have hbp_le := c.partnerRank_le_two_m_sub_one_of_ne (c.ne_of_U_R c.pariah_mem hbR)
      exact ⟨hub, by omega⟩
    · omega
    · omega
  have hrk_ba : c.p.partnerRank b a = 1 :=
    c.rk_eq_one_of_mem_A_med_adjHk hU hbR haR hab_ne.symm hba_hk hab_hk hmed_mem
      hb_props.1 (c.partnerRank_med b) hb_props.2
  have hrk_bt : c.p.partnerRank b t = 1 :=
    c.rk_eq_one_of_mem_A_med_adjHk hU hbR htR hbt_ne hbt_hk htb_hk hmed_mem
      hb_props.1 (c.partnerRank_med b) hb_props.2
  exact hat_ne (c.p.partnerRank_injective b (hrk_ba.trans hrk_bt.symm))

/-- **No Double-Arc to a `GoodR` Pair (`not_double_arc_to_good_pair`)**:
If both endpoints `g₁` and `μ₁ g₁` of an `M₁`-edge rank some vertex of `c.U'` at `≤ m - 1`, no
`b₁ ∈ c.R` on another `M₁`-edge can rank **both** `g₁` and `μ₁ g₁` at `≤ m - 1`! -/
theorem not_double_arc_to_good_pair (hU : c.U.card = 4 ∨ c.U.card = 6)
    {b₁ g₁ u₁ u₂ : Fin n} (hb₁R : b₁ ∈ c.R) (hg₁R : g₁ ∈ c.R)
    (hne_bg : b₁ ≠ g₁) (hne_bmg : b₁ ≠ c.μ₁.val g₁)
    (hu₁ : u₁ ∈ c.U') (hgood₁ : c.p.partnerRank g₁ u₁ ≤ m - 1)
    (hu₂ : u₂ ∈ c.U') (hgood₂ : c.p.partnerRank (c.μ₁.val g₁) u₂ ≤ m - 1)
    (harc₁ : c.p.partnerRank b₁ g₁ ≤ m - 1)
    (harc₂ : c.p.partnerRank b₁ (c.μ₁.val g₁) ≤ m - 1) :
    False := by
  have hm4 := c.hm
  set a₁ := c.μ₁.val b₁
  set g₂ := c.μ₁.val g₁
  have ha₁R : a₁ ∈ c.R := c.closed_R hb₁R
  have hg₂R : g₂ ∈ c.R := c.closed_R hg₁R
  have hb₁_eq : c.μ₁.val a₁ = b₁ := c.μ₁.prop b₁
  have hg₁_eq : c.μ₁.val g₂ = g₁ := c.μ₁.prop g₁
  have ha₁_ne_g₁ : a₁ ≠ g₁ := fun h ↦
    hne_bmg (by have := congrArg c.μ₁.val h; rw [c.μ₁.prop b₁] at this; exact this)
  have ha₁_ne_g₂ : a₁ ≠ g₂ := fun h ↦ hne_bg (c.μ₁.val.injective h)
  obtain ⟨_, hg₂A, _, _⟩ := c.eq_med_mate_of_rank_le_k hU hg₁R hu₁ hgood₁
  change c.p.partnerRank u₁ g₂ ≤ m - 1 at hg₂A
  obtain ⟨_, _, hg₂_ge, _⟩ := c.eq_med_mate_of_rank_le_k hU hg₂R hu₂ hgood₂
  have hu₁₂_ne : u₁ ≠ u₂ := fun h ↦ by subst h; omega
  -- Apply `master_oneSided_twoEdge` to `(a₁, g₁, u₁)` (`b₁ → g₂`):
  have hmed₁ : c.med a₁ = u₁ ∨ c.med a₁ = g₂ := by
    rcases c.master_oneSided_twoEdge hU ha₁R hg₁R ha₁_ne_g₁ ha₁_ne_g₂ hu₁ hgood₁
        (by rw [hb₁_eq]; exact harc₂) with hmut | ⟨hm1, hm2⟩ | ⟨heq, _, _⟩ | ⟨heq, _, _⟩
    · exfalso
      have := c.mutual_cross_zero_B hU ha₁R hg₁R ha₁_ne_g₁ ha₁_ne_g₂
        (by rw [hb₁_eq]; exact harc₂) hmut hu₁
      omega
    · exfalso
      have hb₁_ne_mg₁ : b₁ ≠ c.μ₁.val g₁ := hne_bmg
      have := c.mutual_cross_zero_B hU hb₁R hg₁R hne_bg hb₁_ne_mg₁ hm1 hm2 hu₁
      omega
    · exact Or.inl heq.symm
    · exact Or.inr heq.symm
  -- Apply `master_oneSided_twoEdge` to `(a₁, g₂, u₂)` (`b₁ → g₁`):
  have ha₁_ne_mg₂ : a₁ ≠ c.μ₁.val g₂ := by rw [hg₁_eq]; exact ha₁_ne_g₁
  have hmed₂ : c.med a₁ = u₂ ∨ c.med a₁ = g₁ := by
    rcases c.master_oneSided_twoEdge hU ha₁R hg₂R ha₁_ne_g₂ ha₁_ne_mg₂ hu₂ hgood₂
        (by rw [hb₁_eq, hg₁_eq]; exact harc₁) with hmut | ⟨hm1, hm2⟩ | ⟨heq, _, _⟩ | ⟨heq, _, _⟩
    · exfalso
      have := c.mutual_cross_zero_B hU ha₁R hg₂R ha₁_ne_g₂ ha₁_ne_mg₂
        (by rw [hb₁_eq, hg₁_eq]; exact harc₁) hmut hu₂
      omega
    · exfalso
      have hb₁_ne_mg₂ : b₁ ≠ c.μ₁.val g₂ := by rw [hg₁_eq]; exact hne_bg
      have := c.mutual_cross_zero_B hU hb₁R hg₂R hne_bmg hb₁_ne_mg₂
        (by rw [hg₁_eq] at hm1 ⊢; exact hm1) (by rw [hg₁_eq] at hm2 ⊢; exact hm2) hu₂
      omega
    · exact Or.inl heq.symm
    · rw [hg₁_eq] at heq; exact Or.inr heq.symm
  rcases hmed₁ with h1 | h1 <;> rcases hmed₂ with h2 | h2
  · exact hu₁₂_ne (h1.symm.trans h2)
  · exact c.ne_of_U_R (c.mem_U'_iff.mp hu₁).2 hg₁R (h1.symm.trans h2)
  · exact c.ne_of_U_R (c.mem_U'_iff.mp hu₂).2 hg₂R (h2.symm.trans h1)
  · exact (c.mem_R_iff.mp hg₁R) (h1.symm.trans h2)

/-- Helper for `not_card_U_four_of_five` with opaque `Q ⊆ c.R` so `Finset` operations never unfold
a literal `{a₁, b₁, a₂, b₂}` expression. -/
private lemma not_four_cycle_zero_B_of_five (_hm5 : m = 5) (hU4 : c.U.card = 4)
    {Q : Finset (Fin n)} (hQ_sub : Q ⊆ c.R) (hcard_Q : Q.card = 4)
    (hQ_closed : ∀ z ∈ Q, c.μ₁.val z ∈ Q)
    (hzero_Q : ∀ z ∈ Q, ∀ u ∈ c.U', m ≤ c.p.partnerRank z u)
    (hQ_deg2 : ∀ z ∈ Q, ∃ y₁ ∈ Q, ∃ y₂ ∈ Q, y₁ ≠ z ∧ y₂ ≠ z ∧ y₁ ≠ y₂ ∧
      c.p.partnerRank z y₁ ≤ m - 1 ∧ c.p.partnerRank y₁ z ≤ m - 1 ∧
      c.p.partnerRank z y₂ ≤ m - 1 ∧ c.p.partnerRank y₂ z ≤ m - 1)
    {x₀ x₁ : Fin n} (hx₀Q : x₀ ∈ Q) (hx₁Q : x₁ ∈ Q) (hx₀₁_ne : x₀ ≠ x₁)
    (hx₀_miss : ∃ z₀ ∈ Q.erase x₀, m ≤ c.p.partnerRank x₀ z₀)
    (hx₁_miss : ∃ z₁ ∈ Q.erase x₁, m ≤ c.p.partnerRank x₁ z₁) :
    False := by
  have hm4 := c.hm
  have hU : c.U.card = 4 ∨ c.U.card = 6 := Or.inl hU4
  have hR6 : c.R.card = 6 := by have := c.card_RU; omega
  have kill_deg3 : ∀ z ∈ Q, ∀ S : Finset (Fin n), S ⊆ c.R.erase z → 3 ≤ S.card →
      (∀ y ∈ S, c.p.partnerRank z y ≤ m - 1 ∧ c.p.partnerRank y z ≤ m - 1 ∧
        ∃ t ∈ c.R, t ≠ y ∧ t ≠ z ∧ c.p.partnerRank y t ≤ m - 1 ∧ c.p.partnerRank t y ≤ m - 1) →
      False := by
    intro z hzQ S hS_sub hS3 hall_S
    obtain ⟨b, hbS, hb_max⟩ := S.exists_max_image (c.p.partnerRank z) (Finset.card_pos.mp (by omega))
    have hb_ne : z ≠ b := (Finset.ne_of_mem_erase (hS_sub hbS)).symm
    have hbR : b ∈ c.R := Finset.mem_of_mem_erase (hS_sub hbS)
    have hrk_ge3 : 3 ≤ c.p.partnerRank z b := by
      let Img := S.image (fun y ↦ c.p.partnerRank z y - 1)
      have hinj : Set.InjOn (fun y ↦ c.p.partnerRank z y - 1) ↑S := by
        intro y₁ _ y₂ _ heq; dsimp only at heq
        have hp1 := c.p.partnerRank_pos z y₁; have hp2 := c.p.partnerRank_pos z y₂
        exact c.p.partnerRank_injective z (by omega)
      have hcard_Img : 3 ≤ Img.card := by rw [Finset.card_image_of_injOn hinj]; exact hS3
      have hsub_Img : Img ⊆ Finset.range (c.p.partnerRank z b) := by
        intro r hr; obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hr
        have hp := c.p.partnerRank_pos z y; have hle := hb_max y hyS
        exact Finset.mem_range.mpr (by omega)
      have := Finset.card_le_card hsub_Img
      rw [Finset.card_range] at this; omega
    obtain ⟨hzb, hbz, t, htR, hbt_ne, hzt_ne, hbt, htb⟩ := hall_S b hbS
    exact c.not_p3_rank_ge_m_sub_two_in_zeroR hU4 (hQ_sub hzQ) hbR htR hb_ne hbt_ne.symm hzt_ne.symm
      (hzero_Q z hzQ) hzb hbz hbt htb (by omega)
  have hcard_sdiff : (c.R \ Q).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQ_sub, hcard_Q, hR6]
  obtain ⟨a₃, ha₃_sd⟩ := Finset.card_pos.mp (show 0 < (c.R \ Q).card by omega)
  have ha₃R : a₃ ∈ c.R := (Finset.mem_sdiff.mp ha₃_sd).1
  have ha₃_notQ : a₃ ∉ Q := (Finset.mem_sdiff.mp ha₃_sd).2
  set b₃ := c.μ₁.val a₃ with hb₃_def
  have hb₃R : b₃ ∈ c.R := c.closed_R ha₃R
  have hb₃_notQ : b₃ ∉ Q := fun h ↦ ha₃_notQ (by have := hQ_closed b₃ h; rwa [c.μ₁.prop a₃] at this)
  have hab₃ : a₃ ≠ b₃ := fun h ↦ (c.mem_R_iff.mp ha₃R) h.symm
  have hemits_both : ∀ x ∈ Q, ∀ z ∈ Q.erase x, m ≤ c.p.partnerRank x z →
      c.p.partnerRank x a₃ ≤ m - 1 ∧ c.p.partnerRank x b₃ ≤ m - 1 := by
    intro x hxQ z hz_er hxz_ge
    have hxR : x ∈ c.R := hQ_sub hxQ
    let TopK := (Finset.univ : Finset (Fin n)).filter (fun y ↦ c.p.partnerRank x y ≤ m - 1)
    have hcard_TopK : TopK.card = 4 := by
      rw [c.p.card_partnerRank_le x (by have := c.hn; omega)]; omega
    have hsub : TopK ⊆ (c.R.erase x).erase z := by
      intro y hy
      have hle : c.p.partnerRank x y ≤ m - 1 := (Finset.mem_filter.mp hy).2
      rcases c.mem_R_or_U y with hyR | hyU
      · have hyx : y ≠ x := fun h ↦ by subst h; rw [c.p.partnerRank_self, c.hn] at hle; omega
        have hyz : y ≠ z := fun h ↦ by subst h; omega
        exact Finset.mem_erase.mpr ⟨hyz, Finset.mem_erase.mpr ⟨hyx, hyR⟩⟩
      · exfalso
        by_cases hyp : y = c.pariah
        · subst hyp; have := c.not_rank_pariah_le_k hxR; omega
        · have := hzero_Q x hxQ y (c.mem_U'_iff.mpr ⟨hyp, hyU⟩); omega
    have hz_mem_Rx : z ∈ c.R.erase x :=
      Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hz_er, hQ_sub (Finset.mem_of_mem_erase hz_er)⟩
    have hcard_rhs : ((c.R.erase x).erase z).card = 4 := by
      rw [Finset.card_erase_of_mem hz_mem_Rx, Finset.card_erase_of_mem hxR, hR6]
    have heq : TopK = (c.R.erase x).erase z :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have ha₃_mem : a₃ ∈ TopK := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨fun h ↦ ha₃_notQ (h ▸ Finset.mem_of_mem_erase hz_er),
        Finset.mem_erase.mpr ⟨fun h ↦ ha₃_notQ (h ▸ hxQ), ha₃R⟩⟩
    have hb₃_mem : b₃ ∈ TopK := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨fun h ↦ hb₃_notQ (h ▸ Finset.mem_of_mem_erase hz_er),
        Finset.mem_erase.mpr ⟨fun h ↦ hb₃_notQ (h ▸ hxQ), hb₃R⟩⟩
    exact ⟨(Finset.mem_filter.mp ha₃_mem).2, (Finset.mem_filter.mp hb₃_mem).2⟩
  obtain ⟨z₀, hz₀_er, hz₀_ge⟩ := hx₀_miss
  obtain ⟨hx₀a₃, hx₀b₃⟩ := hemits_both x₀ hx₀Q z₀ hz₀_er hz₀_ge
  obtain ⟨z₁, hz₁_er, hz₁_ge⟩ := hx₁_miss
  obtain ⟨hx₁a₃, hx₁b₃⟩ := hemits_both x₁ hx₁Q z₁ hz₁_er hz₁_ge
  have hzero_hits_x : ∀ g : Fin n, g ∈ c.R → g ∉ Q →
      (∀ u ∈ c.U', m ≤ c.p.partnerRank g u) →
      c.p.partnerRank g x₀ ≤ m - 1 ∨ c.p.partnerRank g x₁ ≤ m - 1 := by
    intro g hgR hg_notQ hg_zero
    by_contra hneither
    push Not at hneither
    let TopG := (Finset.univ : Finset (Fin n)).filter (fun y ↦ c.p.partnerRank g y ≤ m - 1)
    have hcard_TopG : TopG.card = 4 := by
      rw [c.p.card_partnerRank_le g (by have := c.hn; omega)]; omega
    have hsubG : TopG ⊆ ((c.R.erase g).erase x₀).erase x₁ := by
      intro y hy
      have hle : c.p.partnerRank g y ≤ m - 1 := (Finset.mem_filter.mp hy).2
      rcases c.mem_R_or_U y with hyR | hyU
      · have hyg : y ≠ g := fun h ↦ by subst h; rw [c.p.partnerRank_self, c.hn] at hle; omega
        have hy0 : y ≠ x₀ := fun h ↦ by subst h; omega
        have hy1 : y ≠ x₁ := fun h ↦ by subst h; omega
        exact Finset.mem_erase.mpr ⟨hy1, Finset.mem_erase.mpr ⟨hy0, Finset.mem_erase.mpr ⟨hyg, hyR⟩⟩⟩
      · exfalso
        by_cases hyp : y = c.pariah
        · subst hyp; have := c.not_rank_pariah_le_k hgR; omega
        · have := hg_zero y (c.mem_U'_iff.mpr ⟨hyp, hyU⟩); omega
    have hx₀_Rg : x₀ ∈ c.R.erase g := Finset.mem_erase.mpr ⟨fun h ↦ hg_notQ (h ▸ hx₀Q), hQ_sub hx₀Q⟩
    have hx₁_Rg : x₁ ∈ (c.R.erase g).erase x₀ :=
      Finset.mem_erase.mpr ⟨hx₀₁_ne.symm, Finset.mem_erase.mpr ⟨fun h ↦ hg_notQ (h ▸ hx₁Q), hQ_sub hx₁Q⟩⟩
    have hcard_rhs : (((c.R.erase g).erase x₀).erase x₁).card = 3 := by
      rw [Finset.card_erase_of_mem hx₁_Rg, Finset.card_erase_of_mem hx₀_Rg, Finset.card_erase_of_mem hgR, hR6]
    have := Finset.card_le_card hsubG
    omega
  by_cases ha₃_good : ∃ u₁ ∈ c.U', c.p.partnerRank a₃ u₁ ≤ m - 1
  · obtain ⟨u₁, hu₁U', ha₃u₁⟩ := ha₃_good
    have hb₃_zero : ∀ u ∈ c.U', m ≤ c.p.partnerRank b₃ u := by
      intro u huU'
      by_contra hlt
      exact c.not_double_arc_to_good_pair hU (hQ_sub hx₀Q) ha₃R
        (fun h ↦ ha₃_notQ (h ▸ hx₀Q))
        (fun h ↦ hb₃_notQ (by rw [← hb₃_def] at h; exact h ▸ hx₀Q))
        hu₁U' ha₃u₁ huU' (by rw [← hb₃_def]; omega) hx₀a₃ (by rw [← hb₃_def]; exact hx₀b₃)
    rcases hzero_hits_x b₃ hb₃R hb₃_notQ hb₃_zero with hb₃x₀ | hb₃x₁
    · have := c.mutual_cross_zero_B hU (c.closed_R (hQ_sub hx₀Q)) ha₃R
        (fun h ↦ ha₃_notQ (h ▸ hQ_closed x₀ hx₀Q))
        (fun h ↦ hb₃_notQ (by rw [← hb₃_def] at h; exact h ▸ hQ_closed x₀ hx₀Q))
        (by rw [c.μ₁.prop x₀, ← hb₃_def]; exact hx₀b₃)
        (by rw [c.μ₁.prop x₀, ← hb₃_def]; exact hb₃x₀) hu₁U'
      omega
    · have := c.mutual_cross_zero_B hU (c.closed_R (hQ_sub hx₁Q)) ha₃R
        (fun h ↦ ha₃_notQ (h ▸ hQ_closed x₁ hx₁Q))
        (fun h ↦ hb₃_notQ (by rw [← hb₃_def] at h; exact h ▸ hQ_closed x₁ hx₁Q))
        (by rw [c.μ₁.prop x₁, ← hb₃_def]; exact hx₁b₃)
        (by rw [c.μ₁.prop x₁, ← hb₃_def]; exact hb₃x₁) hu₁U'
      omega
  · push Not at ha₃_good
    have hex_star : ∃ x_star ∈ Q, c.p.partnerRank x_star a₃ ≤ m - 1 ∧
        c.p.partnerRank a₃ x_star ≤ m - 1 := by
      rcases hzero_hits_x a₃ ha₃R ha₃_notQ (fun u hu ↦ by have := ha₃_good u hu; omega) with h0 | h1
      · exact ⟨x₀, hx₀Q, hx₀a₃, h0⟩
      · exact ⟨x₁, hx₁Q, hx₁a₃, h1⟩
    obtain ⟨x_star, hx_starQ, hxa₃, ha₃x⟩ := hex_star
    obtain ⟨y₁, hy₁Q, y₂, hy₂Q, hy₁_ne, hy₂_ne, hy₁₂_ne, hxy₁, hy₁x, hxy₂, hy₂x⟩ :=
      hQ_deg2 x_star hx_starQ
    have hy₁_ne_a₃ : y₁ ≠ a₃ := fun h ↦ ha₃_notQ (h ▸ hy₁Q)
    have hy₂_ne_a₃ : y₂ ≠ a₃ := fun h ↦ ha₃_notQ (h ▸ hy₂Q)
    have hx_ne_a₃ : x_star ≠ a₃ := fun h ↦ ha₃_notQ (h ▸ hx_starQ)
    let S : Finset (Fin n) := {y₁, y₂, a₃}
    have hcard_S : S.card = 3 := by simp [S, hy₁₂_ne, hy₁_ne_a₃, hy₂_ne_a₃]
    have hS_sub : S ⊆ c.R.erase x_star := by
      intro y hy; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy_eq | hy_eq | hy_eq
      · rw [hy_eq]; exact Finset.mem_erase.mpr ⟨hy₁_ne, hQ_sub hy₁Q⟩
      · rw [hy_eq]; exact Finset.mem_erase.mpr ⟨hy₂_ne, hQ_sub hy₂Q⟩
      · rw [hy_eq]; exact Finset.mem_erase.mpr ⟨hx_ne_a₃.symm, ha₃R⟩
    refine kill_deg3 x_star hx_starQ S hS_sub (by omega) (fun y hy ↦ ?_)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy_eq | hy_eq | hy_eq
    · rw [hy_eq]
      obtain ⟨t₁, ht₁Q, t₂, ht₂Q, ht₁y, ht₂y, ht₁₂, h1, h2, h3, h4⟩ := hQ_deg2 y₁ hy₁Q
      refine ⟨hxy₁, hy₁x, ?_⟩
      by_cases ht₁x : t₁ = x_star
      · exact ⟨t₂, hQ_sub ht₂Q, ht₂y, fun h ↦ ht₁₂ (ht₁x.trans h.symm), h3, h4⟩
      · exact ⟨t₁, hQ_sub ht₁Q, ht₁y, ht₁x, h1, h2⟩
    · rw [hy_eq]
      obtain ⟨t₁, ht₁Q, t₂, ht₂Q, ht₁y, ht₂y, ht₁₂, h1, h2, h3, h4⟩ := hQ_deg2 y₂ hy₂Q
      refine ⟨hxy₂, hy₂x, ?_⟩
      by_cases ht₁x : t₁ = x_star
      · exact ⟨t₂, hQ_sub ht₂Q, ht₂y, fun h ↦ ht₁₂ (ht₁x.trans h.symm), h3, h4⟩
      · exact ⟨t₁, hQ_sub ht₁Q, ht₁y, ht₁x, h1, h2⟩
    · rw [hy_eq]
      have hb₃a₃ : c.p.partnerRank b₃ a₃ ≤ m - 1 := by
        have := c.hμ₁_good b₃ (c.mem_R_iff.mp hb₃R)
        rwa [hb₃_def, c.μ₁.prop a₃] at this
      exact ⟨hxa₃, ha₃x, b₃, hb₃R, hab₃.symm, fun h ↦ hb₃_notQ (h ▸ hx_starQ),
        c.hμ₁_good a₃ (c.mem_R_iff.mp ha₃R), hb₃a₃⟩

/-- **Elimination of `(m = 5, |U| = 4)`**: No `EvenCounterexampleCtx 10 5` with `|U| = 4` exists! -/
theorem not_card_U_four_of_five (hm5 : m = 5) (hU4 : c.U.card = 4) : False := by
  have hm4 := c.hm
  have hU : c.U.card = 4 ∨ c.U.card = 6 := Or.inl hU4
  obtain ⟨b₁, hb₁R, b₂, hb₂R, hb₁₂_ne, hb₁_ne_a₂, hb₁₂, hb₂₁⟩ :=
    c.exists_mutual_cross_Hk (Or.inl hU4)
  set a₁ := c.μ₁.val b₁
  set a₂ := c.μ₁.val b₂
  have hb₁_eq : c.μ₁.val a₁ = b₁ := c.μ₁.prop b₁
  have hb₂_eq : c.μ₁.val a₂ = b₂ := c.μ₁.prop b₂
  have ha₁R : a₁ ∈ c.R := c.closed_R hb₁R
  have ha₂R : a₂ ∈ c.R := c.closed_R hb₂R
  have hab₁ : a₁ ≠ b₁ := c.mem_R_iff.mp hb₁R
  have hab₂ : a₂ ≠ b₂ := c.mem_R_iff.mp hb₂R
  have hne_a : a₁ ≠ a₂ := fun h ↦ hb₁₂_ne (c.μ₁.val.injective h)
  have ha₁_ne_b₂ : a₁ ≠ b₂ := fun h ↦
    hb₁_ne_a₂ (by have := congrArg c.μ₁.val h; rw [c.μ₁.prop b₁] at this; exact this)
  have hne_m : a₁ ≠ c.μ₁.val a₂ := by rwa [hb₂_eq]
  have ha₂_ne_m : a₂ ≠ c.μ₁.val a₁ := by rw [hb₁_eq]; exact hb₁_ne_a₂.symm
  have ha₁₂ : c.p.partnerRank a₁ a₂ ≤ m - 1 :=
    c.mutual_cross_mate hU ha₁R ha₂R hne_a hne_m (by rwa [hb₁_eq, hb₂_eq]) (by rwa [hb₂_eq, hb₁_eq])
  have ha₂₁ : c.p.partnerRank a₂ a₁ ≤ m - 1 :=
    c.mutual_cross_mate hU ha₂R ha₁R hne_a.symm ha₂_ne_m (by rwa [hb₂_eq, hb₁_eq]) (by rwa [hb₁_eq, hb₂_eq])
  let Q : Finset (Fin n) := {a₁, b₁, a₂, b₂}
  have hQ_sub : Q ⊆ c.R := by
    intro z hz; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard_Q : Q.card = 4 := by
    simp [Q, hab₁, hne_a, ha₁_ne_b₂, hb₁_ne_a₂, hb₁₂_ne, hab₂]
  have hQ_closed : ∀ z ∈ Q, c.μ₁.val z ∈ Q := by
    intro z hz; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl hb₁_eq)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr hb₂_eq))
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hzero_Q : ∀ z ∈ Q, ∀ u ∈ c.U', m ≤ c.p.partnerRank z u := by
    intro z hz u hu; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact c.mutual_cross_zero_B hU ha₂R ha₁R hne_a.symm ha₂_ne_m
        (by rwa [hb₂_eq, hb₁_eq]) (by rwa [hb₁_eq, hb₂_eq]) hu
    · exact c.mutual_cross_zero_B hU hb₂R hb₁R hb₁₂_ne.symm ha₁_ne_b₂.symm ha₂₁ ha₁₂ hu
    · exact c.mutual_cross_zero_B hU ha₁R ha₂R hne_a hne_m
        (by rwa [hb₁_eq, hb₂_eq]) (by rwa [hb₂_eq, hb₁_eq]) hu
    · exact c.mutual_cross_zero_B hU hb₁R hb₂R hb₁₂_ne hb₁_ne_a₂ ha₁₂ ha₂₁ hu
  have hQ_deg2 : ∀ z ∈ Q, ∃ y₁ ∈ Q, ∃ y₂ ∈ Q, y₁ ≠ z ∧ y₂ ≠ z ∧ y₁ ≠ y₂ ∧
      c.p.partnerRank z y₁ ≤ m - 1 ∧ c.p.partnerRank y₁ z ≤ m - 1 ∧
      c.p.partnerRank z y₂ ≤ m - 1 ∧ c.p.partnerRank y₂ z ≤ m - 1 := by
    intro z hz; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    have ha₁_good := c.hμ₁_good a₁ (c.mem_R_iff.mp ha₁R)
    have hb₁_good := c.hμ₁_good b₁ (c.mem_R_iff.mp hb₁R)
    have ha₂_good := c.hμ₁_good a₂ (c.mem_R_iff.mp ha₂R)
    have hb₂_good := c.hμ₁_good b₂ (c.mem_R_iff.mp hb₂R)
    rw [hb₁_eq] at ha₁_good; rw [hb₂_eq] at ha₂_good
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨b₁, by simp [Q], a₂, by simp [Q], hab₁.symm, hne_a.symm, hb₁_ne_a₂,
        ha₁_good, hb₁_good, ha₁₂, ha₂₁⟩
    · exact ⟨a₁, by simp [Q], b₂, by simp [Q], hab₁, hb₁₂_ne.symm, ha₁_ne_b₂,
        hb₁_good, ha₁_good, hb₁₂, hb₂₁⟩
    · exact ⟨b₂, by simp [Q], a₁, by simp [Q], hab₂.symm, hne_a, ha₁_ne_b₂.symm,
        ha₂_good, hb₂_good, ha₂₁, ha₁₂⟩
    · exact ⟨a₂, by simp [Q], b₁, by simp [Q], hab₂, hb₁₂_ne, hb₁_ne_a₂.symm,
        hb₂_good, ha₂_good, hb₂₁, hb₁₂⟩
  have hnot_ab₁₂ : ¬ (c.p.partnerRank a₁ b₂ ≤ m - 1 ∧ c.p.partnerRank b₂ a₁ ≤ m - 1) := by
    rintro ⟨h1, h2⟩
    have ha₁_g := c.hμ₁_good a₁ (c.mem_R_iff.mp ha₁R); rw [hb₁_eq] at ha₁_g
    have hb₁_g := c.hμ₁_good b₁ (c.mem_R_iff.mp hb₁R)
    have hb₂_g := c.hμ₁_good b₂ (c.mem_R_iff.mp hb₂R)
    have hrk_ge3 : 3 ≤ c.p.partnerRank a₁ b₁ ∨ 3 ≤ c.p.partnerRank a₁ a₂ ∨
        3 ≤ c.p.partnerRank a₁ b₂ := by
      have hp1 := c.p.partnerRank_pos a₁ b₁
      have hp2 := c.p.partnerRank_pos a₁ a₂
      have hp3 := c.p.partnerRank_pos a₁ b₂
      have hi12 : c.p.partnerRank a₁ b₁ ≠ c.p.partnerRank a₁ a₂ :=
        fun h ↦ hb₁_ne_a₂ (c.p.partnerRank_injective a₁ h)
      have hi13 : c.p.partnerRank a₁ b₁ ≠ c.p.partnerRank a₁ b₂ :=
        fun h ↦ hb₁₂_ne (c.p.partnerRank_injective a₁ h)
      have hi23 : c.p.partnerRank a₁ a₂ ≠ c.p.partnerRank a₁ b₂ :=
        fun h ↦ hab₂ (c.p.partnerRank_injective a₁ h)
      omega
    rcases hrk_ge3 with hg | hg | hg
    · exact c.not_p3_rank_ge_m_sub_two_in_zeroR hU4 ha₁R hb₁R hb₂R hab₁ hb₁₂_ne ha₁_ne_b₂
        (hzero_Q a₁ (by simp [Q])) ha₁_g hb₁_g hb₁₂ hb₂₁ (by omega)
    · exact c.not_p3_rank_ge_m_sub_two_in_zeroR hU4 ha₁R ha₂R hb₂R hne_a hab₂ ha₁_ne_b₂
        (hzero_Q a₁ (by simp [Q])) ha₁₂ ha₂₁
        (by have := c.hμ₁_good a₂ (c.mem_R_iff.mp ha₂R); rwa [hb₂_eq] at this)
        hb₂_g (by omega)
    · exact c.not_p3_rank_ge_m_sub_two_in_zeroR hU4 ha₁R hb₂R hb₁R ha₁_ne_b₂ hb₁₂_ne.symm hab₁
        (hzero_Q a₁ (by simp [Q])) h1 h2 hb₂₁ hb₁₂ (by omega)
  have hnot_ba₁₂ : ¬ (c.p.partnerRank b₁ a₂ ≤ m - 1 ∧ c.p.partnerRank a₂ b₁ ≤ m - 1) := by
    rintro ⟨h1, h2⟩
    apply hnot_ab₁₂
    exact ⟨c.mutual_cross_mate hU ha₁R hb₂R ha₁_ne_b₂ hne_a
      (by rw [hb₁_eq]; exact h1) (by rw [hb₁_eq]; exact h2),
      c.mutual_cross_mate hU hb₂R ha₁R ha₁_ne_b₂.symm (by rw [hb₁_eq]; exact hb₁₂_ne.symm)
      (by rw [hb₁_eq]; exact h2) (by rw [hb₁_eq]; exact h1)⟩
  have hex₀ : ∃ x₀ ∈ ({a₁, b₂} : Finset (Fin n)),
      ∃ z₀ ∈ Q.erase x₀, m ≤ c.p.partnerRank x₀ z₀ := by
    by_cases h : c.p.partnerRank a₁ b₂ ≤ m - 1
    · have hge : m ≤ c.p.partnerRank b₂ a₁ := by by_contra hlt; exact hnot_ab₁₂ ⟨h, by omega⟩
      exact ⟨b₂, by simp, a₁, Finset.mem_erase.mpr ⟨ha₁_ne_b₂, by simp [Q]⟩, hge⟩
    · exact ⟨a₁, by simp, b₂, Finset.mem_erase.mpr ⟨ha₁_ne_b₂.symm, by simp [Q]⟩, by omega⟩
  have hex₁ : ∃ x₁ ∈ ({b₁, a₂} : Finset (Fin n)),
      ∃ z₁ ∈ Q.erase x₁, m ≤ c.p.partnerRank x₁ z₁ := by
    by_cases h : c.p.partnerRank b₁ a₂ ≤ m - 1
    · have hge : m ≤ c.p.partnerRank a₂ b₁ := by by_contra hlt; exact hnot_ba₁₂ ⟨h, by omega⟩
      exact ⟨a₂, by simp, b₁, Finset.mem_erase.mpr ⟨hb₁_ne_a₂, by simp [Q]⟩, hge⟩
    · exact ⟨b₁, by simp, a₂, Finset.mem_erase.mpr ⟨hb₁_ne_a₂.symm, by simp [Q]⟩, by omega⟩
  obtain ⟨x₀, hx₀_pair, hx₀_miss⟩ := hex₀
  obtain ⟨x₁, hx₁_pair, hx₁_miss⟩ := hex₁
  have hx₀Q : x₀ ∈ Q := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀_pair
    rcases hx₀_pair with rfl | rfl <;> simp [Q]
  have hx₁Q : x₁ ∈ Q := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_pair
    rcases hx₁_pair with rfl | rfl <;> simp [Q]
  have hx₀₁_ne : x₀ ≠ x₁ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀_pair hx₁_pair
    rcases hx₀_pair with rfl | rfl <;> rcases hx₁_pair with rfl | rfl
    · exact hab₁
    · exact hne_a
    · exact hb₁₂_ne.symm
    · exact hab₂.symm
  exact c.not_four_cycle_zero_B_of_five hm5 hU4 hQ_sub hcard_Q hQ_closed hzero_Q hQ_deg2
    hx₀Q hx₁Q hx₀₁_ne hx₀_miss hx₁_miss

include c in
/-- **Complete Elimination of `m = 5` (`K(9) = K(10) = 4`)**: No `EvenCounterexampleCtx 10 5` exists! -/
theorem not_evenCounterexample_five (hm5 : m = 5) : False := by
  have hle6 : c.U.card ≤ 6 := by have := c.card_U_le_m_add_one; omega
  have hge4 := c.four_le_card_U
  obtain ⟨r, hr⟩ := c.even_U
  have hU_cases : c.U.card = 4 ∨ c.U.card = 6 := by omega
  rcases hU_cases with hU4 | hU6
  · exact c.not_card_U_four_of_five hm5 hU4
  · exact c.not_card_U_six_of_five hm5 hU6

end EvenCounterexampleCtx

/-! ### 6. Main Exact Threshold Theorems for $N = 8, 9, 10$ -/

private lemma exists_kStable_of_no_evenCounterexample {n m : ℕ} (hn : n = 2 * m) (hm : 4 ≤ m)
    (hno_ctx : EvenCounterexampleCtx n m → False) (p : CompleteProfile n) :
    ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank (m - 1) μ := by
  classical
  by_contra hno_all
  let GoodK : Finset (Matching (Fin n)) :=
    Finset.univ.filter (fun μ : Matching (Fin n) ↦
      ∀ x : Fin n, μ.val x ≠ x → p.partnerRank x (μ.val x) ≤ m - 1)
  have hGoodK_ne : GoodK.Nonempty :=
    ⟨emptyMatching (Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx ↦ (hx rfl).elim⟩⟩
  obtain ⟨μ₁, hμ₁_mem, hμ₁_max⟩ := GoodK.exists_max_image Matching.matchedCard hGoodK_ne
  let ctx : EvenCounterexampleCtx n m := {
    hn := hn
    hm := hm
    p := p
    hno_stable := fun μ hμ ↦ hno_all ⟨μ, hμ⟩
    μ₁ := μ₁
    hμ₁_good := (Finset.mem_filter.mp hμ₁_mem).2
    hμ₁_max := fun μ' hgood' ↦ hμ₁_max μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood'⟩)
  }
  exact hno_ctx ctx

/-- **Main Upper-Bound Theorem at $N = 8$**: Every complete strict preference profile on $8$
agents admits a $3$-stable matching. -/
theorem exists_threeStable_eight (p : CompleteProfile 8) :
    ∃ μ : Matching (Fin 8), IsKStable ⊤ p.partnerRank 3 μ :=
  exists_kStable_of_no_evenCounterexample (m := 4) rfl (by decide)
    (fun c ↦ c.not_evenCounterexample_four rfl) p

/-- **Theorem (`stabilityThreshold 8 = 3`)**: The exact universal rank-improvement threshold on
$8$ agents is $3$ (strictly below $\lceil 8/2 \rceil = 4$). -/
theorem stabilityThreshold_eight : stabilityThreshold 8 = 3 := by
  apply Nat.le_antisymm
  · exact stabilityThreshold_le (by decide) exists_threeStable_eight
  · exact stabilityThreshold_ge_even_of_two_le (k := 2) (by decide)

/-- **Main Upper-Bound Theorem at $N = 10$**: Every complete strict preference profile on $10$
agents admits a $4$-stable matching. -/
theorem exists_fourStable_ten (p : CompleteProfile 10) :
    ∃ μ : Matching (Fin 10), IsKStable ⊤ p.partnerRank 4 μ :=
  exists_kStable_of_no_evenCounterexample (m := 5) rfl (by decide)
    (fun c ↦ c.not_evenCounterexample_five rfl) p

/-- **Theorem (`stabilityThreshold 10 = 4`)**: The exact universal rank-improvement threshold on
$10$ agents is $4$ (strictly below $\lceil 10/2 \rceil = 5$). -/
theorem stabilityThreshold_ten : stabilityThreshold 10 = 4 := by
  apply Nat.le_antisymm
  · exact stabilityThreshold_le (by decide) exists_fourStable_ten
  · exact stabilityThreshold_ge_even_of_two_le (k := 3) (by decide)

/-- **Theorem (`stabilityThreshold 9 = 4`)**: By universal monotonicity (`K(9) ≤ K(10) = 4`) and
the odd circulant tournament lower bound (`4 ≤ K(9)`), the exact universal threshold on $9$ agents
is $4$ (strictly below $\lceil 9/2 \rceil = 5$). -/
theorem stabilityThreshold_nine : stabilityThreshold 9 = 4 := by
  apply Nat.le_antisymm
  · exact (stabilityThreshold_mono (m := 9) (n := 10) (by decide)).trans
      (le_of_eq stabilityThreshold_ten)
  · exact stabilityThreshold_ge_odd_of_two_le (k := 3) (by decide)

/-- **Main Upper-Bound Theorem at $N = 9$**: Every complete strict preference profile on $9$
agents admits a $4$-stable matching. -/
theorem exists_fourStable_nine (p : CompleteProfile 9) :
    ∃ μ : Matching (Fin 9), IsKStable ⊤ p.partnerRank 4 μ := by
  have h := (stabilityThreshold_spec (n := 9)).2 p
  rwa [stabilityThreshold_nine] at h

end Roommates

end
