/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import StableRoommatesThreshold.OddStructure
public import StableRoommatesThreshold.CirculantLowerBound

@[expose] public section

/-!
# Exact Threshold for All Odd Markets (`2k + 1`, `k ≥ 3`) & Disproof of `stability_threshold_tight`

Completes the general odd-market impossibility proof (`OddCounterexampleCtx.contradiction`) via:
1. **`window_non_edge_deficit` (Lemma C)**: Window deficit `dNon z ≥ dH z - 3` for `dH z ≥ 3`.
2. **`master_global_deficit_zero` (Lemma D)**: Unconditional collapse to `U.card = 3`,
   `∀ z ∈ R₀, 3 ≤ dH z`, `∀ y ∈ R₁, hasU y ∧ dNon y = 0`, and unique color `uStar z ∈ U` on `R₀`.
3. **`block_color_and_protected_core` (Lemma E)**: Color constancy on `S_block a`, disjointness
   from `A (uStar a)`, and `1/3` bad-exception bound `3 * |E_bad_block a| ≤ |S_block a|`.
4. **`R1_confinement_and_crossing_bounds` (Lemma F)**: Exact `Q₁ / D₁` fiber partition on `R₁`,
   2-bridge `E_Move4` confinement out of `Q₁(w u) ⊔ U_prot(w u)`, and crossing bound `(Cross_c)`.
5. **`OddCounterexampleCtx.contradiction` (Lemma G)**: Eliminates `R₀ = ∅` and all four `D₁`-support
   configurations (`0, 3, 2, 1`) for every `k ≥ 3`.

From `OddCounterexampleCtx.contradiction`, we deduce:
- `exists_kStable_odd`: every complete strict preference profile on `2 * k + 1` agents (`k ≥ 3`)
  admits a `k`-stable matching;
- `stabilityThreshold_odd`: `∀ k ≥ 3, stabilityThreshold (2 * k + 1) = k`;
- `not_stability_threshold_tight`: refutation of Fanelli and Moscardelli's tightness conjecture
  `∃ N₀ ≥ 3, ∀ N ≥ N₀, stabilityThreshold N = (N + 1) / 2` (`FormalConjectures`, ECAI 2025).
-/

namespace Roommates

namespace OddCounterexampleCtx

variable {n k : ℕ} (c : OddCounterexampleCtx n k)

lemma Exposable4.perm_1324 {c : OddCounterexampleCtx n k} {z₁ a₁ z₂ a₂ : Fin n}
    (h : c.Exposable4 z₁ a₁ z₂ a₂) : c.Exposable4 z₁ z₂ a₁ a₂ := by
  rcases h with ⟨h1, h2, h3, h4, n12, n13, n14, n23, n24, n34, μ_R, hfix, hgood⟩
  have heq : (((c.R.erase z₁).erase z₂).erase a₁).erase a₂ =
      (((c.R.erase z₁).erase a₁).erase z₂).erase a₂ := by
    ext x; simp only [Finset.mem_erase]; tauto
  exact ⟨h1, h3, h2, h4, n13, n12, n14, n23.symm, n34, n24, μ_R,
    fun x hx ↦ hfix x (heq ▸ hx),
    fun x hx ↦ by obtain ⟨hm, hk⟩ := hgood x (heq ▸ hx); exact ⟨heq.symm ▸ hm, hk⟩⟩

/-! ### 1. Combinatorial Rank Helper & Lemma C (`window_non_edge_deficit`) -/

/-- Any `S : Finset (Fin n)` with `2 ≤ S.card` contains two distinct elements ranked at least
`S.card - 1` by `x`. -/
lemma exists_two_rank_ge_card_sub_one (x : Fin n) (S : Finset (Fin n)) (hS : 2 ≤ S.card) :
    ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ≠ q₂ ∧
      S.card - 1 ≤ c.p.partnerRank x q₁ ∧ S.card - 1 ≤ c.p.partnerRank x q₂ := by
  let High := S.filter (fun q ↦ S.card - 1 ≤ c.p.partnerRank x q)
  suffices hHigh : 2 ≤ High.card by
    obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < High.card)
    exact ⟨q₁, (Finset.mem_filter.mp hq₁).1, q₂, (Finset.mem_filter.mp hq₂).1, hne,
      (Finset.mem_filter.mp hq₁).2, (Finset.mem_filter.mp hq₂).2⟩
  by_cases hS2 : S.card = 2
  · have hHigh_eq : High = S := by
      ext q
      simp only [High, Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      have := c.p.partnerRank_pos x q
      omega
    rw [hHigh_eq]; omega
  · have hS3 : 3 ≤ S.card := by omega
    let Low := S.filter (fun q ↦ c.p.partnerRank x q < S.card - 1)
    have hpart : S = Low ∪ High := by
      ext q
      simp only [Low, High, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hq ↦ if h : c.p.partnerRank x q < S.card - 1 then Or.inl ⟨hq, h⟩ else Or.inr ⟨hq, by omega⟩,
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint Low High := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hLow_le : Low.card ≤ (Finset.univ : Finset (Fin (S.card - 2))).card := by
      refine Finset.card_le_card_of_injOn
        (fun q ↦ ⟨(c.p.partnerRank x q - 1) % (S.card - 2), Nat.mod_lt _ (by omega)⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_
      intro a₁ ha₁ a₂ ha₂ heq
      have p1 := c.p.partnerRank_pos x a₁
      have p2 := c.p.partnerRank_pos x a₂
      have l1 := (Finset.mem_filter.mp ha₁).2
      have l2 := (Finset.mem_filter.mp ha₂).2
      have hv := Fin.mk.inj heq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      exact c.p.partnerRank_injective x (by omega)
    rw [Finset.card_fin] at hLow_le
    have hsum := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj] at hsum
    omega

/-- Window `W_{dH z - 2}(z) := {v : k + 1 ≤ rk z v ≤ k + dH z - 2}`. -/
noncomputable def W_win (z : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v ↦ k + 1 ≤ c.p.partnerRank z v ∧ c.p.partnerRank z v ≤ k + c.dH z - 2)

/-- Single exception candidate `pStar z` in `W_win z` (`z ∈ R₀`). -/
noncomputable def pStar (z : Fin n) (hz : z ∈ c.R) : Fin n :=
  if c.w (c.yStar z hz) ∈ c.U then c.w (c.yStar z hz) else c.μ₁.val (c.w (c.yStar z hz))

lemma card_W_win {z : Fin n} (hz : z ∈ c.R) (hd : 3 ≤ c.dH z) :
    (c.W_win z).card = c.dH z - 2 := by
  have hd_le_k : c.dH z ≤ k := (c.dH_le_M_val hz).1.trans (c.dH_le_M_val hz).2
  let f : Fin (c.dH z - 2) → Fin n := fun i ↦
    (c.p.rank z).symm ⟨k + i.val, by have := c.hn; omega⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
    have := Fin.mk.inj ((c.p.rank z).symm.injective h)
    exact Fin.ext (by omega)
  have heq : c.W_win z = Finset.image f Finset.univ := by
    ext v
    simp only [W_win, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨c.p.partnerRank z v - (k + 1), by omega⟩, ?_⟩
      dsimp [f, CompleteProfile.partnerRank] at h1 h2 ⊢
      apply (c.p.rank z).injective
      rw [(c.p.rank z).apply_symm_apply]
      ext; dsimp; omega
    · rintro ⟨i, rfl⟩
      dsimp [f, CompleteProfile.partnerRank]
      rw [(c.p.rank z).apply_symm_apply]
      have hi := i.isLt
      dsimp
      omega
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- Helper step for `Lemma C` and `Lemma D(4)`: if `z ∈ R₀` (`3 ≤ dH z`), `v ∈ W_win z ∩ R` with
`v ∉ S_block z` and `partnerRank v z ≤ k`, and `v₂ ∈ R \ S_block z` satisfies
`Exposable4 (yStar z) v₂ z v`, then `v₂ = w (yStar z)`. -/
lemma eq_w_yStar_of_exposable4_window {z v v₂ : Fin n} (hz : z ∈ c.R₀) (hd : 3 ≤ c.dH z)
    (hv_win : v ∈ c.W_win z) (hv_rk : c.p.partnerRank v z ≤ k)
    (hv₂_not : v₂ ∉ c.S_block z) (hv₂R : v₂ ∈ c.R)
    (hexp4 : c.Exposable4 (c.yStar z (c.R₀_subset_R hz)) v₂ z v) :
    v₂ = c.w (c.yStar z (c.R₀_subset_R hz)) := by
  have hzR := c.R₀_subset_R hz
  set v₁ := c.yStar z hzR
  rcases c.yStar_spec hzR with ⟨hv₁_NH, hv₁_rk⟩
  change c.p.partnerRank z v₁ = c.M_val z hzR at hv₁_rk
  have hv₁₀ : v₁ ∈ c.R₀ := c.NH_subset_R₀ hz hv₁_NH
  have hv₁_S : v₁ ∈ c.S_block z := Finset.mem_union_left _ hv₁_NH
  have hz_S : z ∈ c.S_block z := c.self_mem_S_block hzR
  have hd_le_M : c.dH z ≤ c.M_val z hzR := (c.dH_le_M_val hzR).1
  have hd_le_k : c.dH z ≤ k := hd_le_M.trans (c.dH_le_M_val hzR).2
  rcases (Finset.mem_filter.mp hv_win).2 with ⟨hv_ge, hv_le⟩
  obtain ⟨u₀, hu₀U, hu₀_ne⟩ := c.exists_mem_U_ne (c.w v₁)
  have h5 := c.E_Single_Move4 hexp4.perm_2134
    (fun u hu ↦ c.no_hasU_of_mem_R₀ hv₁₀ hu) hu₀U hu₀_ne
  have hv₂u₀_le := c.partnerRank_le_two_k_of_ne (c.ne_of_U_R hu₀U hv₂R)
  rcases h5 with ⟨h_v₂v₁, h_v₁v₂⟩ | ⟨h_v₂z, h_zv₂⟩ | ⟨_, h_vv₂⟩ | ⟨h_zv₁, _⟩ | ⟨h_vv₁, _⟩
  · have hv₂v₁_lek : c.p.partnerRank v₂ v₁ ≤ k := by omega
    have hnot_edge : ¬ c.IsHkEdge v₁ v₂ := fun he ↦ hv₂_not (c.S_block_clopen hz hv₁_S hv₂R he)
    have hv₁v₂_gt : k < c.p.partnerRank v₁ v₂ := by
      by_contra hle
      exact hnot_edge ⟨fun h ↦ hv₂_not (h ▸ hv₁_S), by omega, hv₂v₁_lek⟩
    exact (c.eq_w_iff v₁ v₂).mp (by omega)
  · have hzv₂_lek : c.p.partnerRank z v₂ ≤ k := by omega
    have hv₂z_lek : c.p.partnerRank v₂ z ≤ k := by omega
    have he : c.IsHkEdge z v₂ := ⟨fun h ↦ hv₂_not (h ▸ hz_S), hzv₂_lek, hv₂z_lek⟩
    exact (hv₂_not (c.S_block_clopen hz hz_S hv₂R he)).elim
  · have := c.p.partnerRank_pos v v₂; omega
  · omega
  · have := c.p.partnerRank_pos v v₁; omega

/-- Step 2a of `Lemma C`: for `z ∈ R₀` (`3 ≤ dH z`), no `v ∈ W_win z` with `partnerRank v z ≤ k`
can lie in `S_block z`. -/
lemma not_mem_S_block_of_W_win {z v : Fin n} (hz : z ∈ c.R₀) (hd : 3 ≤ c.dH z)
    (hv_win : v ∈ c.W_win z) (hv_rk : c.p.partnerRank v z ≤ k) :
    v ∉ c.S_block z := by
  intro hv_S
  have hzR := c.R₀_subset_R hz
  rcases (Finset.mem_filter.mp hv_win).2 with ⟨hv_ge, hv_le⟩
  have hd_le_k : c.dH z ≤ k := (c.dH_le_M_val hzR).1.trans (c.dH_le_M_val hzR).2
  have hv_ne_z : v ≠ z := by
    rintro rfl; rw [c.p.partnerRank_self] at hv_le; have := c.hn; omega
  have hv_not_NH : v ∉ c.NH z := fun hm ↦ by
    have := (c.mem_NH_iff.mp hm).2.2.1; omega
  rcases c.clopen_clique_or_biclique_of_R0 hz with hbi | hcl
  · obtain ⟨hdisj, _, hdQ, _, _, hQ_indep, _, _⟩ := hbi
    have hvP : v ∈ c.NH (c.μ₁.val z) := (Finset.mem_union.mp hv_S).resolve_left hv_not_NH
    have hzP : z ∈ c.NH (c.μ₁.val z) := c.mem_NH_iff.mpr ⟨hzR, (c.isHkEdge_mate hzR).symm⟩
    obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂, hr₁, hr₂⟩ :=
      c.exists_two_rank_ge_card_sub_one z (c.NH z) (by rw [hdQ]; omega)
    rw [hdQ] at hr₁ hr₂
    have hnot_qq : ¬ c.IsHkEdge q₁ q₂ := hQ_indep q₁ hq₁ q₂ hq₂
    have kill_pair : ∀ a₁ a₂ : Fin n, a₁ ∈ c.NH z → a₂ ∈ c.NH z → a₁ ≠ a₂ →
        c.dH z - 1 ≤ c.p.partnerRank z a₁ → c.dH z - 1 ≤ c.p.partnerRank z a₂ →
        k < c.p.partnerRank a₁ a₂ → False := by
      intro a₁ a₂ ha₁ ha₂ ha₁₂ hra₁ hra₂ hgt
      have hexp4 := c.exposable4_of_biclique hz hdisj ha₁ ha₂ ha₁₂ hzP hvP hv_ne_z.symm
      have ha₂₀ : a₂ ∈ c.R₀ := c.NH_subset_R₀ hz ha₂
      obtain ⟨u₀, hu₀U, hu₀_ne⟩ := c.exists_mem_U_ne (c.w a₂)
      have ha₁u₀_le := c.partnerRank_le_two_k_of_ne (c.ne_of_U_R hu₀U (c.mem_NH_iff.mp ha₁).1)
      have h5 := c.E_Single_Move4 hexp4 (fun u hu ↦ c.no_hasU_of_mem_R₀ ha₂₀ hu) hu₀U hu₀_ne
      rcases h5 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨h4, _⟩ | ⟨h5', _⟩
      · omega
      · omega
      · have := c.p.partnerRank_pos v a₁; omega
      · omega
      · have := c.p.partnerRank_pos v a₂; omega
    by_cases hgt₁₂ : k < c.p.partnerRank q₁ q₂
    · exact kill_pair q₁ q₂ hq₁ hq₂ hq₁₂ hr₁ hr₂ hgt₁₂
    · have hgt₂₁ : k < c.p.partnerRank q₂ q₁ := by
        by_contra hle; exact hnot_qq ⟨hq₁₂, by omega, by omega⟩
      exact kill_pair q₂ q₁ hq₂ hq₁ hq₁₂.symm hr₂ hr₁ hgt₂₁
  · have hv_mem := hcl.2.1 ▸ hv_S
    rcases Finset.mem_insert.mp hv_mem with rfl | hNH
    · exact hv_ne_z rfl
    · exact hv_not_NH hNH

lemma exposable4_outside_S_block {z v : Fin n} (hz : z ∈ c.R₀) (hvR : v ∈ c.R)
    (hv_not_S : v ∉ c.S_block z) :
    c.Exposable4 (c.yStar z (c.R₀_subset_R hz)) (c.μ₁.val v) z v := by
  have hzR := c.R₀_subset_R hz
  have hv₂R : c.μ₁.val v ∈ c.R := c.closed_R hvR
  have hv₂_not_S : c.μ₁.val v ∉ c.S_block z := fun hm ↦ by
    have := c.S_block_mate_closed hz hm; rw [c.μ₁.prop v] at this; exact hv_not_S this
  have hexp₁ : c.Exposable2 z (c.yStar z hzR) :=
    (c.exposable2_iff_adj_of_R0 hz (c.mem_NH_iff.mp (c.yStar_spec hzR).1).1).mpr
      (c.mem_NH_iff.mp (c.yStar_spec hzR).1).2
  exact c.exposable4_of_disjoint_clopen (c.S_block_subset_R hz) Finset.sdiff_subset
    Finset.disjoint_sdiff
    (fun a ha b hb hab ↦ c.S_block_clopen hz ha hb hab)
    (fun a ha b hb hab ↦ Finset.mem_sdiff.mpr
      ⟨hb, fun hbS ↦ (Finset.mem_sdiff.mp ha).2
        (c.S_block_clopen hz hbS (Finset.mem_sdiff.mp ha).1 hab.symm)⟩)
    (c.self_mem_S_block hzR) (Finset.mem_union_left _ (c.yStar_spec hzR).1)
    (Finset.mem_sdiff.mpr ⟨hvR, hv_not_S⟩) (Finset.mem_sdiff.mpr ⟨hv₂R, hv₂_not_S⟩)
    hexp₁ (c.exposable2_mate hvR)

/-- **Lemma C (`window_non_edge_deficit`)**: For every `z ∈ R₀` with `3 ≤ dH z`, every
`v ∈ W_win z \ {pStar z}` lies in `N_non z`; hence `dH z - 2 ≤ dNon z + (W_win z ∩ {pStar z}).card`. -/
lemma window_non_edge_deficit {z : Fin n} (hz : z ∈ c.R₀) (hd : 3 ≤ c.dH z) :
    (c.W_win z).erase (c.pStar z (c.R₀_subset_R hz)) ⊆ c.N_non z ∧
    c.dH z - 2 ≤ c.dNon z + (c.W_win z ∩ {c.pStar z (c.R₀_subset_R hz)}).card := by
  have hzR := c.R₀_subset_R hz
  set v₁ := c.yStar z hzR
  have hsub : (c.W_win z).erase (c.pStar z hzR) ⊆ c.N_non z := by
    intro v hv_er
    rcases Finset.mem_erase.mp hv_er with ⟨hv_ne_p, hv_win⟩
    rcases (Finset.mem_filter.mp hv_win).2 with ⟨hv_ge, hv_le⟩
    have hd_le_M : c.dH z ≤ c.M_val z hzR := (c.dH_le_M_val hzR).1
    have hd_le_k : c.dH z ≤ k := hd_le_M.trans (c.dH_le_M_val hzR).2
    have hv_ne_z : v ≠ z := by
      rintro rfl; rw [c.p.partnerRank_self] at hv_le; have := c.hn; omega
    rcases c.mem_R_or_U v with hvR | hvU
    · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv_ne_z, hvR⟩, by omega, ?_⟩
      by_contra hle
      push Not at hle
      have hv_not_S : v ∉ c.S_block z := c.not_mem_S_block_of_W_win hz hd hv_win hle
      have hexp₄ := c.exposable4_outside_S_block hz hvR hv_not_S
      have hv₂_not_S : c.μ₁.val v ∉ c.S_block z := fun hm ↦ by
        have := c.S_block_mate_closed hz hm; rw [c.μ₁.prop v] at this; exact hv_not_S this
      have hv₂_eq : c.μ₁.val v = c.w v₁ :=
        c.eq_w_yStar_of_exposable4_window hz hd hv_win hle hv₂_not_S (c.closed_R hvR) hexp₄
      have hw_not_U : c.w v₁ ∉ c.U := fun hwU ↦
        Finset.disjoint_left.mp c.disj_RU (hv₂_eq ▸ c.closed_R hvR) hwU
      have hp_eq : c.pStar z hzR = v := by
        change (if c.w v₁ ∈ c.U then c.w v₁ else c.μ₁.val (c.w v₁)) = v
        simp only [hw_not_U, ↓reduceIte]
        rw [← hv₂_eq, c.μ₁.prop v]
      exact hv_ne_p hp_eq.symm
    · exfalso
      by_cases hvw : v = c.w v₁
      · subst hvw
        have hp_eq : c.pStar z hzR = c.w v₁ := by simp only [pStar, v₁, hvU, ↓reduceIte]
        exact hv_ne_p hp_eq.symm
      · have hge := c.rank_U_ge_M_of_R0 hz hvU hvw
        omega
  refine ⟨hsub, ?_⟩
  have hcard_le := Finset.card_le_card hsub
  have hW_card := c.card_W_win hzR hd
  dsimp [dNon]
  by_cases hp_in : c.pStar z hzR ∈ c.W_win z
  · have hint : c.W_win z ∩ {c.pStar z hzR} = {c.pStar z hzR} := by
      ext w'; simp only [Finset.mem_inter, Finset.mem_singleton, and_iff_right_iff_imp]
      rintro rfl; exact hp_in
    rw [Finset.card_erase_of_mem hp_in, hW_card] at hcard_le
    rw [hint, Finset.card_singleton]; omega
  · have hint : c.W_win z ∩ {c.pStar z hzR} = ∅ := by
      ext w'; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro hw' heq; exact hp_in (heq ▸ hw')
    rw [Finset.erase_eq_of_notMem hp_in, hW_card] at hcard_le
    rw [hint, Finset.card_empty]; omega

/-! ### 2. Lemma D (`master_global_deficit_zero` — Unconditional Global Collapse) -/

/-- Color `uStar z := w (yStar z)` of `z ∈ R₀` (shown in `Lemma D(4)` to lie in `U`). -/
noncomputable def uStar (z : Fin n) (hz : z ∈ c.R₀) : Fin n :=
  c.w (c.yStar z (c.R₀_subset_R hz))

/-- **Lemma D (`master_global_deficit_zero`)**: Unconditionally on `OddCounterexampleCtx n k`:
1. `U.card = 3` and `R.card = 2 * (k - 1)`,
2. `∀ z ∈ R₀, 3 ≤ dH z`,
3. `∀ y ∈ R₁, hasU y ∧ dNon y = 0`,
4. `∀ z ∈ R₀, uStar z ∈ U ∧ uStar z ∈ W_win z`. -/
lemma master_global_deficit_zero :
    c.U.card = 3 ∧
    c.R.card = 2 * (k - 1) ∧
    (∀ z ∈ c.R₀, 3 ≤ c.dH z) ∧
    (∀ y ∈ c.R₁, c.hasU y ∧ c.dNon y = 0) ∧
    (∀ (z : Fin n) (hz : z ∈ c.R₀), c.uStar z hz ∈ c.U ∧ c.uStar z hz ∈ c.W_win z) := by
  let term : Fin n → ℤ := fun x ↦
    (c.dH x : ℤ) + 2 * (c.dU x : ℤ) - (c.U.card : ℤ) - (c.dNon x : ℤ)
  have hU_ge3 := c.card_U_ge_three
  have h_le_zero : ∀ x ∈ c.R, term x ≤ 0 := by
    intro x hxR
    have hx_un : x ∈ c.R₀ ∪ c.R₁ := by rwa [c.union_R₀_R₁]
    rcases Finset.mem_union.mp hx_un with hx₀ | hx₁
    · have hdU0 := c.dU_eq_zero_of_mem_R₀ hx₀
      have hd_pos := c.dH_pos_of_mem_R hxR
      by_cases hd3 : 3 ≤ c.dH x
      · have hwin := (c.window_non_edge_deficit hx₀ hd3).2
        have hint_le : (c.W_win x ∩ {c.pStar x hxR}).card ≤ 1 := by
          refine le_trans (Finset.card_le_card Finset.inter_subset_right) ?_
          simp
        dsimp [term]; omega
      · dsimp [term]; omega
    · have hdH1 := (c.dH_eq_one_of_mem_R₁ hx₁).2
      have hdU_le := c.dU_le_one hxR
      dsimp [term]; omega
  -- Sum of `≤ 0` terms is `0`, so every term is `0`!
  have h_sum_nonpos : ∀ (S : Finset (Fin n)), S ⊆ c.R → ∑ y ∈ S, term y ≤ 0 := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have ha_le := h_le_zero a (hS (Finset.mem_cons_self a s))
      have hs_le := ih (fun w' hw' ↦ hS (Finset.mem_cons_of_mem hw'))
      omega
  have h_eq_zero : ∀ x ∈ c.R, term x = 0 := by
    intro x hxR
    by_contra hne
    have hlt : term x < 0 := lt_of_le_of_ne (h_le_zero x hxR) hne
    have hsum_er : ∑ y ∈ c.R.erase x, term y ≤ 0 :=
      h_sum_nonpos (c.R.erase x) (Finset.erase_subset x c.R)
    have hsum_tot := c.sum_deficit_eq_zero
    change ∑ y ∈ c.R, term y = 0 at hsum_tot
    rw [← Finset.add_sum_erase _ _ hxR] at hsum_tot
    omega
  -- `c.R` is nonempty (`|A u₀| = k - 1 ≥ 2`):
  obtain ⟨u₀, hu₀U, _⟩ := c.exists_mem_U_ne ⟨0, by have := c.hn; omega⟩
  have hA_card := c.card_A hu₀U
  have hk3 := c.hk
  obtain ⟨x₀, hx₀A⟩ := Finset.card_pos.mp (by omega : 0 < (c.A u₀).card)
  have hx₀R : x₀ ∈ c.R := (Finset.mem_filter.mp hx₀A).1
  have hU_eq3 : c.U.card = 3 := by
    have hz0 := h_eq_zero x₀ hx₀R
    have hx_un : x₀ ∈ c.R₀ ∪ c.R₁ := by rwa [c.union_R₀_R₁]
    rcases Finset.mem_union.mp hx_un with hx₀ | hx₁
    · have hdU0 := c.dU_eq_zero_of_mem_R₀ hx₀
      by_cases hd3 : 3 ≤ c.dH x₀
      · have hwin := (c.window_non_edge_deficit hx₀ hd3).2
        have hint_le : (c.W_win x₀ ∩ {c.pStar x₀ hx₀R}).card ≤ 1 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
        dsimp [term] at hz0; omega
      · dsimp [term] at hz0; omega
    · have hdH1 := (c.dH_eq_one_of_mem_R₁ hx₁).2
      have hdU_le := c.dU_le_one hx₀R
      dsimp [term] at hz0; omega
  have hR_card : c.R.card = 2 * (k - 1) := by
    have hRU := c.card_RU; omega
  have hR0_dH : ∀ z ∈ c.R₀, 3 ≤ c.dH z := by
    intro z hz
    have hz0 := h_eq_zero z (c.R₀_subset_R hz)
    have hdU0 := c.dU_eq_zero_of_mem_R₀ hz
    dsimp [term] at hz0; omega
  have hR1_props : ∀ y ∈ c.R₁, c.hasU y ∧ c.dNon y = 0 := by
    intro y hy
    have hyR := c.R₁_subset_R hy
    have hz0 := h_eq_zero y hyR
    have hdH1 := (c.dH_eq_one_of_mem_R₁ hy).2
    have hdU_le := c.dU_le_one hyR
    dsimp [term] at hz0
    have hdU1 : c.dU y = 1 := by omega
    exact ⟨(c.dU_eq_one_iff_hasU hyR).mp hdU1, by omega⟩
  refine ⟨hU_eq3, hR_card, hR0_dH, hR1_props, ?_⟩
  intro z hz
  have hzR := c.R₀_subset_R hz
  have hd3 := hR0_dH z hz
  have hz0 := h_eq_zero z hzR
  have hdU0 := c.dU_eq_zero_of_mem_R₀ hz
  dsimp [term] at hz0
  have hdNon_eq : c.dNon z = c.dH z - 3 := by omega
  obtain ⟨hsub_win, hwin_ineq⟩ := c.window_non_edge_deficit hz hd3
  have hint_le : (c.W_win z ∩ {c.pStar z hzR}).card ≤ 1 :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
  have hint_eq1 : (c.W_win z ∩ {c.pStar z hzR}).card = 1 := by omega
  have hp_in_win : c.pStar z hzR ∈ c.W_win z := by
    by_contra hnot
    have he : c.W_win z ∩ {c.pStar z hzR} = ∅ := by
      ext w'; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro hw' h; exact hnot (h ▸ hw')
    rw [he, Finset.card_empty] at hint_eq1; omega
  -- Prove `w (yStar z) ∈ U` by ruling out `w (yStar z) ∈ R`:
  have hw_in_U : c.w (c.yStar z hzR) ∈ c.U := by
    by_contra hw_not_U
    have hwR : c.w (c.yStar z hzR) ∈ c.R := (c.mem_R_or_U _).resolve_right hw_not_U
    set v := c.pStar z hzR
    have hv_def : v = c.μ₁.val (c.w (c.yStar z hzR)) := by
      simp only [v, pStar, hw_not_U, ↓reduceIte]
    have hvR : v ∈ c.R := hv_def ▸ c.closed_R hwR
    have hv_not_non : v ∉ c.N_non z := by
      intro hv_non
      have hins : c.W_win z ⊆ c.N_non z := by
        intro w' hw'
        by_cases hwv : w' = v
        · exact hwv ▸ hv_non
        · exact hsub_win (Finset.mem_erase.mpr ⟨hwv, hw'⟩)
      have hc := Finset.card_le_card hins
      rw [c.card_W_win hzR hd3] at hc
      dsimp [dNon] at hdNon_eq; omega
    rcases (Finset.mem_filter.mp hp_in_win).2 with ⟨hv_ge, hv_le⟩
    have hd_le_k : c.dH z ≤ k := (c.dH_le_M_val hzR).1.trans (c.dH_le_M_val hzR).2
    have hv_ne_z : v ≠ z := by
      intro heq; rw [heq, c.p.partnerRank_self] at hv_le; have := c.hn; omega
    have hvz_lek : c.p.partnerRank v z ≤ k := by
      by_contra hgt
      exact hv_not_non (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv_ne_z, hvR⟩, by omega, by omega⟩)
    have hv_not_S : v ∉ c.S_block z := c.not_mem_S_block_of_W_win hz hd3 hp_in_win hvz_lek
    have hv_un : v ∈ c.R₀ ∪ c.R₁ := by rwa [c.union_R₀_R₁]
    rcases Finset.mem_union.mp hv_un with hv₀ | hv₁
    · -- `v ∈ R₀`: `dH v ≥ 3 ≥ 2`, two distinct neighbors `q₁ ≠ q₂ ∈ NH v` both equal `w (yStar z)`!
      have hd_v : 3 ≤ c.dH v := hR0_dH v hv₀
      have hdisj_Sv : Disjoint (c.S_block z) (c.S_block v) :=
        (c.S_block_eq_or_disjoint hz hv₀).resolve_left
          (fun heq ↦ hv_not_S (heq.symm ▸ c.self_mem_S_block hvR))
      obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩ :=
        Finset.one_lt_card.mp (by unfold dH at hd_v; omega : 1 < (c.NH v).card)
      have eq_w_of_NH : ∀ q ∈ c.NH v, q = c.w (c.yStar z hzR) := by
        intro q hq
        have hq_Sv : q ∈ c.S_block v := Finset.mem_union_left _ hq
        have hq_not_Sz : q ∉ c.S_block z := fun hm ↦
          Finset.disjoint_left.mp hdisj_Sv hm hq_Sv
        have hqR := (c.mem_NH_iff.mp hq).1
        have hexp_vq : c.Exposable2 v q :=
          (c.exposable2_iff_adj_of_R0 hv₀ hqR).mpr (c.mem_NH_iff.mp hq).2
        have hexp_zv₁ : c.Exposable2 z (c.yStar z hzR) :=
          (c.exposable2_iff_adj_of_R0 hz (c.mem_NH_iff.mp (c.yStar_spec hzR).1).1).mpr
            (c.mem_NH_iff.mp (c.yStar_spec hzR).1).2
        have hexp4 := c.exposable4_of_disjoint_clopen
          (c.S_block_subset_R hz) (c.S_block_subset_R hv₀) hdisj_Sv
          (fun a ha b hb hab ↦ c.S_block_clopen hz ha hb hab)
          (fun a ha b hb hab ↦ c.S_block_clopen hv₀ ha hb hab)
          (c.self_mem_S_block hzR) (Finset.mem_union_left _ (c.yStar_spec hzR).1)
          (c.self_mem_S_block hvR) hq_Sv hexp_zv₁ hexp_vq
        exact c.eq_w_yStar_of_exposable4_window hz hd3 hp_in_win hvz_lek hq_not_Sz hqR hexp4
      exact hq₁₂ ((eq_w_of_NH q₁ hq₁).trans (eq_w_of_NH q₂ hq₂).symm)
    · -- `v ∈ R₁`: `hasU v` + `E_Move4` on `Exposable4 v (μ₁ v) z (yStar z)`!
      obtain ⟨s', hs'U, hvs'⟩ := (hR1_props v hv₁).1
      obtain ⟨hv₂s'_k1, hv₂A, hv₂v_rk1, _, _⟩ := c.isolated_of_hasU hvR hs'U hvs'
      set v₁ := c.yStar z hzR
      set v₂ := c.μ₁.val v
      have hexp_raw := c.exposable4_outside_S_block hz hvR hv_not_S
      -- Permute `(v₁, v₂, z, v)` to `(v, v₂, z, v₁)`:
      have hexp_vv₂zv₁ : c.Exposable4 v v₂ z v₁ :=
        hexp_raw.perm_3412.perm_2134.perm_1324.perm_1243.perm_1324.perm_1243
      have h3_m4 := c.E_Move4 hexp_vv₂zv₁ hvz_lek hs'U hv₂A (c.w_mem_rem hs'U)
      rcases c.yStar_spec hzR with ⟨hv₁_NH, hv₁_rk⟩
      change c.p.partnerRank z v₁ = c.M_val z hzR at hv₁_rk
      have hd_le_M : c.dH z ≤ c.M_val z hzR := (c.dH_le_M_val hzR).1
      rcases h3_m4 with ⟨h_zv₂, h_v₂z⟩ | ⟨h_zv₁, _⟩ | ⟨h_v₂v₁, _⟩
      · have h_edge : c.IsHkEdge z v₂ := ⟨fun h ↦
          Finset.disjoint_left.mp c.disj_R₀_R₁ hz (h.symm ▸ c.closed_R₁ hv₁),
          by omega, by omega⟩
        exact c.no_hkEdge_R₀_R₁ hz (c.closed_R₁ hv₁) h_edge
      · omega
      · have hv₁_pos := c.p.partnerRank_pos v₂ v₁
        have hv₂v₁_eq1 : c.p.partnerRank v₂ v₁ = 1 := by omega
        have hv₁_eq_v : v₁ = v := c.p.partnerRank_injective v₂ (hv₂v₁_eq1.trans hv₂v_rk1.symm)
        have hv₁_in_R₁ : v₁ ∈ c.R₁ := by rwa [hv₁_eq_v]
        exact Finset.disjoint_left.mp c.disj_R₀_R₁ (c.NH_subset_R₀ hz hv₁_NH) hv₁_in_R₁
  have hp_eq_u : c.pStar z hzR = c.uStar z hz := by
    simp only [pStar, uStar, hw_in_U, ↓reduceIte]
  exact ⟨hw_in_U, hp_eq_u ▸ hp_in_win⟩

lemma card_U_eq_three : c.U.card = 3 := c.master_global_deficit_zero.1

lemma card_R_eq : c.R.card = 2 * (k - 1) := c.master_global_deficit_zero.2.1

lemma dH_ge_three_of_R0 {z : Fin n} (hz : z ∈ c.R₀) : 3 ≤ c.dH z :=
  c.master_global_deficit_zero.2.2.1 z hz

lemma hasU_and_dNon_zero_of_R1 {y : Fin n} (hy : y ∈ c.R₁) : c.hasU y ∧ c.dNon y = 0 :=
  c.master_global_deficit_zero.2.2.2.1 y hy

lemma uStar_spec {z : Fin n} (hz : z ∈ c.R₀) :
    c.uStar z hz ∈ c.U ∧
    k + 1 ≤ c.p.partnerRank z (c.uStar z hz) ∧
    c.p.partnerRank z (c.uStar z hz) ≤ k + c.dH z - 2 := by
  obtain ⟨huU, hwin⟩ := c.master_global_deficit_zero.2.2.2.2 z hz
  rcases (Finset.mem_filter.mp hwin).2 with ⟨h1, h2⟩
  exact ⟨huU, h1, h2⟩

lemma eq_uStar_iff {z u : Fin n} (hz : z ∈ c.R₀) (hu : u ∈ c.U) :
    c.p.partnerRank z u ≤ k + c.dH z - 2 ↔ u = c.uStar z hz := by
  constructor
  · intro hle
    by_contra hne
    have hge := c.rank_U_ge_M_of_R0 hz hu hne
    have hd_le := (c.dH_le_M_val (c.R₀_subset_R hz)).1
    have hd3 := c.dH_ge_three_of_R0 hz
    omega
  · rintro rfl
    exact (c.uStar_spec hz).2.2

/-- Structure of the 3-cycle `w` on `c.U` (`|U| = 3`): for any `u ∈ U`,
`U = {winv u, u, w u}` with pairwise distinct elements and `w (w u) = winv u`. -/
lemma U_eq_triple {u : Fin n} (hu : u ∈ c.U) :
    c.U = {c.winv u, u, c.w u} ∧
    c.winv u ≠ u ∧ u ≠ c.w u ∧ c.winv u ≠ c.w u ∧
    c.w (c.w u) = c.winv u ∧ c.winv (c.winv u) = c.w u := by
  have hwu_U : c.w u ∈ c.U := (c.move1a hu).1
  have hwinv_U : c.winv u ∈ c.U := c.winv_mem hu
  have n1 : c.winv u ≠ u := c.winv_ne_self hu
  have n2 : u ≠ c.w u := (c.w_ne_self u).symm
  have n3 : c.winv u ≠ c.w u := fun h ↦
    c.w_no_two_cycle hwinv_U (by rw [c.w_winv hu, h])
  have hsub : ({c.winv u, u, c.w u} : Finset (Fin n)) ⊆ c.U := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({c.winv u, u, c.w u} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [n1, n3]),
      Finset.card_insert_of_notMem (by simp [n2]), Finset.card_singleton]
  have hU_eq : c.U = {c.winv u, u, c.w u} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [c.card_U_eq_three, hcard3])).symm
  have hww_mem : c.w (c.w u) ∈ ({c.winv u, u, c.w u} : Finset (Fin n)) :=
    hU_eq ▸ (c.move1a hwu_U).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hww_mem
  have hww : c.w (c.w u) = c.winv u := by
    rcases hww_mem with h | h | h
    · exact h
    · exact (c.w_no_two_cycle hu h).elim
    · exact (c.w_ne_self (c.w u) h).elim
  have hwinv2 : c.winv (c.winv u) = c.w u := by
    have := congrArg c.winv hww.symm
    rwa [c.winv_w hwu_U] at this
  exact ⟨hU_eq, n1, n2, n3, hww, hwinv2⟩

/-! ### 3. Lemma E (`block_color_and_protected_core`) -/

/-- Protected vertices in `R₀` for color `u ∈ U`: `z ∈ R₀` having `y ∈ NH z` with
`partnerRank y u = k + 1` and `2 ≤ partnerRank y z`. -/
noncomputable def U_prot_all (u : Fin n) : Finset (Fin n) :=
  c.R₀.filter (fun z ↦ ∃ y ∈ c.NH z, c.p.partnerRank y u = k + 1 ∧ 2 ≤ c.p.partnerRank y z)

/-- Helper 1 of `Lemma E`: if `z ∈ R₀` and `y ∈ NH z` satisfies `dH z - 1 ≤ partnerRank z y`,
then `w y = uStar z` (`partnerRank y (uStar z) = k + 1`). -/
lemma w_eq_uStar_of_rank_ge {z y : Fin n} (hz : z ∈ c.R₀) (hy : y ∈ c.NH z)
    (hrk : c.dH z - 1 ≤ c.p.partnerRank z y) :
    c.w y = c.uStar z hz := by
  by_contra hne
  obtain ⟨huU, _, hle⟩ := c.uStar_spec hz
  have hge := c.rank_U_ge_of_adj_R0 hz hy huU (Ne.symm hne)
  have hd3 := c.dH_ge_three_of_R0 hz
  omega

/-- Helper 2 of `Lemma E`: if `y ∈ R₀` satisfies `partnerRank y u₀ = k + 1` (`u₀ ∈ U`), then
every `z ∈ NH y` with `2 ≤ partnerRank y z` satisfies `partnerRank z u₀ = k + 1`
(hence `uStar z = u₀`). -/
lemma rk_eq_k1_and_uStar_eq_of_adj {y z u₀ : Fin n} (hy : y ∈ c.R₀) (hu₀ : u₀ ∈ c.U)
    (hy_k1 : c.p.partnerRank y u₀ = k + 1) (hz : z ∈ c.NH y)
    (hyz_ge2 : 2 ≤ c.p.partnerRank y z) :
    c.p.partnerRank z u₀ = k + 1 ∧ c.uStar z (c.NH_subset_R₀ hy hz) = u₀ := by
  have hz₀ : z ∈ c.R₀ := c.NH_subset_R₀ hy hz
  have hwz_eq : c.w z = u₀ := by
    by_contra hne
    have hge := c.rank_U_ge_of_adj_R0 hy hz hu₀ (Ne.symm hne)
    omega
  have hzk1 : c.p.partnerRank z u₀ = k + 1 := (c.eq_w_iff z u₀).mpr hwz_eq.symm
  have hd3 := c.dH_ge_three_of_R0 hz₀
  have hu_eq : u₀ = c.uStar z hz₀ := (c.eq_uStar_iff hz₀ hu₀).mp (by omega)
  exact ⟨hzk1, hu_eq.symm⟩

/-- On any `T ⊆ NH y` (`y ∈ R₀`) where `partnerRank y u₀ = k + 1`, at most `1` element of `T`
fails `partnerRank z u₀ = k + 1` (and at most `1` element fails `2 ≤ partnerRank y z`). -/
lemma card_filter_not_rk2_le_one (y : Fin n) (T : Finset (Fin n)) :
    (T.filter (fun z ↦ ¬ 2 ≤ c.p.partnerRank y z)).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro z₁ z₂ hz₁ hz₂
  have p1 := c.p.partnerRank_pos y z₁
  have p2 := c.p.partnerRank_pos y z₂
  have l1 := (Finset.mem_filter.mp hz₁).2
  have l2 := (Finset.mem_filter.mp hz₂).2
  exact c.p.partnerRank_injective y (by omega)

/-- **Lemma E (`block_color_and_protected_core`)**: For every `a ∈ R₀` (`u^* := uStar a`):
1. `∀ z ∈ S_block a, uStar z = u^*`,
2. `Disjoint (S_block a) (A u^*)`,
3. `3 * (S_block a \ U_prot_all u^*).card ≤ (S_block a).card`,
4. `S_block a ∩ A (winv u^*) ⊆ S_block a \ U_prot_all u^*`. -/
lemma block_color_and_protected_core {a : Fin n} (ha : a ∈ c.R₀) :
    (∀ (z : Fin n) (hz : z ∈ c.S_block a),
      c.uStar z (c.S_block_subset_R₀ ha hz) = c.uStar a ha) ∧
    Disjoint (c.S_block a) (c.A (c.uStar a ha)) ∧
    3 * (c.S_block a \ c.U_prot_all (c.uStar a ha)).card ≤ (c.S_block a).card ∧
    c.S_block a ∩ c.A (c.winv (c.uStar a ha)) ⊆ c.S_block a \ c.U_prot_all (c.uStar a ha) := by
  set u_st := c.uStar a ha
  have hu_st_U : u_st ∈ c.U := (c.uStar_spec ha).1
  have hd3 := c.dH_ge_three_of_R0 ha
  -- Pick `v₀ ∈ NH a` with `dH a - 1 ≤ partnerRank a v₀`:
  obtain ⟨v₀, hv₀_NH, _, _, _, hv₀_rk, _⟩ :=
    c.exists_two_rank_ge_card_sub_one a (c.NH a) (by unfold dH at hd3; omega)
  have hv₀₀ : v₀ ∈ c.R₀ := c.NH_subset_R₀ ha hv₀_NH
  have hv₀_w : c.w v₀ = u_st := c.w_eq_uStar_of_rank_ge ha hv₀_NH hv₀_rk
  have hv₀_k1 : c.p.partnerRank v₀ u_st = k + 1 := (c.eq_w_iff v₀ u_st).mpr hv₀_w.symm
  -- Parts (1) and (3) by Clique/Biclique dichotomy on `S_block a`:
  have h13 : (∀ (z : Fin n) (hz : z ∈ c.S_block a),
        c.uStar z (c.S_block_subset_R₀ ha hz) = u_st) ∧
      3 * (c.S_block a \ c.U_prot_all u_st).card ≤ (c.S_block a).card := by
    rcases c.clopen_clique_or_biclique_of_R0 ha with hbi | hcl
    · -- Biclique `K_{d, d}` (`P = NH (μ₁ a)`, `Q = NH a`, `v₀ ∈ Q`):
      obtain ⟨hdisj, hdP, hdQ, hS_card, _, _, hPQ_adj, hdH_eq⟩ := hbi
      set P := c.NH (c.μ₁.val a)
      set Q := c.NH a
      have hP_in_NH_v₀ : ∀ p ∈ P, p ∈ c.NH v₀ := fun p hp ↦
        c.mem_NH_iff.mpr ⟨(c.mem_NH_iff.mp hp).1, (hPQ_adj p hp v₀ hv₀_NH).symm⟩
      -- At most 1 vertex of `P` has `rk v₀ p < 2`; all others lie in `P_good` (`rk p u_st = k + 1`) AND `U_prot_all u_st`!
      let P_rk2 := P.filter (fun p ↦ 2 ≤ c.p.partnerRank v₀ p)
      have hP_rk2_card : c.dH a - 1 ≤ P_rk2.card := by
        have hbad := c.card_filter_not_rk2_le_one v₀ P
        have hpart : P = P_rk2 ∪ P.filter (fun p ↦ ¬ 2 ≤ c.p.partnerRank v₀ p) := by
          ext p; simp only [P_rk2, Finset.mem_union, Finset.mem_filter]; tauto
        have hd_part : Disjoint P_rk2 (P.filter (fun p ↦ ¬ 2 ≤ c.p.partnerRank v₀ p)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hs := congrArg Finset.card hpart
        rw [Finset.card_union_of_disjoint hd_part, hdP] at hs; omega
      obtain ⟨p₁, hp₁_rk2⟩ := Finset.card_pos.mp (by omega : 0 < P_rk2.card)
      have hp₁P : p₁ ∈ P := (Finset.mem_filter.mp hp₁_rk2).1
      have hp₁₀ : p₁ ∈ c.R₀ := c.NH_subset_R₀ (c.closed_R₀ ha) hp₁P
      have hp₁_k1 : c.p.partnerRank p₁ u_st = k + 1 :=
        (c.rk_eq_k1_and_uStar_eq_of_adj hv₀₀ hu_st_U hv₀_k1 (hP_in_NH_v₀ p₁ hp₁P)
          (Finset.mem_filter.mp hp₁_rk2).2).1
      have hQ_in_NH_p₁ : ∀ q ∈ Q, q ∈ c.NH p₁ := fun q hq ↦
        c.mem_NH_iff.mpr ⟨(c.mem_NH_iff.mp hq).1, hPQ_adj p₁ hp₁P q hq⟩
      let Q_rk2 := Q.filter (fun q ↦ 2 ≤ c.p.partnerRank p₁ q)
      have hQ_rk2_card : c.dH a - 1 ≤ Q_rk2.card := by
        have hbad := c.card_filter_not_rk2_le_one p₁ Q
        have hpart : Q = Q_rk2 ∪ Q.filter (fun q ↦ ¬ 2 ≤ c.p.partnerRank p₁ q) := by
          ext q; simp only [Q_rk2, Finset.mem_union, Finset.mem_filter]; tauto
        have hd_part : Disjoint Q_rk2 (Q.filter (fun q ↦ ¬ 2 ≤ c.p.partnerRank p₁ q)) := by
          rw [Finset.disjoint_left]; intro q h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hs := congrArg Finset.card hpart
        rw [Finset.card_union_of_disjoint hd_part, hdQ] at hs; omega
      refine ⟨?_, ?_⟩
      · -- (1) Color constancy across `P` and `Q`:
        intro z hz
        rcases Finset.mem_union.mp hz with hQ | hP
        · -- `z ∈ Q`: `NH z = P` (contains `P`), pick 2 elements of `P` with `rk z p ≥ d - 1`; one is in `P_rk2`!
          have hz₀ := c.S_block_subset_R₀ ha hz
          have hd_z : c.dH z = c.dH a := (hdH_eq z hz).1
          obtain ⟨x₁, hx₁P, x₂, hx₂P, hx₁₂, hr₁, hr₂⟩ :=
            c.exists_two_rank_ge_card_sub_one z P (by rw [hdP]; omega)
          rw [hdP, ← hd_z] at hr₁ hr₂
          have h_one_in : x₁ ∈ P_rk2 ∨ x₂ ∈ P_rk2 := by
            by_contra hboth; push Not at hboth
            have hsub2 : ({x₁, x₂} : Finset (Fin n)) ⊆ P.filter (fun p ↦ ¬ 2 ≤ c.p.partnerRank v₀ p) := by
              intro w' hw'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
              rcases hw' with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hx₁P, fun h2 ↦ hboth.1 (Finset.mem_filter.mpr ⟨hx₁P, h2⟩)⟩
              · exact Finset.mem_filter.mpr ⟨hx₂P, fun h2 ↦ hboth.2 (Finset.mem_filter.mpr ⟨hx₂P, h2⟩)⟩
            have hc2 := le_trans (Finset.card_le_card hsub2) (c.card_filter_not_rk2_le_one v₀ P)
            rw [Finset.card_pair hx₁₂] at hc2; omega
          rcases h_one_in with hm1 | hm2
          · have hx₁_NH : x₁ ∈ c.NH z :=
              c.mem_NH_iff.mpr ⟨(c.mem_NH_iff.mp hx₁P).1, (hPQ_adj x₁ hx₁P z hQ).symm⟩
            have hwx₁ : c.w x₁ = u_st := ((c.eq_w_iff x₁ u_st).mp
              (c.rk_eq_k1_and_uStar_eq_of_adj hv₀₀ hu_st_U hv₀_k1 (hP_in_NH_v₀ x₁ hx₁P)
                (Finset.mem_filter.mp hm1).2).1).symm
            exact (c.w_eq_uStar_of_rank_ge hz₀ hx₁_NH hr₁).symm.trans hwx₁
          · have hx₂_NH : x₂ ∈ c.NH z :=
              c.mem_NH_iff.mpr ⟨(c.mem_NH_iff.mp hx₂P).1, (hPQ_adj x₂ hx₂P z hQ).symm⟩
            have hwx₂ : c.w x₂ = u_st := ((c.eq_w_iff x₂ u_st).mp
              (c.rk_eq_k1_and_uStar_eq_of_adj hv₀₀ hu_st_U hv₀_k1 (hP_in_NH_v₀ x₂ hx₂P)
                (Finset.mem_filter.mp hm2).2).1).symm
            exact (c.w_eq_uStar_of_rank_ge hz₀ hx₂_NH hr₂).symm.trans hwx₂
        · -- `z ∈ P`: symmetric using `Q_rk2`!
          have hz₀ := c.S_block_subset_R₀ ha hz
          have hd_z : c.dH z = c.dH a := (hdH_eq z hz).1
          obtain ⟨y₁, hy₁Q, y₂, hy₂Q, hy₁₂, hr₁, hr₂⟩ :=
            c.exists_two_rank_ge_card_sub_one z Q (by rw [hdQ]; omega)
          rw [hdQ, ← hd_z] at hr₁ hr₂
          have h_one_in : y₁ ∈ Q_rk2 ∨ y₂ ∈ Q_rk2 := by
            by_contra hboth; push Not at hboth
            have hsub2 : ({y₁, y₂} : Finset (Fin n)) ⊆ Q.filter (fun q ↦ ¬ 2 ≤ c.p.partnerRank p₁ q) := by
              intro w' hw'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
              rcases hw' with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hy₁Q, fun h2 ↦ hboth.1 (Finset.mem_filter.mpr ⟨hy₁Q, h2⟩)⟩
              · exact Finset.mem_filter.mpr ⟨hy₂Q, fun h2 ↦ hboth.2 (Finset.mem_filter.mpr ⟨hy₂Q, h2⟩)⟩
            have hc2 := le_trans (Finset.card_le_card hsub2) (c.card_filter_not_rk2_le_one p₁ Q)
            rw [Finset.card_pair hy₁₂] at hc2; omega
          rcases h_one_in with hm1 | hm2
          · have hy₁_NH : y₁ ∈ c.NH z :=
              c.mem_NH_iff.mpr ⟨(c.mem_NH_iff.mp hy₁Q).1, hPQ_adj z hP y₁ hy₁Q⟩
            have hwy₁ : c.w y₁ = u_st := ((c.eq_w_iff y₁ u_st).mp
              (c.rk_eq_k1_and_uStar_eq_of_adj hp₁₀ hu_st_U hp₁_k1 (hQ_in_NH_p₁ y₁ hy₁Q)
                (Finset.mem_filter.mp hm1).2).1).symm
            exact (c.w_eq_uStar_of_rank_ge hz₀ hy₁_NH hr₁).symm.trans hwy₁
          · have hy₂_NH : y₂ ∈ c.NH z :=
              c.mem_NH_iff.mpr ⟨(c.mem_NH_iff.mp hy₂Q).1, hPQ_adj z hP y₂ hy₂Q⟩
            have hwy₂ : c.w y₂ = u_st := ((c.eq_w_iff y₂ u_st).mp
              (c.rk_eq_k1_and_uStar_eq_of_adj hp₁₀ hu_st_U hp₁_k1 (hQ_in_NH_p₁ y₂ hy₂Q)
                (Finset.mem_filter.mp hm2).2).1).symm
            exact (c.w_eq_uStar_of_rank_ge hz₀ hy₂_NH hr₂).symm.trans hwy₂
      · -- (3) `P_rk2 ∪ Q_rk2 ⊆ U_prot_all u_st`, so `|S_block a \ U_prot_all u_st| ≤ 2` while `|S_block a| = 2d ≥ 6`!
        have hsub_bad : c.S_block a \ c.U_prot_all u_st ⊆
            P.filter (fun p ↦ ¬ 2 ≤ c.p.partnerRank v₀ p) ∪
            Q.filter (fun q ↦ ¬ 2 ≤ c.p.partnerRank p₁ q) := by
          intro z hz_bad
          rcases Finset.mem_sdiff.mp hz_bad with ⟨hz_S, hz_not_prot⟩
          have hz₀ := c.S_block_subset_R₀ ha hz_S
          rcases Finset.mem_union.mp hz_S with hQ | hP
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hQ, fun h2 ↦ hz_not_prot ?_⟩)
            refine Finset.mem_filter.mpr ⟨hz₀, p₁, ?_, hp₁_k1, h2⟩
            exact c.mem_NH_iff.mpr ⟨(c.mem_NH_iff.mp hp₁P).1, (hPQ_adj p₁ hp₁P z hQ).symm⟩
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, fun h2 ↦ hz_not_prot ?_⟩)
            refine Finset.mem_filter.mpr ⟨hz₀, v₀, ?_, hv₀_k1, h2⟩
            exact c.mem_NH_iff.mpr ⟨(c.mem_NH_iff.mp hv₀_NH).1, hPQ_adj z hP v₀ hv₀_NH⟩
        have hbad_le : (c.S_block a \ c.U_prot_all u_st).card ≤ 2 := by
          have hc := Finset.card_le_card hsub_bad
          have hu := Finset.card_union_le
            (P.filter (fun p ↦ ¬ 2 ≤ c.p.partnerRank v₀ p))
            (Q.filter (fun q ↦ ¬ 2 ≤ c.p.partnerRank p₁ q))
          have hb1 := c.card_filter_not_rk2_le_one v₀ P
          have hb2 := c.card_filter_not_rk2_le_one p₁ Q
          omega
        rw [hS_card]; omega
    · -- Clique `K_{d + 1}` (`|S_block a| = d + 1 ≥ 4`):
      obtain ⟨_, _, hS_card, hclique, hNH_cl⟩ := hcl
      let K_star := (c.S_block a).filter (fun y ↦ c.p.partnerRank y u_st = k + 1)
      have hv₀_S : v₀ ∈ c.S_block a := Finset.mem_union_left _ hv₀_NH
      have hK_star_card : c.dH a ≤ K_star.card := by
        -- `insert v₀ ((NH v₀).filter (2 ≤ rk v₀ ·)) ⊆ K_star`, and `NH v₀ = (S_block a).erase v₀` has size `dH a`:
        have hNH_v₀ : c.NH v₀ = (c.S_block a).erase v₀ := (hNH_cl v₀ hv₀_S).1
        let G_v₀ := (c.NH v₀).filter (fun z ↦ 2 ≤ c.p.partnerRank v₀ z)
        have hG_card : c.dH a - 1 ≤ G_v₀.card := by
          have hb := c.card_filter_not_rk2_le_one v₀ (c.NH v₀)
          have hp : c.NH v₀ = G_v₀ ∪ (c.NH v₀).filter (fun z ↦ ¬ 2 ≤ c.p.partnerRank v₀ z) := by
            ext z; simp only [G_v₀, Finset.mem_union, Finset.mem_filter]; tauto
          have hd : Disjoint G_v₀ ((c.NH v₀).filter (fun z ↦ ¬ 2 ≤ c.p.partnerRank v₀ z)) := by
            rw [Finset.disjoint_left]; intro z h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hs := congrArg Finset.card hp
          have hc_v₀ : (c.NH v₀).card = c.dH a := (hNH_cl v₀ hv₀_S).2.1
          rw [Finset.card_union_of_disjoint hd, hc_v₀] at hs; omega
        have hsub_K : insert v₀ G_v₀ ⊆ K_star := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hG
          · exact Finset.mem_filter.mpr ⟨hv₀_S, hv₀_k1⟩
          · rcases Finset.mem_filter.mp hG with ⟨hz_NH, h2⟩
            exact Finset.mem_filter.mpr ⟨c.NH_subset_S_block ha hv₀_S hz_NH,
              (c.rk_eq_k1_and_uStar_eq_of_adj hv₀₀ hu_st_U hv₀_k1 hz_NH h2).1⟩
        have hv₀_not_G : v₀ ∉ G_v₀ := fun hm ↦ c.self_not_mem_NH v₀ (Finset.mem_filter.mp hm).1
        have hc := Finset.card_le_card hsub_K
        rw [Finset.card_insert_of_notMem hv₀_not_G] at hc; omega
      refine ⟨?_, ?_⟩
      · -- (1) Color constancy on `K_{d + 1}`:
        intro z hz
        have hz₀ := c.S_block_subset_R₀ ha hz
        by_cases hzK : z ∈ K_star
        · have hzk1 := (Finset.mem_filter.mp hzK).2
          have hd_z := c.dH_ge_three_of_R0 hz₀
          exact ((c.eq_uStar_iff hz₀ hu_st_U).mp (by omega)).symm
        · -- `z ∉ K_star`, so `K_star ⊆ (S_block a).erase z = NH z` (`|K_star| = d` inside size `d`!), hence `NH z = K_star`!
          have hsub_NH : K_star ⊆ c.NH z := by
            rw [(hNH_cl z hz).1]
            intro y hy
            exact Finset.mem_erase.mpr ⟨fun h ↦ hzK (h ▸ hy), (Finset.mem_filter.mp hy).1⟩
          obtain ⟨y₁, hy₁_NH, _, _, _, hr₁, _⟩ :=
            c.exists_two_rank_ge_card_sub_one z (c.NH z) (by
              have := (hNH_cl z hz).2.1; unfold dH at this hd3; omega)
          have hNH_eq_K : c.NH z = K_star := (Finset.eq_of_subset_of_card_le hsub_NH (by
            have hc := (hNH_cl z hz).2.1; unfold dH at hc hK_star_card; omega)).symm
          have hd_z : c.dH z = (c.NH z).card := rfl
          rw [← hd_z] at hr₁
          have hy₁_k1 := (Finset.mem_filter.mp (hNH_eq_K ▸ hy₁_NH)).2
          have hwy₁ : c.w y₁ = u_st := ((c.eq_w_iff y₁ u_st).mp hy₁_k1).symm
          exact (c.w_eq_uStar_of_rank_ge hz₀ hy₁_NH hr₁).symm.trans hwy₁
      · -- (3) At most 1 vertex in `S_block a \ U_prot_all u_st` (`|K_star| ≥ d ≥ 3`):
        have hbad_le1 : (c.S_block a \ c.U_prot_all u_st).card ≤ 1 := by
          rw [Finset.card_le_one_iff]
          intro z₁ z₂ hz₁ hz₂
          by_contra hne
          have hrem_pos : 0 < ((K_star.erase z₁).erase z₂).card := by
            have card_er : ∀ (s : Finset (Fin n)) (x : Fin n), s.card ≤ (s.erase x).card + 1 := by
              intro s x
              by_cases hx : x ∈ s
              · have := Finset.card_erase_add_one hx; omega
              · rw [Finset.erase_eq_of_notMem hx]; omega
            have c1 := card_er K_star z₁
            have c2 := card_er (K_star.erase z₁) z₂
            have := hd3; unfold dH at this hK_star_card; omega
          obtain ⟨y, hy_er⟩ := Finset.card_pos.mp hrem_pos
          have hy_ne_2 : y ≠ z₂ := Finset.ne_of_mem_erase hy_er
          have hy_ne_1 : y ≠ z₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy_er)
          have hyK : y ∈ K_star := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er)
          rcases Finset.mem_filter.mp hyK with ⟨hyS, hy_k1⟩
          rcases Finset.mem_sdiff.mp hz₁ with ⟨hz₁S, hz₁_np⟩
          rcases Finset.mem_sdiff.mp hz₂ with ⟨hz₂S, hz₂_np⟩
          have hy_NH1 : y ∈ c.NH z₁ := c.mem_NH_iff.mpr
            ⟨c.S_block_subset_R ha hyS, hclique z₁ hz₁S y hyS hy_ne_1.symm⟩
          have hy_NH2 : y ∈ c.NH z₂ := c.mem_NH_iff.mpr
            ⟨c.S_block_subset_R ha hyS, hclique z₂ hz₂S y hyS hy_ne_2.symm⟩
          have hrk1 : c.p.partnerRank y z₁ = 1 := by
            have hp := c.p.partnerRank_pos y z₁
            by_contra hn1
            exact hz₁_np (Finset.mem_filter.mpr
              ⟨c.S_block_subset_R₀ ha hz₁S, y, hy_NH1, hy_k1, by omega⟩)
          have hrk2 : c.p.partnerRank y z₂ = 1 := by
            have hp := c.p.partnerRank_pos y z₂
            by_contra hn1
            exact hz₂_np (Finset.mem_filter.mpr
              ⟨c.S_block_subset_R₀ ha hz₂S, y, hy_NH2, hy_k1, by omega⟩)
          exact hne (c.p.partnerRank_injective y (hrk1.trans hrk2.symm))
        rw [hS_card]; omega
  refine ⟨h13.1, ?_, h13.2, ?_⟩
  · -- (2) `Disjoint (S_block a) (A u_st)`:
    rw [Finset.disjoint_left]
    intro z hzS hzA
    have hz₀ := c.S_block_subset_R₀ ha hzS
    have hzR := c.R₀_subset_R hz₀
    have hu_eq : c.uStar z hz₀ = u_st := h13.1 z hzS
    have hzu_le : c.p.partnerRank z u_st ≤ k + c.dH z - 2 := hu_eq ▸ (c.uStar_spec hz₀).2.2
    rcases c.yStar_spec hzR with ⟨hy_NH, hy_rk⟩
    have hexp : c.Exposable2 z (c.yStar z hzR) :=
      (c.exposable2_iff_adj_of_R0 hz₀ (c.mem_NH_iff.mp hy_NH).1).mpr (c.mem_NH_iff.mp hy_NH).2
    have h1 := (c.E_hI3 hexp hu_st_U hzA (c.w_mem_rem hu_st_U)).1
    have hd_le_M : c.dH z ≤ c.M_val z hzR := (c.dH_le_M_val hzR).1
    have hd_z3 := c.dH_ge_three_of_R0 hz₀
    omega
  · -- (4) `S_block a ∩ A (winv u_st) ⊆ S_block a \ U_prot_all u_st`:
    intro z hz_int
    rcases Finset.mem_inter.mp hz_int with ⟨hzS, hzA⟩
    refine Finset.mem_sdiff.mpr ⟨hzS, fun hz_prot ↦ ?_⟩
    rcases Finset.mem_filter.mp hz_prot with ⟨hz₀, y, hy_NH, hy_k1, hyz_ge2⟩
    have hexp : c.Exposable2 z y :=
      (c.exposable2_iff_adj_of_R0 hz₀ (c.mem_NH_iff.mp hy_NH).1).mpr (c.mem_NH_iff.mp hy_NH).2
    have hwinv_U : c.winv u_st ∈ c.U := c.winv_mem hu_st_U
    have hq_mem : u_st ∈ (c.U.erase (c.winv (c.winv u_st))).erase (c.winv u_st) := by
      have hrem := c.w_mem_rem hwinv_U
      rwa [c.w_winv hu_st_U] at hrem
    have h2 := (c.E_hI3 hexp hwinv_U hzA hq_mem).2
    omega

/-! ### 4. Lemma F (`R1_confinement_and_crossing_bounds`) -/

/-- Color class `S_col u := {z ∈ R₀ : uStar z = u}`. -/
noncomputable def S_col (u : Fin n) : Finset (Fin n) :=
  c.R₀.attach.filter (fun z ↦ c.uStar z.val z.prop = u) |>.map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Protected subset `U_prot_col u := S_col u ∩ U_prot_all u`. -/
noncomputable def U_prot_col (u : Fin n) : Finset (Fin n) :=
  c.S_col u ∩ c.U_prot_all u

/-- Bad exception subset `E_bad_col u := S_col u \ U_prot_all u`. -/
noncomputable def E_bad_col (u : Fin n) : Finset (Fin n) :=
  c.S_col u \ c.U_prot_all u

/-- `R₁` fiber `Q₁ u := {y ∈ R₁ : partnerRank (μ₁ y) u ≤ k}` (`w y = u`). -/
noncomputable def Q₁ (u : Fin n) : Finset (Fin n) :=
  c.R₁.filter (fun y ↦ c.p.partnerRank (c.μ₁.val y) u ≤ k)

/-- Double-covered `R₁` fiber `D₁ u := Q₁ u ∩ A (w u)`. -/
noncomputable def D₁ (u : Fin n) : Finset (Fin n) :=
  c.Q₁ u ∩ c.A (c.w u)

lemma mem_S_col_iff {u z : Fin n} :
    z ∈ c.S_col u ↔ ∃ hz : z ∈ c.R₀, c.uStar z hz = u := by
  simp only [S_col, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨a, ha, h1, h2⟩ ↦ ⟨h2 ▸ ha, by subst h2; exact h1⟩,
    fun ⟨hz, h1⟩ ↦ ⟨z, hz, h1, rfl⟩⟩

lemma S_col_subset_R₀ (u : Fin n) : c.S_col u ⊆ c.R₀ := by
  intro z hz; obtain ⟨hz₀, _⟩ := c.mem_S_col_iff.mp hz; exact hz₀

lemma S_col_block_closed {u z : Fin n} (hz : z ∈ c.S_col u) : c.S_block z ⊆ c.S_col u := by
  obtain ⟨hz₀, hcol⟩ := c.mem_S_col_iff.mp hz
  intro w' hw'
  exact c.mem_S_col_iff.mpr ⟨c.S_block_subset_R₀ hz₀ hw',
    ((c.block_color_and_protected_core hz₀).1 w' hw').trans hcol⟩

lemma S_col_mate_closed {u z : Fin n} (hz : z ∈ c.S_col u) : c.μ₁.val z ∈ c.S_col u := by
  obtain ⟨hz₀, _⟩ := c.mem_S_col_iff.mp hz
  exact c.S_col_block_closed hz (c.mate_mem_S_block (c.R₀_subset_R hz₀))

lemma disj_S_col {u₁ u₂ : Fin n} (hne : u₁ ≠ u₂) : Disjoint (c.S_col u₁) (c.S_col u₂) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  obtain ⟨_, c1⟩ := c.mem_S_col_iff.mp h1
  obtain ⟨_, c2⟩ := c.mem_S_col_iff.mp h2
  exact hne (c1.symm.trans c2)

lemma union_S_col {u₀ : Fin n} (hu₀ : u₀ ∈ c.U) :
    c.S_col (c.winv u₀) ∪ c.S_col u₀ ∪ c.S_col (c.w u₀) = c.R₀ := by
  obtain ⟨hU_eq, _, _, _, _, _⟩ := c.U_eq_triple hu₀
  ext z
  simp only [Finset.mem_union, c.mem_S_col_iff]
  constructor
  · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
  · intro hz
    have huU : c.uStar z hz ∈ ({c.winv u₀, u₀, c.w u₀} : Finset (Fin n)) :=
      hU_eq ▸ (c.uStar_spec hz).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at huU
    rcases huU with h | h | h
    · exact Or.inl (Or.inl ⟨hz, h⟩)
    · exact Or.inl (Or.inr ⟨hz, h⟩)
    · exact Or.inr ⟨hz, h⟩

/-- Global `1/3` bad-exception bound summed over disjoint clopen blocks in `S_col u`. -/
lemma three_mul_card_E_bad_col_le (u : Fin n) :
    3 * (c.E_bad_col u).card ≤ (c.S_col u).card := by
  have ind_step : ∀ (m : ℕ) (T : Finset (Fin n)), T.card = m →
      (∀ z ∈ T, z ∈ c.S_col u ∧ c.S_block z ⊆ T) →
      3 * (T \ c.U_prot_all u).card ≤ T.card := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro T hcard hT
      by_cases hne : T.Nonempty
      · obtain ⟨a, haT⟩ := hne
        obtain ⟨ha_col, hSa_sub⟩ := hT a haT
        obtain ⟨ha₀, ha_u⟩ := c.mem_S_col_iff.mp ha_col
        let T' := T \ c.S_block a
        have ha_in_Sa : a ∈ c.S_block a := c.self_mem_S_block (c.R₀_subset_R ha₀)
        have hT'_lt : T'.card < m := by
          rw [← hcard]
          exact Finset.card_lt_card
            ⟨Finset.sdiff_subset, fun hall ↦ (Finset.mem_sdiff.mp (hall haT)).2 ha_in_Sa⟩
        have hT'_closed : ∀ z ∈ T', z ∈ c.S_col u ∧ c.S_block z ⊆ T' := by
          intro z hz'
          rcases Finset.mem_sdiff.mp hz' with ⟨hzT, hz_not_Sa⟩
          obtain ⟨hz_col, hSz_sub⟩ := hT z hzT
          obtain ⟨hz₀, _⟩ := c.mem_S_col_iff.mp hz_col
          have hdisj_z : Disjoint (c.S_block z) (c.S_block a) :=
            (c.S_block_eq_or_disjoint hz₀ ha₀).resolve_left
              (fun heq ↦ hz_not_Sa (heq ▸ c.self_mem_S_block (c.R₀_subset_R hz₀)))
          exact ⟨hz_col, fun w' hw' ↦ Finset.mem_sdiff.mpr
            ⟨hSz_sub hw', fun hw'a ↦ Finset.disjoint_left.mp hdisj_z hw' hw'a⟩⟩
        have h_ih := ih T'.card hT'_lt T' rfl hT'_closed
        have hSa_bound : 3 * (c.S_block a \ c.U_prot_all u).card ≤ (c.S_block a).card := by
          rw [← ha_u]
          exact (c.block_color_and_protected_core ha₀).2.2.1
        have hT_split : T = c.S_block a ∪ T' := (Finset.union_sdiff_of_subset hSa_sub).symm
        have hd_TT : Disjoint (c.S_block a) T' := disjoint_sdiff_self_right
        have hbad_split : T \ c.U_prot_all u =
            (c.S_block a \ c.U_prot_all u) ∪ (T' \ c.U_prot_all u) := by
          ext w'; simp only [T', Finset.mem_sdiff, Finset.mem_union]; tauto
        have hd_bad : Disjoint (c.S_block a \ c.U_prot_all u) (T' \ c.U_prot_all u) :=
          Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hd_TT
        have hc1 := congrArg Finset.card hT_split
        rw [Finset.card_union_of_disjoint hd_TT] at hc1
        have hc2 := congrArg Finset.card hbad_split
        rw [Finset.card_union_of_disjoint hd_bad] at hc2
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  exact ind_step (c.S_col u).card (c.S_col u) rfl (fun z hz ↦ ⟨hz, c.S_col_block_closed hz⟩)

lemma disj_S_col_A {u : Fin n} : Disjoint (c.S_col u) (c.A u) := by
  rw [Finset.disjoint_left]
  intro z hz_col hzA
  obtain ⟨hz₀, hcol⟩ := c.mem_S_col_iff.mp hz_col
  rw [← hcol] at hzA
  exact Finset.disjoint_left.mp (c.block_color_and_protected_core hz₀).2.1
    (c.self_mem_S_block (c.R₀_subset_R hz₀)) hzA

lemma inter_S_col_A_winv_subset_E_bad {u : Fin n} :
    c.S_col u ∩ c.A (c.winv u) ⊆ c.E_bad_col u := by
  intro z hz_int
  rcases Finset.mem_inter.mp hz_int with ⟨hz_col, hzA⟩
  obtain ⟨hz₀, hcol⟩ := c.mem_S_col_iff.mp hz_col
  rw [← hcol] at hzA
  have hmem := (c.block_color_and_protected_core hz₀).2.2.2
    (Finset.mem_inter.mpr ⟨c.self_mem_S_block (c.R₀_subset_R hz₀), hzA⟩)
  rw [hcol] at hmem
  exact Finset.mem_sdiff.mpr ⟨hz_col, (Finset.mem_sdiff.mp hmem).2⟩

lemma Q₁_subset_A {u : Fin n} (hu : u ∈ c.U) : c.Q₁ u ⊆ c.A u := by
  intro y hy
  rcases Finset.mem_filter.mp hy with ⟨hy₁, hmy_u⟩
  have hyR := c.R₁_subset_R hy₁
  have h := (c.isolated_of_hasU (c.closed_R hyR) hu hmy_u).2.1
  rwa [c.μ₁.prop y] at h

lemma disj_Q₁ {u₁ u₂ : Fin n} (hu₁ : u₁ ∈ c.U) (hu₂ : u₂ ∈ c.U) (hne : u₁ ≠ u₂) :
    Disjoint (c.Q₁ u₁) (c.Q₁ u₂) := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  rcases Finset.mem_filter.mp h1 with ⟨hy₁, r1⟩
  rcases Finset.mem_filter.mp h2 with ⟨_, r2⟩
  have hyR := c.R₁_subset_R hy₁
  have k1 := (c.isolated_of_hasU (c.closed_R hyR) hu₁ r1).1
  have k2 := (c.isolated_of_hasU (c.closed_R hyR) hu₂ r2).1
  exact hne (c.p.partnerRank_injective (c.μ₁.val (c.μ₁.val y)) (k1.trans k2.symm))

lemma union_Q₁ {u₀ : Fin n} (hu₀ : u₀ ∈ c.U) :
    c.Q₁ (c.winv u₀) ∪ c.Q₁ u₀ ∪ c.Q₁ (c.w u₀) = c.R₁ := by
  obtain ⟨hU_eq, _, _, _, _, _⟩ := c.U_eq_triple hu₀
  ext y
  simp only [Finset.mem_union, Q₁, Finset.mem_filter]
  constructor
  · rintro ((⟨hy₁, _⟩ | ⟨hy₁, _⟩) | ⟨hy₁, _⟩) <;> exact hy₁
  · intro hy₁
    obtain ⟨s, hsU, hrs⟩ := (c.hasU_and_dNon_zero_of_R1 (c.closed_R₁ hy₁)).1
    have hs_mem : s ∈ ({c.winv u₀, u₀, c.w u₀} : Finset (Fin n)) := hU_eq ▸ hsU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
    rcases hs_mem with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨hy₁, hrs⟩)
    · exact Or.inl (Or.inr ⟨hy₁, hrs⟩)
    · exact Or.inr ⟨hy₁, hrs⟩

/-- `Lemma F(1)`: `A u ∩ R₁ = Q₁ u ⊔ D₁ (winv u)`. -/
lemma inter_A_R₁_eq {u : Fin n} (hu : u ∈ c.U) :
    c.A u ∩ c.R₁ = c.Q₁ u ∪ c.D₁ (c.winv u) ∧
    Disjoint (c.Q₁ u) (c.D₁ (c.winv u)) := by
  obtain ⟨_, n1, n2, n3, _, _⟩ := c.U_eq_triple hu
  have hdisj : Disjoint (c.Q₁ u) (c.D₁ (c.winv u)) :=
    Disjoint.mono_right Finset.inter_subset_left (c.disj_Q₁ hu (c.winv_mem hu) n1.symm)
  refine ⟨?_, hdisj⟩
  ext y
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hyA, hy₁⟩
    have hy_un : y ∈ c.Q₁ (c.winv u) ∪ c.Q₁ u ∪ c.Q₁ (c.w u) := c.union_Q₁ hu ▸ hy₁
    simp only [Finset.mem_union] at hy_un
    rcases hy_un with (h_winv | h_u) | h_wu
    · exact Or.inr (Finset.mem_inter.mpr ⟨h_winv, by rwa [c.w_winv hu]⟩)
    · exact Or.inl h_u
    · -- Rule out `y ∈ Q₁ (w u) ∩ A u` via `E_hI3`:
      exfalso
      rcases Finset.mem_filter.mp h_wu with ⟨_, hmy_wu⟩
      have hyR := c.R₁_subset_R hy₁
      have hexp : c.Exposable2 y (c.μ₁.val y) := c.exposable2_mate hyR
      have h2 := (c.E_hI3 hexp hu hyA (c.w_mem_rem hu)).2
      have hp := c.p.partnerRank_pos (c.μ₁.val y) y
      omega
  · rintro (h_u | h_d)
    · exact ⟨c.Q₁_subset_A hu h_u, (Finset.mem_filter.mp h_u).1⟩
    · rcases Finset.mem_inter.mp h_d with ⟨hq_winv, ha_w⟩
      rw [c.w_winv hu] at ha_w
      exact ⟨ha_w, (Finset.mem_filter.mp hq_winv).1⟩

lemma card_N_out_star_of_R₁ {z₁ : Fin n} (hz₁ : z₁ ∈ c.R₁) :
    (c.N_out_star z₁).card = k - 2 := by
  have hz₁R := c.R₁_subset_R hz₁
  obtain ⟨s, hsU, hrs⟩ := (c.hasU_and_dNon_zero_of_R1 hz₁).1
  let Tk := Finset.univ.filter (fun v : Fin n ↦ c.p.partnerRank z₁ v ≤ k)
  have hTk_card : Tk.card = k := by
    let f : Fin k → Fin n := fun i ↦ (c.p.rank z₁).symm ⟨i.val, by have := c.hn; omega⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
      Fin.ext (Fin.mk.inj ((c.p.rank z₁).symm.injective h))
    have heq : Tk = Finset.image f Finset.univ := by
      ext v
      simp only [Tk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hv
        refine ⟨⟨c.p.partnerRank z₁ v - 1, ?_⟩, ?_⟩
        · have := c.p.partnerRank_pos z₁ v; omega
        · dsimp [f, CompleteProfile.partnerRank]
          apply (c.p.rank z₁).injective
          rw [(c.p.rank z₁).apply_symm_apply]
      · rintro ⟨i, rfl⟩
        dsimp [f, CompleteProfile.partnerRank]
        rw [(c.p.rank z₁).apply_symm_apply]; have := i.isLt; dsimp; omega
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hU_unique : ∀ u ∈ c.U, c.p.partnerRank z₁ u ≤ k → u = s := by
    intro u hu hru
    have k1 := (c.isolated_of_hasU hz₁R hu hru).1
    have k2 := (c.isolated_of_hasU hz₁R hsU hrs).1
    exact c.p.partnerRank_injective (c.μ₁.val z₁) (k1.trans k2.symm)
  have hTk_eq : Tk = insert s (insert (c.μ₁.val z₁) (c.N_out_star z₁)) := by
    ext v
    simp only [Tk, N_out_star, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, true_and]
    constructor
    · intro hv
      have hv_ne : v ≠ z₁ := by
        rintro rfl; rw [c.p.partnerRank_self] at hv; have := c.hn; have := c.hk; omega
      rcases c.mem_R_or_U v with hvR | hvU
      · by_cases hvm : v = c.μ₁.val z₁
        · exact Or.inr (Or.inl hvm)
        · exact Or.inr (Or.inr ⟨⟨hvm, hv_ne, hvR⟩, hv⟩)
      · exact Or.inl (hU_unique v hvU hv)
    · rintro (rfl | rfl | ⟨_, hv⟩)
      · exact hrs
      · exact (c.isHkEdge_mate hz₁R).2.1
      · exact hv
  have hs_not : s ∉ insert (c.μ₁.val z₁) (c.N_out_star z₁) := by
    simp only [N_out_star, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, not_or]
    exact ⟨c.ne_of_U_R hsU (c.closed_R hz₁R),
      fun h ↦ c.ne_of_U_R hsU h.1.2.2 rfl⟩
  have hm_not : c.μ₁.val z₁ ∉ c.N_out_star z₁ := by simp [N_out_star]
  rw [hTk_eq, Finset.card_insert_of_notMem hs_not,
    Finset.card_insert_of_notMem hm_not] at hTk_card
  omega

/-- **Lemma F(2) (`N_out_star_confinement`)**: For any `z₁ ∈ R₁` and `u ∈ U` with `μ₁ z₁ ∈ A u`,
`Disjoint (N_out_star z₁) (Q₁ (w u) ∪ U_prot_col (w u))`. -/
lemma N_out_star_confinement {z₁ u : Fin n} (hz₁ : z₁ ∈ c.R₁) (hu : u ∈ c.U)
    (ha₁A : c.μ₁.val z₁ ∈ c.A u) :
    Disjoint (c.N_out_star z₁) (c.Q₁ (c.w u) ∪ c.U_prot_col (c.w u)) := by
  set a₁ := c.μ₁.val z₁
  have hz₁R := c.R₁_subset_R hz₁
  have ha₁₁ : a₁ ∈ c.R₁ := c.closed_R₁ hz₁
  have ha₁_NH : c.NH a₁ = {z₁} := by
    have h := (c.dH_eq_one_of_mem_R₁ ha₁₁).1
    rwa [c.μ₁.prop z₁] at h
  have hno_a₁_edge : ∀ w' ∈ c.R, w' ≠ z₁ → ¬ c.IsHkEdge a₁ w' := by
    intro w' hw'R hne he
    have hm : w' ∈ c.NH a₁ := c.mem_NH_iff.mpr ⟨hw'R, he⟩
    rw [ha₁_NH, Finset.mem_singleton] at hm
    exact hne hm
  rw [Finset.disjoint_left]
  intro z₂ hz₂_out hz₂_bad
  rcases Finset.mem_filter.mp hz₂_out with ⟨hz₂_er, hz₁z₂_lek⟩
  have hz₂_ne_a₁ : z₂ ≠ a₁ := Finset.ne_of_mem_erase hz₂_er
  have hz₂_ne_z₁ : z₂ ≠ z₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz₂_er)
  have hz₂R : z₂ ∈ c.R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz₂_er)
  have ha₁u_le : c.p.partnerRank a₁ u ≤ 2 * k :=
    c.partnerRank_le_two_k_of_ne (c.ne_of_U_R hu (c.closed_R hz₁R))
  have hz₂z₁_le := c.partnerRank_le_two_k_of_ne hz₂_ne_z₁.symm
  rcases Finset.mem_union.mp hz₂_bad with hQ | hProt
  · -- `z₂ ∈ Q₁ (w u)`: `a₂ := μ₁ z₂` has `rk a₂ (w u) ≤ k`:
    rcases Finset.mem_filter.mp hQ with ⟨_, ha₂_wu⟩
    have hexp4 := c.exposable4_mates hz₁R hz₂R hz₂_ne_z₁ hz₂_ne_a₁
    have h3 := c.E_Move4 hexp4 hz₁z₂_lek hu ha₁A (c.w_mem_rem hu)
    have ha₂_ne_z₁ : c.μ₁.val z₂ ≠ z₁ := fun h ↦ hz₂_ne_a₁ (by
      have := congrArg c.μ₁.val h; rwa [c.μ₁.prop z₂] at this)
    rcases h3 with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩
    · change c.p.partnerRank z₂ a₁ + k ≤ c.p.partnerRank z₂ z₁ at h1
      change c.p.partnerRank a₁ z₂ + k ≤ c.p.partnerRank a₁ u at h2
      exact hno_a₁_edge z₂ hz₂R hz₂_ne_z₁ ⟨hz₂_ne_a₁.symm, by omega, by omega⟩
    · have := c.p.partnerRank_pos (c.μ₁.val z₂) z₂; omega
    · change c.p.partnerRank a₁ (c.μ₁.val z₂) + k ≤ c.p.partnerRank a₁ u at h1
      change c.p.partnerRank (c.μ₁.val z₂) a₁ + k ≤ c.p.partnerRank (c.μ₁.val z₂) (c.w u) at h2
      exact hno_a₁_edge (c.μ₁.val z₂) (c.closed_R hz₂R) ha₂_ne_z₁
        ⟨c.μ₁.val.injective.ne hz₂_ne_z₁.symm, by omega, by omega⟩
  · -- `z₂ ∈ U_prot_col (w u)`: pick `a₂ ∈ NH z₂` with `rk a₂ (w u) = k + 1` and `2 ≤ rk a₂ z₂`:
    rcases Finset.mem_inter.mp hProt with ⟨hz₂_col, hz₂_prot⟩
    obtain ⟨hz₂₀, _⟩ := c.mem_S_col_iff.mp hz₂_col
    rcases Finset.mem_filter.mp hz₂_prot with ⟨_, a₂, ha₂_NH, ha₂_k1, ha₂z₂_ge2⟩
    have ha₂₀ : a₂ ∈ c.R₀ := c.NH_subset_R₀ hz₂₀ ha₂_NH
    have ha₂R := c.R₀_subset_R ha₂₀
    -- Build `Exposable4 z₁ a₁ z₂ a₂` by gluing `R \ S_block z₂` and `S_block z₂`:
    have hz₁_not_Sz₂ : z₁ ∉ c.S_block z₂ := fun hm ↦
      Finset.disjoint_left.mp c.disj_R₀_R₁ (c.S_block_subset_R₀ hz₂₀ hm) hz₁
    have hexp_raw := c.exposable4_of_disjoint_clopen
      Finset.sdiff_subset (c.S_block_subset_R hz₂₀) Finset.disjoint_sdiff.symm
      (fun a ha b hb hab ↦ Finset.mem_sdiff.mpr
        ⟨hb, fun hbS ↦ (Finset.mem_sdiff.mp ha).2
          (c.S_block_clopen hz₂₀ hbS (Finset.mem_sdiff.mp ha).1 hab.symm)⟩)
      (fun a ha b hb hab ↦ c.S_block_clopen hz₂₀ ha hb hab)
      (Finset.mem_sdiff.mpr ⟨hz₁R, hz₁_not_Sz₂⟩)
      (Finset.mem_sdiff.mpr ⟨c.closed_R hz₁R, fun hm ↦ hz₁_not_Sz₂ (by
        have := c.S_block_mate_closed hz₂₀ hm; rwa [c.μ₁.prop z₁] at this)⟩)
      (c.self_mem_S_block hz₂R) (Finset.mem_union_left _ ha₂_NH)
      (c.exposable2_mate hz₁R)
      ((c.exposable2_iff_adj_of_R0 hz₂₀ ha₂R).mpr (c.mem_NH_iff.mp ha₂_NH).2)
    -- `hexp_raw` is `Exposable4 a₁ a₂ z₁ z₂`; permute to `(z₁, a₁, z₂, a₂)`:
    have hexp4 : c.Exposable4 z₁ a₁ z₂ a₂ := hexp_raw.perm_1324.perm_2134.perm_1243
    have h3 := c.E_Move4 hexp4 hz₁z₂_lek hu ha₁A (c.w_mem_rem hu)
    have ha₂_ne_z₁ : a₂ ≠ z₁ := fun h ↦
      Finset.disjoint_left.mp c.disj_R₀_R₁ ha₂₀ (h ▸ hz₁)
    have ha₁_ne_a₂ : a₁ ≠ a₂ := fun h ↦
      Finset.disjoint_left.mp c.disj_R₀_R₁ ha₂₀ (h ▸ ha₁₁)
    have hk3 := c.hk
    rcases h3 with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact hno_a₁_edge z₂ hz₂R hz₂_ne_z₁ ⟨hz₂_ne_a₁.symm, by omega, by omega⟩
    · omega
    · exact hno_a₁_edge a₂ ha₂R ha₂_ne_z₁ ⟨ha₁_ne_a₂, by omega, by omega⟩

/-- Quantitative `(A_u_sharp)` & `(A_u)` inequalities of `Lemma F(1)`:
`3 * (k - 1) ≤ 3 * |Q₁ u| + 3 * |D₁ (winv u)| + 3 * |A u ∩ S_col (winv u)| + |S_col (w u)|`. -/
lemma ineq_A_sharp {u : Fin n} (hu : u ∈ c.U) :
    3 * (k - 1) ≤
      3 * (c.Q₁ u).card + 3 * (c.D₁ (c.winv u)).card +
      3 * (c.A u ∩ c.S_col (c.winv u)).card + (c.S_col (c.w u)).card := by
  obtain ⟨hU_eq, n1, n2, n3, hww, _⟩ := c.U_eq_triple hu
  have hwu_U : c.w u ∈ c.U := (c.move1a hu).1
  have hA_card := c.card_A hu
  -- Split `A u = (A u ∩ R₁) ⊔ (A u ∩ R₀)`:
  have hA_split : c.A u = (c.A u ∩ c.R₁) ∪ (c.A u ∩ c.R₀) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hzA
      have hzR : z ∈ c.R := (Finset.mem_filter.mp hzA).1
      rcases Finset.mem_union.mp (c.union_R₀_R₁ ▸ hzR) with hz₀ | hz₁
      · exact Or.inr ⟨hzA, hz₀⟩
      · exact Or.inl ⟨hzA, hz₁⟩
    · rintro (⟨hzA, _⟩ | ⟨hzA, _⟩) <;> exact hzA
  have hd_A : Disjoint (c.A u ∩ c.R₁) (c.A u ∩ c.R₀) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right c.disj_R₀_R₁.symm
  obtain ⟨hAR₁_eq, hd_QD⟩ := c.inter_A_R₁_eq hu
  have hAR₁_card : (c.A u ∩ c.R₁).card = (c.Q₁ u).card + (c.D₁ (c.winv u)).card := by
    rw [hAR₁_eq, Finset.card_union_of_disjoint hd_QD]
  -- `A u ∩ R₀ ⊆ (A u ∩ S_col (winv u)) ⊔ E_bad_col (w u)`:
  have hAR₀_sub : c.A u ∩ c.R₀ ⊆ (c.A u ∩ c.S_col (c.winv u)) ∪ c.E_bad_col (c.w u) := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzA, hz₀⟩
    have hz_un := c.union_S_col hu ▸ hz₀
    simp only [Finset.mem_union] at hz_un
    rcases hz_un with (h_winv | h_u) | h_wu
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzA, h_winv⟩)
    · exact (Finset.disjoint_left.mp c.disj_S_col_A h_u hzA).elim
    · refine Finset.mem_union_right _ (c.inter_S_col_A_winv_subset_E_bad ?_)
      rw [c.winv_w hu]
      exact Finset.mem_inter.mpr ⟨h_wu, hzA⟩
  have hAR₀_le : (c.A u ∩ c.R₀).card ≤
      (c.A u ∩ c.S_col (c.winv u)).card + (c.E_bad_col (c.w u)).card :=
    le_trans (Finset.card_le_card hAR₀_sub) (Finset.card_union_le _ _)
  have hbad_wu := c.three_mul_card_E_bad_col_le (c.w u)
  have hcA := congrArg Finset.card hA_split
  rw [hA_card, Finset.card_union_of_disjoint hd_A, hAR₁_card] at hcA
  omega

/-- Quantitative `(D_u)` inequality & equality-case characterization of `Lemma F(2)`:
whenever `y ∈ D₁ u` (`x := μ₁ y`), `3 * (k - 1) ≤ 3 * |Q₁ u| + 3 * |S_col u| + |S_col (w u)| + |S_col (winv u)|`,
and if equality holds, `N_out_star x ∩ R₁ = (Q₁ u).erase y` and `x ∉ Q₁ u`. -/
lemma ineq_D_of_mem_D₁ {u y : Fin n} (hu : u ∈ c.U) (hy : y ∈ c.D₁ u) :
    3 * (k - 1) ≤
      3 * (c.Q₁ u).card + 3 * (c.S_col u).card +
      (c.S_col (c.w u)).card + (c.S_col (c.winv u)).card ∧
    (3 * (k - 1) =
        3 * (c.Q₁ u).card + 3 * (c.S_col u).card +
        (c.S_col (c.w u)).card + (c.S_col (c.winv u)).card →
      c.N_out_star (c.μ₁.val y) ∩ c.R₁ = (c.Q₁ u).erase y ∧ c.μ₁.val y ∉ c.Q₁ u) := by
  obtain ⟨_, n1, n2, n3, hww, _⟩ := c.U_eq_triple hu
  have hwu_U : c.w u ∈ c.U := (c.move1a hu).1
  have hwinv_U : c.winv u ∈ c.U := c.winv_mem hu
  rcases Finset.mem_inter.mp hy with ⟨hyQ, hyA_wu⟩
  have hy₁ : y ∈ c.R₁ := (Finset.mem_filter.mp hyQ).1
  have hyA_u : y ∈ c.A u := c.Q₁_subset_A hu hyQ
  set x := c.μ₁.val y
  have hx₁ : x ∈ c.R₁ := c.closed_R₁ hy₁
  have hmx : c.μ₁.val x = y := c.μ₁.prop y
  -- Confinement at `u` (`μ₁ x = y ∈ A u`) and at `w u` (`μ₁ x = y ∈ A (w u)`, `w (w u) = winv u`):
  have hc1 := c.N_out_star_confinement hx₁ hu (hmx ▸ hyA_u)
  have hc2 := c.N_out_star_confinement hx₁ hwu_U (hmx ▸ hyA_wu)
  rw [hww] at hc2
  -- Split `N_out_star x = (N_out_star x ∩ R₁) ⊔ (N_out_star x ∩ R₀)`:
  have hout_card := c.card_N_out_star_of_R₁ hx₁
  have hout_split : c.N_out_star x = (c.N_out_star x ∩ c.R₁) ∪ (c.N_out_star x ∩ c.R₀) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hz
      have hzR : z ∈ c.R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1)
      rcases Finset.mem_union.mp (c.union_R₀_R₁ ▸ hzR) with hz₀ | hz₁
      · exact Or.inr ⟨hz, hz₀⟩
      · exact Or.inl ⟨hz, hz₁⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hd_out : Disjoint (c.N_out_star x ∩ c.R₁) (c.N_out_star x ∩ c.R₀) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right c.disj_R₀_R₁.symm
  -- `N_out_star x ∩ R₁ ⊆ (Q₁ u).erase y`:
  have hout_R₁_sub : c.N_out_star x ∩ c.R₁ ⊆ (c.Q₁ u).erase y := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hz_out, hz₁⟩
    have hz_ne_y : z ≠ y := by
      have := Finset.ne_of_mem_erase (Finset.mem_filter.mp hz_out).1
      rwa [hmx] at this
    have hz_un := c.union_Q₁ hu ▸ hz₁
    simp only [Finset.mem_union] at hz_un
    rcases hz_un with (h_winv | h_u) | h_wu
    · exact (Finset.disjoint_left.mp hc2 hz_out (Finset.mem_union_left _ h_winv)).elim
    · exact Finset.mem_erase.mpr ⟨hz_ne_y, h_u⟩
    · exact (Finset.disjoint_left.mp hc1 hz_out (Finset.mem_union_left _ h_wu)).elim
  -- `N_out_star x ∩ R₀ ⊆ S_col u ∪ E_bad_col (w u) ∪ E_bad_col (winv u)`:
  have hout_R₀_sub : c.N_out_star x ∩ c.R₀ ⊆
      c.S_col u ∪ c.E_bad_col (c.w u) ∪ c.E_bad_col (c.winv u) := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hz_out, hz₀⟩
    have hz_un := c.union_S_col hu ▸ hz₀
    simp only [Finset.mem_union] at hz_un
    rcases hz_un with (h_winv | h_u) | h_wu
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h_winv, fun hp ↦ ?_⟩)
      exact Finset.disjoint_left.mp hc2 hz_out (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h_winv, hp⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h_u)
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h_wu, fun hp ↦ ?_⟩))
      exact Finset.disjoint_left.mp hc1 hz_out (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h_wu, hp⟩))
  have hc_R₁ : (c.N_out_star x ∩ c.R₁).card ≤ (c.Q₁ u).card - 1 := by
    have h := Finset.card_le_card hout_R₁_sub
    rwa [Finset.card_erase_of_mem hyQ] at h
  have hc_R₀ : (c.N_out_star x ∩ c.R₀).card ≤
      (c.S_col u).card + (c.E_bad_col (c.w u)).card + (c.E_bad_col (c.winv u)).card := by
    have h1 := Finset.card_le_card hout_R₀_sub
    have h2 := Finset.card_union_le (c.S_col u ∪ c.E_bad_col (c.w u)) (c.E_bad_col (c.winv u))
    have h3 := Finset.card_union_le (c.S_col u) (c.E_bad_col (c.w u))
    omega
  have hb_wu := c.three_mul_card_E_bad_col_le (c.w u)
  have hb_winv := c.three_mul_card_E_bad_col_le (c.winv u)
  have hQ_pos : 1 ≤ (c.Q₁ u).card := Finset.card_pos.mpr ⟨y, hyQ⟩
  have hsum_out := congrArg Finset.card hout_split
  rw [hout_card, Finset.card_union_of_disjoint hd_out] at hsum_out
  have hk3 := c.hk
  refine ⟨by omega, fun heq_D ↦ ?_⟩
  have hc_R₁_eq : (c.N_out_star x ∩ c.R₁).card = ((c.Q₁ u).erase y).card := by
    rw [Finset.card_erase_of_mem hyQ]; omega
  have hout_R₁_eq : c.N_out_star x ∩ c.R₁ = (c.Q₁ u).erase y :=
    Finset.eq_of_subset_of_card_le hout_R₁_sub (by omega)
  refine ⟨hout_R₁_eq, fun hxQ ↦ ?_⟩
  have hxy : x ≠ y := c.mate_ne_self (c.R₁_subset_R hy₁)
  have hx_in : x ∈ c.N_out_star x ∩ c.R₁ :=
    hout_R₁_eq ▸ Finset.mem_erase.mpr ⟨hxy, hxQ⟩
  exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_inter.mp hx_in).1).1) rfl

/-- **Lemma F(3) (`ineq_Cross`)**: If `(S_col (w u)).card < 3 * (A (winv u) ∩ S_col (w u)).card`,
then `(Q₁ u).card ≤ (Q₁ (w u)).card + (Q₁ (winv u)).card`. -/
lemma ineq_Cross {u : Fin n} (hu : u ∈ c.U)
    (hgt : (c.S_col (c.w u)).card < 3 * (c.A (c.winv u) ∩ c.S_col (c.w u)).card) :
    (c.Q₁ u).card ≤ (c.Q₁ (c.w u)).card + (c.Q₁ (c.winv u)).card := by
  obtain ⟨_, n1, n2, n3, hww, _⟩ := c.U_eq_triple hu
  have hwu_U : c.w u ∈ c.U := (c.move1a hu).1
  have hwinv_U : c.winv u ∈ c.U := c.winv_mem hu
  have hb_wu := c.three_mul_card_E_bad_col_le (c.w u)
  -- `(A (winv u) ∩ S_col (w u)).image μ₁` has size `> (E_bad_col (w u)).card`, so it meets `U_prot_col (w u)`!
  let Img := (c.A (c.winv u) ∩ c.S_col (c.w u)).image c.μ₁.val
  have hImg_card : Img.card = (c.A (c.winv u) ∩ c.S_col (c.w u)).card :=
    Finset.card_image_of_injective _ c.μ₁.val.injective
  have hImg_sub : Img ⊆ c.S_col (c.w u) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact c.S_col_mate_closed (Finset.mem_inter.mp hy).2
  have hex_prot : (Img \ c.E_bad_col (c.w u)).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_sdiff_add_card_inter Img (c.E_bad_col (c.w u))
    have : (Img ∩ c.E_bad_col (c.w u)).card ≤ (c.E_bad_col (c.w u)).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨x₁, hx₁_sd⟩ := hex_prot
  rcases Finset.mem_sdiff.mp hx₁_sd with ⟨hx₁_Img, hx₁_not_bad⟩
  rcases Finset.mem_image.mp hx₁_Img with ⟨y₁, hy₁_int, hx₁_eq⟩
  rcases Finset.mem_inter.mp hy₁_int with ⟨hy₁_A, hy₁_col⟩
  have hx₁_col : x₁ ∈ c.S_col (c.w u) := hImg_sub hx₁_Img
  have hx₁_prot : x₁ ∈ c.U_prot_col (c.w u) := by
    refine Finset.mem_inter.mpr ⟨hx₁_col, ?_⟩
    by_contra hnp
    exact hx₁_not_bad (Finset.mem_sdiff.mpr ⟨hx₁_col, hnp⟩)
  obtain ⟨hy₁₀, _⟩ := c.mem_S_col_iff.mp hy₁_col
  have hx₁₀ : x₁ ∈ c.R₀ := c.S_col_subset_R₀ _ hx₁_col
  have hx₁R := c.R₀_subset_R hx₁₀
  -- Claim 1: For EVERY `z₂ ∈ Q₁ u`, `x₁ ∈ N_out_star z₂`!
  have hx₁_in_out : ∀ z₂ ∈ c.Q₁ u, x₁ ∈ c.N_out_star z₂ := by
    intro z₂ hz₂Q
    rcases Finset.mem_filter.mp hz₂Q with ⟨hz₂₁, ha₂_u⟩
    have hz₂R := c.R₁_subset_R hz₂₁
    set a₂ := c.μ₁.val z₂
    have hx₁_ne_z₂ : x₁ ≠ z₂ := fun h ↦ Finset.disjoint_left.mp c.disj_R₀_R₁ hx₁₀ (h ▸ hz₂₁)
    have hx₁_ne_a₂ : x₁ ≠ a₂ := fun h ↦ Finset.disjoint_left.mp c.disj_R₀_R₁ hx₁₀ (h ▸ c.closed_R₁ hz₂₁)
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx₁_ne_a₂, Finset.mem_erase.mpr ⟨hx₁_ne_z₂, hx₁R⟩⟩, ?_⟩
    by_contra hgt_z₂
    push Not at hgt_z₂
    -- Since `dNon z₂ = 0`, `x₁ ∉ N_non z₂`, so `partnerRank x₁ z₂ ≤ k`!
    have hdNon0 := (c.hasU_and_dNon_zero_of_R1 hz₂₁).2
    have hx₁z₂_lek : c.p.partnerRank x₁ z₂ ≤ k := by
      by_contra hgt_x₁
      have hmem_non : x₁ ∈ c.N_non z₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx₁_ne_z₂, hx₁R⟩, by omega, by omega⟩
      have hpos : 0 < c.dNon z₂ := Finset.card_pos.mpr ⟨x₁, hmem_non⟩
      omega
    -- Apply `E_Move4` to `Exposable4 x₁ y₁ z₂ a₂` (`u = winv u`, `y₁ ∈ A (winv u)`, `q = u = w (winv u)`):
    have hmx₁_eq_y₁ : c.μ₁.val x₁ = y₁ := by rw [← hx₁_eq, c.μ₁.prop y₁]
    have hz₂_ne_mx₁ : z₂ ≠ c.μ₁.val x₁ := fun h ↦
      Finset.disjoint_left.mp c.disj_R₀_R₁ hy₁₀ ((h.trans hmx₁_eq_y₁).symm ▸ hz₂₁)
    have hexp_raw := c.exposable4_mates hx₁R hz₂R hx₁_ne_z₂.symm hz₂_ne_mx₁
    have hexp4 : c.Exposable4 x₁ y₁ z₂ a₂ := by rwa [hmx₁_eq_y₁] at hexp_raw
    have hq_u : u ∈ (c.U.erase (c.winv (c.winv u))).erase (c.winv u) := by
      have hrem := c.w_mem_rem hwinv_U
      rwa [c.w_winv hu] at hrem
    have h3 := c.E_Move4 hexp4 hx₁z₂_lek hwinv_U hy₁_A hq_u
    have hy₁u_le : c.p.partnerRank y₁ (c.winv u) ≤ 2 * k :=
      c.partnerRank_le_two_k_of_ne (c.ne_of_U_R hwinv_U (c.R₀_subset_R hy₁₀))
    have hz₂x₁_le : c.p.partnerRank z₂ x₁ ≤ 2 * k :=
      c.partnerRank_le_two_k_of_ne hx₁_ne_z₂
    change c.p.partnerRank a₂ u ≤ k at ha₂_u
    rcases h3 with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact c.no_hkEdge_R₀_R₁ hy₁₀ hz₂₁ ⟨fun h ↦ Finset.disjoint_left.mp c.disj_R₀_R₁ hy₁₀ (h ▸ hz₂₁), by omega, by omega⟩
    · have := c.p.partnerRank_pos a₂ z₂; omega
    · have := c.p.partnerRank_pos a₂ y₁; omega
  -- Claim 2: `(Q₁ u).image μ₁ ⊆ Q₁ (w u) ∪ Q₁ (winv u)`!
  have himg_sub : (c.Q₁ u).image c.μ₁.val ⊆ c.Q₁ (c.w u) ∪ c.Q₁ (c.winv u) := by
    intro z' hz'
    rcases Finset.mem_image.mp hz' with ⟨y, hyQ, rfl⟩
    have hy₁ : y ∈ c.R₁ := (Finset.mem_filter.mp hyQ).1
    have hz'₁ : c.μ₁.val y ∈ c.R₁ := c.closed_R₁ hy₁
    have hnot_Qu : c.μ₁.val y ∉ c.Q₁ u := by
      intro hz'_Qu
      have h_in := hx₁_in_out _ hz'_Qu
      have h_conf := c.N_out_star_confinement hz'₁ hu (by rw [c.μ₁.prop y]; exact c.Q₁_subset_A hu hyQ)
      exact Finset.disjoint_left.mp h_conf h_in (Finset.mem_union_right _ hx₁_prot)
    have hz'_un := c.union_Q₁ hu ▸ hz'₁
    simp only [Finset.mem_union] at hz'_un
    rcases hz'_un with (h_winv | h_u) | h_wu
    · exact Finset.mem_union_right _ h_winv
    · exact (hnot_Qu h_u).elim
    · exact Finset.mem_union_left _ h_wu
  have hc1 := Finset.card_le_card himg_sub
  rw [Finset.card_image_of_injective _ c.μ₁.val.injective] at hc1
  exact le_trans hc1 (Finset.card_union_le _ _)

/-! ### 5. Lemma G (`OddCounterexampleCtx.contradiction` — Final Elimination) -/

/-- Step G0: `R₀` is nonempty (`a₀ + a₁ + a₂ ≥ 1`) for every `k ≥ 3`. -/
lemma R0_nonempty : c.R₀.Nonempty := by
  by_contra h_empty
  have hR₀_eq : c.R₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h_empty
  have hR₁_eq : c.R₁ = c.R := by
    have h := c.union_R₀_R₁; rw [hR₀_eq, Finset.empty_union] at h; exact h
  have hS_empty : ∀ v : Fin n, (c.S_col v).card = 0 := fun v ↦
    Finset.card_eq_zero.mpr (Finset.subset_empty.mp (hR₀_eq ▸ c.S_col_subset_R₀ v))
  obtain ⟨u₀, hu₀, _⟩ := c.exists_mem_U_ne ⟨0, by have := c.hn; omega⟩
  set u₁ := c.w u₀
  set u₂ := c.w u₁
  obtain ⟨_, n_20, n_01, n_21, hw1_eq_2, _⟩ := c.U_eq_triple hu₀
  have hu₁ : u₁ ∈ c.U := (c.move1a hu₀).1
  have hu₂ : u₂ ∈ c.U := (c.move1a hu₁).1
  have hw₂_eq_0 : c.w u₂ = u₀ := by
    have h := (c.U_eq_triple hu₁).2.2.2.2.1
    rwa [c.winv_w hu₀] at h
  have hwinv₀ : c.winv u₀ = u₂ := hw1_eq_2.symm
  have hwinv₁ : c.winv u₁ = u₀ := c.winv_w hu₀
  have hwinv₂ : c.winv u₂ = u₁ := c.winv_w hu₁
  rw [hwinv₀] at n_20 n_21
  -- Exact sizes `q_c + d_{c-1} = N` (`N := k - 1 ≥ 2`) and `q₀ + q₁ + q₂ = 2N`:
  set N := k - 1
  have hN2 : 2 ≤ N := by have := c.hk; omega
  have hAR₁_eq_A : ∀ u ∈ c.U, c.A u = c.Q₁ u ∪ c.D₁ (c.winv u) ∧ Disjoint (c.Q₁ u) (c.D₁ (c.winv u)) := by
    intro u hu
    obtain ⟨heq, hd⟩ := c.inter_A_R₁_eq hu
    have hsub : c.A u ⊆ c.R₁ := fun z hz ↦ hR₁_eq ▸ (Finset.mem_filter.mp hz).1
    rw [Finset.inter_eq_left.mpr hsub] at heq
    exact ⟨heq, hd⟩
  have h_qd0 : (c.Q₁ u₀).card + (c.D₁ u₂).card = N := by
    obtain ⟨heq, hd⟩ := hAR₁_eq_A u₀ hu₀
    have hc := congrArg Finset.card heq
    rw [c.card_A hu₀, Finset.card_union_of_disjoint hd, hwinv₀] at hc; exact hc.symm
  have h_qd1 : (c.Q₁ u₁).card + (c.D₁ u₀).card = N := by
    obtain ⟨heq, hd⟩ := hAR₁_eq_A u₁ hu₁
    have hc := congrArg Finset.card heq
    rw [c.card_A hu₁, Finset.card_union_of_disjoint hd, hwinv₁] at hc; exact hc.symm
  have h_qd2 : (c.Q₁ u₂).card + (c.D₁ u₁).card = N := by
    obtain ⟨heq, hd⟩ := hAR₁_eq_A u₂ hu₂
    have hc := congrArg Finset.card heq
    rw [c.card_A hu₂, Finset.card_union_of_disjoint hd, hwinv₂] at hc; exact hc.symm
  have h_qsum : (c.Q₁ u₂).card + (c.Q₁ u₀).card + (c.Q₁ u₁).card = 2 * N := by
    have hun := c.union_Q₁ hu₀
    rw [hwinv₀, hR₁_eq] at hun
    have hd1 := c.disj_Q₁ hu₂ hu₀ n_20
    have hd2 : Disjoint (c.Q₁ u₂ ∪ c.Q₁ u₀) (c.Q₁ u₁) :=
      Finset.disjoint_union_left.mpr ⟨c.disj_Q₁ hu₂ hu₁ n_21, c.disj_Q₁ hu₀ hu₁ n_01⟩
    have hc := congrArg Finset.card hun
    rw [c.card_R_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
    exact hc
  -- Helper eliminating `(c.D₁ u).Nonempty` for ANY `u ∈ c.U`:
  have kill_D_nonempty : ∀ u ∈ c.U, (c.D₁ u).Nonempty → False := by
    intro u hu ⟨y₀, hy₀D⟩
    set v₁ := c.w u
    set v₂ := c.w v₁
    have hv₁ : v₁ ∈ c.U := (c.move1a hu).1
    have hv₂ : v₂ ∈ c.U := (c.move1a hv₁).1
    have hw_v₂ : c.w v₂ = u := by
      have h := (c.U_eq_triple hv₁).2.2.2.2.1; rwa [c.winv_w hu] at h
    have hwinv_u : c.winv u = v₂ := (c.U_eq_triple hu).2.2.2.2.1.symm
    have hwinv_v₁ : c.winv v₁ = u := c.winv_w hu
    have hwinv_v₂ : c.winv v₂ = v₁ := c.winv_w hv₁
    obtain ⟨n_u_v2, n_u_v1, n_v2_v1⟩ : v₂ ≠ u ∧ u ≠ v₁ ∧ v₂ ≠ v₁ := by
      obtain ⟨_, a1, a2, a3, _, _⟩ := c.U_eq_triple hu
      rw [hwinv_u] at a1 a3; exact ⟨a1, a2, a3⟩
    have eq_u : (c.Q₁ u).card + (c.D₁ v₂).card = N := by
      obtain ⟨heq, hd⟩ := hAR₁_eq_A u hu
      have hc := congrArg Finset.card heq
      rw [c.card_A hu, Finset.card_union_of_disjoint hd, hwinv_u] at hc; exact hc.symm
    have eq_v₁ : (c.Q₁ v₁).card + (c.D₁ u).card = N := by
      obtain ⟨heq, hd⟩ := hAR₁_eq_A v₁ hv₁
      have hc := congrArg Finset.card heq
      rw [c.card_A hv₁, Finset.card_union_of_disjoint hd, hwinv_v₁] at hc; exact hc.symm
    have eq_v₂ : (c.Q₁ v₂).card + (c.D₁ v₁).card = N := by
      obtain ⟨heq, hd⟩ := hAR₁_eq_A v₂ hv₂
      have hc := congrArg Finset.card heq
      rw [c.card_A hv₂, Finset.card_union_of_disjoint hd, hwinv_v₂] at hc; exact hc.symm
    have eq_qsum : (c.Q₁ v₂).card + (c.Q₁ u).card + (c.Q₁ v₁).card = 2 * N := by
      have hun := c.union_Q₁ hu
      rw [hwinv_u, hR₁_eq] at hun
      have hd1 := c.disj_Q₁ hv₂ hu n_u_v2
      have hd2 : Disjoint (c.Q₁ v₂ ∪ c.Q₁ u) (c.Q₁ v₁) :=
        Finset.disjoint_union_left.mpr ⟨c.disj_Q₁ hv₂ hv₁ n_v2_v1, c.disj_Q₁ hu hv₁ n_u_v1⟩
      have hc := congrArg Finset.card hun
      rw [c.card_R_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
      exact hc
    -- From `(D_u)`, `N ≤ |Q₁ u|`, so `|Q₁ u| = N` and `|D₁ v₂| = 0`!
    have hDu := (c.ineq_D_of_mem_D₁ hu hy₀D).1
    rw [hS_empty u, hS_empty v₁, hS_empty (c.winv u)] at hDu
    have hQu_eq : (c.Q₁ u).card = N := by omega
    -- Could `D₁ v₁` be nonempty? If `y₁ ∈ D₁ v₁`, `(D_{v₁})` gives `N ≤ |Q₁ v₁|`, forcing `|D₁ u| = 0`, contradicting `hy₀D`!
    have hDv₁_zero : (c.D₁ v₁).card = 0 := by
      by_contra hne
      obtain ⟨y₁, hy₁D⟩ := Finset.card_pos.mp (by omega : 0 < (c.D₁ v₁).card)
      have hDv₁ := (c.ineq_D_of_mem_D₁ hv₁ hy₁D).1
      rw [hS_empty v₁, hS_empty (c.w v₁), hS_empty (c.winv v₁)] at hDv₁
      have : 0 < (c.D₁ u).card := Finset.card_pos.mpr ⟨y₀, hy₀D⟩
      omega
    have hQv₂_eq : (c.Q₁ v₂).card = N := by omega
    have hQv₁_eq : (c.Q₁ v₁).card = 0 := by omega
    have hQv₁_empty : c.Q₁ v₁ = ∅ := Finset.card_eq_zero.mp hQv₁_eq
    have hDu_card : (c.D₁ u).card = N := by omega
    have hDu_eq_Qu : c.D₁ u = c.Q₁ u :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    -- Pick two distinct `p₂ ≠ y' ∈ Q₁ u` (`N ≥ 2`):
    obtain ⟨p₂, hp₂Q, y', hy'Q, hpy'⟩ := Finset.one_lt_card.mp (by omega : 1 < (c.Q₁ u).card)
    obtain ⟨_, h_eq_y'⟩ := c.ineq_D_of_mem_D₁ hu (hDu_eq_Qu ▸ hy'Q)
    rw [hS_empty u, hS_empty v₁, hS_empty (c.winv u)] at h_eq_y'
    obtain ⟨hout_x', hx'_not_Qu⟩ := h_eq_y' (by omega)
    obtain ⟨_, h_eq_p₂⟩ := c.ineq_D_of_mem_D₁ hu (hDu_eq_Qu ▸ hp₂Q)
    rw [hS_empty u, hS_empty v₁, hS_empty (c.winv u)] at h_eq_p₂
    obtain ⟨_, hq₂_not_Qu⟩ := h_eq_p₂ (by omega)
    set x' := c.μ₁.val y'
    set q₂ := c.μ₁.val p₂
    -- `p₂ ∈ (Q₁ u).erase y' = N_out_star x' ∩ R₁`, so `rk x' p₂ ≤ k`:
    have hp₂_in_out : p₂ ∈ c.N_out_star x' :=
      (Finset.mem_inter.mp (hout_x' ▸ Finset.mem_erase.mpr ⟨hpy', hp₂Q⟩)).1
    have hx'p₂_lek : c.p.partnerRank x' p₂ ≤ k := (Finset.mem_filter.mp hp₂_in_out).2
    -- Both `x'` and `q₂` lie in `Q₁ v₂` (`since Q₁ v₁ = ∅` and `∉ Q₁ u`):
    have hx'_Qv₂ : x' ∈ c.Q₁ v₂ := by
      have hx'₁ : x' ∈ c.R₁ := c.closed_R₁ (Finset.mem_filter.mp hy'Q).1
      have hun := c.union_Q₁ hu ▸ hx'₁
      rw [hwinv_u, hQv₁_empty, Finset.union_empty] at hun
      exact (Finset.mem_union.mp hun).resolve_right hx'_not_Qu
    have hq₂_Qv₂ : q₂ ∈ c.Q₁ v₂ := by
      have hq₂₁ : q₂ ∈ c.R₁ := c.closed_R₁ (Finset.mem_filter.mp hp₂Q).1
      have hun := c.union_Q₁ hu ▸ hq₂₁
      rw [hwinv_u, hQv₁_empty, Finset.union_empty] at hun
      exact (Finset.mem_union.mp hun).resolve_right hq₂_not_Qu
    -- Confinement on `z₁ = p₂` (`μ₁ p₂ = q₂ ∈ Q₁ v₂ ⊆ A v₂`, `w v₂ = u`) gives `N_out_star p₂ ⊆ (Q₁ v₂).erase q₂`, hence equality (`size N - 1`):
    have hp₂₁ : p₂ ∈ c.R₁ := (Finset.mem_filter.mp hp₂Q).1
    have hconf_p₂ := c.N_out_star_confinement hp₂₁ hv₂ (c.Q₁_subset_A hv₂ hq₂_Qv₂)
    rw [hw_v₂] at hconf_p₂
    have hout_p₂_sub : c.N_out_star p₂ ⊆ (c.Q₁ v₂).erase q₂ := by
      intro z hz_out
      have hz_ne_q₂ : z ≠ q₂ := Finset.ne_of_mem_erase (Finset.mem_filter.mp hz_out).1
      have hzR : z ∈ c.R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hz_out).1)
      have hz₁ : z ∈ c.R₁ := hR₁_eq ▸ hzR
      have hun := c.union_Q₁ hu ▸ hz₁
      rw [hwinv_u, hQv₁_empty, Finset.union_empty] at hun
      rcases Finset.mem_union.mp hun with h_v2 | h_u
      · exact Finset.mem_erase.mpr ⟨hz_ne_q₂, h_v2⟩
      · exact (Finset.disjoint_left.mp hconf_p₂ hz_out (Finset.mem_union_left _ h_u)).elim
    have hout_p₂_eq : c.N_out_star p₂ = (c.Q₁ v₂).erase q₂ :=
      Finset.eq_of_subset_of_card_le hout_p₂_sub (by
        rw [Finset.card_erase_of_mem hq₂_Qv₂, c.card_N_out_star_of_R₁ hp₂₁]
        dsimp [N] at hQv₂_eq; omega)
    have hx'_ne_q₂ : x' ≠ q₂ := c.μ₁.val.injective.ne hpy'.symm
    have hx'_in_out_p₂ : x' ∈ c.N_out_star p₂ :=
      hout_p₂_eq ▸ Finset.mem_erase.mpr ⟨hx'_ne_q₂, hx'_Qv₂⟩
    have hp₂x'_lek : c.p.partnerRank p₂ x' ≤ k := (Finset.mem_filter.mp hx'_in_out_p₂).2
    -- `{x', p₂}` is an `H_k`-edge with `p₂ ≠ y' = μ₁ x'`, contradicting `dH_eq_one_of_mem_R₁`!
    have hx'₁ : x' ∈ c.R₁ := (Finset.mem_filter.mp hx'_Qv₂).1
    have hp₂_ne_x' : p₂ ≠ x' := fun h ↦
      Finset.disjoint_left.mp (c.disj_Q₁ hu hv₂ n_u_v2.symm) hp₂Q (h ▸ hx'_Qv₂)
    have hp₂_NH : p₂ ∈ c.NH x' :=
      c.mem_NH_iff.mpr ⟨c.R₁_subset_R hp₂₁, hp₂_ne_x'.symm, hx'p₂_lek, hp₂x'_lek⟩
    rw [(c.dH_eq_one_of_mem_R₁ hx'₁).1, c.μ₁.prop y', Finset.mem_singleton] at hp₂_NH
    exact hpy' hp₂_NH
  -- Yet `(D₁ u₀).card + (D₁ u₁).card + (D₁ u₂).card = N ≥ 2`, so at least one is nonempty!
  have hd_sum : (c.D₁ u₀).card + (c.D₁ u₁).card + (c.D₁ u₂).card = N := by omega
  by_cases hd0 : 0 < (c.D₁ u₀).card
  · exact kill_D_nonempty u₀ hu₀ (Finset.card_pos.mp hd0)
  · by_cases hd1 : 0 < (c.D₁ u₁).card
    · exact kill_D_nonempty u₁ hu₁ (Finset.card_pos.mp hd1)
    · have hd2 : 0 < (c.D₁ u₂).card := by omega
      exact kill_D_nonempty u₂ hu₂ (Finset.card_pos.mp hd2)

/-- Partition identity `q₀ + q₁ + q₂ + a₀ + a₁ + a₂ = 2 * (k - 1)` and `a₀ + a₁ + a₂ = |R₀| ≥ 1`. -/
lemma partition_cards_of_U {u₀ : Fin n} (hu₀ : u₀ ∈ c.U) :
    (c.Q₁ u₀).card + (c.Q₁ (c.w u₀)).card + (c.Q₁ (c.w (c.w u₀))).card +
      ((c.S_col u₀).card + (c.S_col (c.w u₀)).card + (c.S_col (c.w (c.w u₀))).card) =
        2 * (k - 1) ∧
    1 ≤ (c.S_col u₀).card + (c.S_col (c.w u₀)).card + (c.S_col (c.w (c.w u₀))).card := by
  obtain ⟨_, n_20, n_01, n_21, hww, _⟩ := c.U_eq_triple hu₀
  have hu₁ : c.w u₀ ∈ c.U := (c.move1a hu₀).1
  have hu₂ : c.winv u₀ ∈ c.U := c.winv_mem hu₀
  have hQ_card : (c.Q₁ u₀).card + (c.Q₁ (c.w u₀)).card + (c.Q₁ (c.w (c.w u₀))).card = c.R₁.card := by
    have hun := c.union_Q₁ hu₀
    have hd1 := c.disj_Q₁ hu₂ hu₀ n_20
    have hd2 : Disjoint (c.Q₁ (c.winv u₀) ∪ c.Q₁ u₀) (c.Q₁ (c.w u₀)) :=
      Finset.disjoint_union_left.mpr ⟨c.disj_Q₁ hu₂ hu₁ n_21, c.disj_Q₁ hu₀ hu₁ n_01⟩
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, ← hww] at hc
    omega
  have hS_card : (c.S_col u₀).card + (c.S_col (c.w u₀)).card + (c.S_col (c.w (c.w u₀))).card = c.R₀.card := by
    have hun := c.union_S_col hu₀
    have hd1 := c.disj_S_col n_20
    have hd2 : Disjoint (c.S_col (c.winv u₀) ∪ c.S_col u₀) (c.S_col (c.w u₀)) :=
      Finset.disjoint_union_left.mpr ⟨c.disj_S_col n_21, c.disj_S_col n_01⟩
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, ← hww] at hc
    omega
  have hR₀₁ : c.R₀.card + c.R₁.card = 2 * (k - 1) := by
    have hc := congrArg Finset.card c.union_R₀_R₁
    rw [Finset.card_union_of_disjoint c.disj_R₀_R₁, c.card_R_eq] at hc
    exact hc
  have hR₀_pos : 1 ≤ c.R₀.card := Finset.card_pos.mpr c.R0_nonempty
  omega

/-- **Lemma G (`contradiction`)**: Every `OddCounterexampleCtx n k` (`3 ≤ k`, `n = 2 * k + 1`) is
impossible (`False`). -/
theorem contradiction (c : OddCounterexampleCtx n k) : False := by
  obtain ⟨u₀, hu₀, _⟩ := c.exists_mem_U_ne ⟨0, by have := c.hn; omega⟩
  set u₁ := c.w u₀
  set u₂ := c.w u₁
  have hu₁ : u₁ ∈ c.U := (c.move1a hu₀).1
  have hu₂ : u₂ ∈ c.U := (c.move1a hu₁).1
  have hw₂_eq_0 : c.w u₂ = u₀ := by
    have h := (c.U_eq_triple hu₁).2.2.2.2.1; rwa [c.winv_w hu₀] at h
  -- Prove the 4 cyclic support cases (`Case 0`, `Case 3`, `Case 2`, `Case 1`) for arbitrary `v₀ ∈ U`:
  have case_one_or_two_setup : ∀ v₀ ∈ c.U,
      let v₁ := c.w v₀; let v₂ := c.w v₁
      let N := k - 1
      let q₀ := (c.Q₁ v₀).card; let q₁ := (c.Q₁ v₁).card; let q₂ := (c.Q₁ v₂).card
      let d₀ := (c.D₁ v₀).card; let d₁ := (c.D₁ v₁).card; let d₂ := (c.D₁ v₂).card
      let a₀ := (c.S_col v₀).card; let a₁ := (c.S_col v₁).card; let a₂ := (c.S_col v₂).card
      let s₂ := (c.A v₂ ∩ c.S_col v₁).card
      2 ≤ N ∧ q₀ + q₁ + q₂ + (a₀ + a₁ + a₂) = 2 * N ∧ 1 ≤ a₀ + a₁ + a₂ ∧
      d₀ ≤ q₀ ∧ d₁ ≤ q₁ ∧ d₂ ≤ q₂ ∧ s₂ ≤ a₁ ∧
      3 * N ≤ 3 * q₀ + 3 * d₂ + 3 * a₂ + a₁ ∧
      3 * N ≤ 3 * q₁ + 3 * d₀ + 3 * a₀ + a₂ ∧
      3 * N ≤ 3 * q₂ + 3 * d₁ + 3 * s₂ + a₀ ∧
      3 * N ≤ 3 * (d₀ + d₁ + d₂) + a₀ + a₁ + a₂ ∧
      (a₁ < 3 * s₂ → q₀ ≤ q₁ + q₂) := by
    intro v₀ hv₀
    dsimp only
    set v₁ := c.w v₀
    set v₂ := c.w v₁
    have hv₁ : v₁ ∈ c.U := (c.move1a hv₀).1
    have hv₂ : v₂ ∈ c.U := (c.move1a hv₁).1
    have hw_v₂ : c.w v₂ = v₀ := by
      have h := (c.U_eq_triple hv₁).2.2.2.2.1; rwa [c.winv_w hv₀] at h
    have hwinv_0 : c.winv v₀ = v₂ := (c.U_eq_triple hv₀).2.2.2.2.1.symm
    have hwinv_1 : c.winv v₁ = v₀ := c.winv_w hv₀
    have hwinv_2 : c.winv v₂ = v₁ := c.winv_w hv₁
    obtain ⟨hpart, ha_pos⟩ := c.partition_cards_of_U hv₀
    have hd0_le : (c.D₁ v₀).card ≤ (c.Q₁ v₀).card := Finset.card_le_card Finset.inter_subset_left
    have hd1_le : (c.D₁ v₁).card ≤ (c.Q₁ v₁).card := Finset.card_le_card Finset.inter_subset_left
    have hd2_le : (c.D₁ v₂).card ≤ (c.Q₁ v₂).card := Finset.card_le_card Finset.inter_subset_left
    have hs0_le : (c.A v₀ ∩ c.S_col v₂).card ≤ (c.S_col v₂).card := Finset.card_le_card Finset.inter_subset_right
    have hs1_le : (c.A v₁ ∩ c.S_col v₀).card ≤ (c.S_col v₀).card := Finset.card_le_card Finset.inter_subset_right
    have hs2_le : (c.A v₂ ∩ c.S_col v₁).card ≤ (c.S_col v₁).card := Finset.card_le_card Finset.inter_subset_right
    have hA0 := c.ineq_A_sharp hv₀; rw [hwinv_0] at hA0
    have hA1 := c.ineq_A_sharp hv₁; rw [hwinv_1] at hA1
    have hA2 := c.ineq_A_sharp hv₂; rw [hwinv_2, hw_v₂] at hA2
    have hCross : (c.S_col v₁).card < 3 * (c.A v₂ ∩ c.S_col v₁).card →
        (c.Q₁ v₀).card ≤ (c.Q₁ v₁).card + (c.Q₁ v₂).card := by
      intro hgt
      have hc := c.ineq_Cross hv₀ (by rwa [hwinv_0])
      rwa [hwinv_0] at hc
    have hk3 := c.hk
    dsimp +zetaDelta only [v₁, v₂] at *
    refine ⟨by omega, hpart, ha_pos, hd0_le, hd1_le, hd2_le, hs2_le,
      by omega, by omega, hA2, by omega, hCross⟩
  -- Case 0 (`d₀ = d₁ = d₂ = 0`):
  have kill_zero : (c.D₁ u₀).card = 0 → (c.D₁ u₁).card = 0 → (c.D₁ u₂).card = 0 → False := by
    intro h0 h1 h2
    obtain ⟨hN2, hpart, _, _, _, _, _, _, _, _, hstar, _⟩ := case_one_or_two_setup u₀ hu₀
    dsimp +zetaDelta only [u₁, u₂] at h1 h2
    omega
  -- Case 1 (`d₀ ≥ 1, d₁ = 0, d₂ = 0` for arbitrary `v₀ ∈ U`):
  have kill_one : ∀ v₀ ∈ c.U, 1 ≤ (c.D₁ v₀).card →
      (c.D₁ (c.w v₀)).card = 0 → (c.D₁ (c.w (c.w v₀))).card = 0 → False := by
    intro v₀ hv₀ hd0 hd1 hd2
    obtain ⟨hN2, hpart, ha_pos, hd0_le, _, _, hs2_le, hA0, hA1, hA2, hstar, hCross⟩ :=
      case_one_or_two_setup v₀ hv₀
    -- `3 q₁ + a₀ + 2 a₂ ≤ a₁` forces `a₁ ≥ 1` and `a₁ < 3 s₂`, so `hCross` fires!
    have hs2_gt : (c.S_col (c.w v₀)).card < 3 * (c.A (c.w (c.w v₀)) ∩ c.S_col (c.w v₀)).card := by
      omega
    have hq0_le := hCross hs2_gt
    omega
  -- Case 2 (`d₀ ≥ 1, d₁ ≥ 1, d₂ = 0` for arbitrary `v₀ ∈ U`):
  have kill_two : ∀ v₀ ∈ c.U, 1 ≤ (c.D₁ v₀).card →
      1 ≤ (c.D₁ (c.w v₀)).card → (c.D₁ (c.w (c.w v₀))).card = 0 → False := by
    intro v₀ hv₀ hd0 hd1 hd2
    obtain ⟨hN2, hpart, ha_pos, hd0_le, hd1_le, _, hs2_le, hA0, hA1, hA2, hstar, hCross⟩ :=
      case_one_or_two_setup v₀ hv₀
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (c.D₁ v₀).card)
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < (c.D₁ (c.w v₀)).card)
    have hv₁ : c.w v₀ ∈ c.U := (c.move1a hv₀).1
    have hwinv_0 : c.winv v₀ = c.w (c.w v₀) := (c.U_eq_triple hv₀).2.2.2.2.1.symm
    have hwinv_1 : c.winv (c.w v₀) = v₀ := c.winv_w hv₀
    have hD0 := (c.ineq_D_of_mem_D₁ hv₀ hy₀).1
    rw [hwinv_0] at hD0
    have hD1 := (c.ineq_D_of_mem_D₁ hv₁ hy₁).1
    rw [hwinv_1] at hD1
    by_cases hs2_gt : (c.S_col (c.w v₀)).card < 3 * (c.A (c.w (c.w v₀)) ∩ c.S_col (c.w v₀)).card
    · have hq0_le := hCross hs2_gt
      omega
    · omega
  -- Case 3 (`d₀ ≥ 1, d₁ ≥ 1, d₂ ≥ 1`):
  have kill_three : 1 ≤ (c.D₁ u₀).card → 1 ≤ (c.D₁ u₁).card → 1 ≤ (c.D₁ u₂).card → False := by
    intro hd0 hd1 hd2
    obtain ⟨hN2, hpart, ha_pos, hd0_le, hd1_le, hd2_le, _, _, _, _, hstar, _⟩ :=
      case_one_or_two_setup u₀ hu₀
    have hwinv_0 : c.winv u₀ = u₂ := (c.U_eq_triple hu₀).2.2.2.2.1.symm
    have hwinv_1 : c.winv u₁ = u₀ := c.winv_w hu₀
    have hwinv_2 : c.winv u₂ = u₁ := c.winv_w hu₁
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (c.D₁ u₀).card)
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < (c.D₁ u₁).card)
    obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp (by omega : 0 < (c.D₁ u₂).card)
    have hD0 := (c.ineq_D_of_mem_D₁ hu₀ hy₀).1; rw [hwinv_0] at hD0
    have hD1 := (c.ineq_D_of_mem_D₁ hu₁ hy₁).1; rw [hwinv_1] at hD1
    have hD2 := (c.ineq_D_of_mem_D₁ hu₂ hy₂).1; rw [hw₂_eq_0, hwinv_2] at hD2
    -- Tightness forces `D₁ u_m = Q₁ u_m` AND equality in `(D_{u_m})` for all `m ∈ {0, 1, 2}`!
    dsimp +zetaDelta only [u₁, u₂] at hd1 hd2 hD0 hD1 hD2
    have hq0_le : (c.Q₁ u₀).card ≤ (c.D₁ u₀).card := by omega
    have hq1_le : (c.Q₁ (c.w u₀)).card ≤ (c.D₁ (c.w u₀)).card := by omega
    have hq2_le : (c.Q₁ (c.w (c.w u₀))).card ≤ (c.D₁ (c.w (c.w u₀))).card := by omega
    have heq0 : 3 * (k - 1) =
        3 * (c.Q₁ u₀).card + 3 * (c.S_col u₀).card +
        (c.S_col (c.w u₀)).card + (c.S_col (c.w (c.w u₀))).card := by omega
    have heq1 : 3 * (k - 1) =
        3 * (c.Q₁ (c.w u₀)).card + 3 * (c.S_col (c.w u₀)).card +
        (c.S_col (c.w (c.w u₀))).card + (c.S_col u₀).card := by omega
    have heq2 : 3 * (k - 1) =
        3 * (c.Q₁ (c.w (c.w u₀))).card + 3 * (c.S_col (c.w (c.w u₀))).card +
        (c.S_col u₀).card + (c.S_col (c.w u₀)).card := by omega
    have hDQ_0 : c.D₁ u₀ = c.Q₁ u₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hq0_le
    have hDQ_1 : c.D₁ u₁ = c.Q₁ u₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hq1_le
    have hDQ_2 : c.D₁ u₂ = c.Q₁ u₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hq2_le
    have eq_tight : ∀ v ∈ c.U, ∀ w' ∈ c.Q₁ v,
        c.N_out_star (c.μ₁.val w') ∩ c.R₁ = (c.Q₁ v).erase w' ∧ c.μ₁.val w' ∉ c.Q₁ v := by
      intro v hv w' hw'
      obtain ⟨hU_eq, _, _, _, _, _⟩ := c.U_eq_triple hu₀
      have hv_in : v ∈ ({u₂, u₀, u₁} : Finset (Fin n)) := by
        rw [← hwinv_0]; exact hU_eq ▸ hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
      rcases hv_in with hv_eq | hv_eq | hv_eq <;> subst v
      · refine (c.ineq_D_of_mem_D₁ hu₂ (hDQ_2 ▸ hw')).2 ?_
        rw [hw₂_eq_0, hwinv_2]; exact heq2
      · refine (c.ineq_D_of_mem_D₁ hu₀ (hDQ_0 ▸ hw')).2 ?_
        rw [hwinv_0]; exact heq0
      · refine (c.ineq_D_of_mem_D₁ hu₁ (hDQ_1 ▸ hw')).2 ?_
        rw [hwinv_1]; exact heq1
    -- `(x, y₀, z)` tournament check in `R₁`:
    have hy₀Q : y₀ ∈ c.Q₁ u₀ := hDQ_0 ▸ hy₀
    set x := c.μ₁.val y₀
    obtain ⟨hout_x, hx_not_0⟩ := eq_tight u₀ hu₀ y₀ hy₀Q
    have hx₁ : x ∈ c.R₁ := c.closed_R₁ (Finset.mem_filter.mp hy₀Q).1
    have hx_in_12 : x ∈ c.Q₁ u₁ ∨ x ∈ c.Q₁ u₂ := by
      have hun := c.union_Q₁ hu₀ ▸ hx₁
      rw [hwinv_0] at hun
      simp only [Finset.mem_union] at hun
      rcases hun with (h2 | h0) | h1
      · exact Or.inr h2
      · exact (hx_not_0 h0).elim
      · exact Or.inl h1
    -- Helper for `x ∈ Q₁ u_a`, `z ∈ Q₁ u_b` (`u_a, u_b ∈ U`, `u_a ≠ u₀`, `u_b ≠ u₀`, `u_b ≠ u_a`):
    have tournament_kill : ∀ u_a u_b : Fin n, u_a ∈ c.U → u_b ∈ c.U →
        u_a ≠ u₀ → u_b ≠ u₀ → u_b ≠ u_a → x ∈ c.Q₁ u_a → (c.Q₁ u_b).Nonempty → False := by
      intro u_a u_b hua hub ha0 hb0 hba hx_Qa ⟨z, hz_Qb⟩
      obtain ⟨hout_y₀, _⟩ := eq_tight u_a hua x hx_Qa
      rw [c.μ₁.prop y₀] at hout_y₀
      have hz₁ : z ∈ c.R₁ := (Finset.mem_filter.mp hz_Qb).1
      set w_z := c.μ₁.val z
      have hw_z₁ : w_z ∈ c.R₁ := c.closed_R₁ hz₁
      -- Pick `u_c ∈ U` with `w_z ∈ Q₁ u_c`:
      obtain ⟨u_c, huc, hw_z_Qc⟩ : ∃ u_c ∈ c.U, w_z ∈ c.Q₁ u_c := by
        have hun := c.union_Q₁ hu₀ ▸ hw_z₁
        rw [hwinv_0] at hun
        simp only [Finset.mem_union] at hun
        rcases hun with (h2 | h0) | h1
        · exact ⟨u₂, hu₂, h2⟩
        · exact ⟨u₀, hu₀, h0⟩
        · exact ⟨u₁, hu₁, h1⟩
      obtain ⟨hout_z, _⟩ := eq_tight u_c huc w_z hw_z_Qc
      rw [c.μ₁.prop z] at hout_z
      -- `z ∉ Q₁ u₀` (`u_b ≠ u₀`) and `z ∉ Q₁ u_a` (`u_b ≠ u_a`):
      have hz_not_Q0 : z ∉ c.Q₁ u₀ :=
        Finset.disjoint_left.mp (c.disj_Q₁ hub hu₀ hb0) hz_Qb
      have hz_not_Qa : z ∉ c.Q₁ u_a :=
        Finset.disjoint_left.mp (c.disj_Q₁ hub hua hba) hz_Qb
      have hz_ne_y₀ : z ≠ y₀ := fun h ↦ hz_not_Q0 (h ▸ hy₀Q)
      have hz_ne_x : z ≠ x := fun h ↦ hz_not_Qa (h ▸ hx_Qa)
      -- `z ∉ N_out_star x`, so `rk x z > k`; since `dNon z = 0`, `rk z x ≤ k`, hence `x ∈ N_out_star z ∩ R₁ = (Q₁ u_c).erase w_z`!
      have hxz_gt : k < c.p.partnerRank x z := by
        by_contra hle; push Not at hle
        have hmem : z ∈ c.N_out_star x ∩ c.R₁ := Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by rw [c.μ₁.prop y₀]; exact hz_ne_y₀,
            Finset.mem_erase.mpr ⟨hz_ne_x, c.R₁_subset_R hz₁⟩⟩, hle⟩, hz₁⟩
        exact hz_not_Q0 (Finset.mem_of_mem_erase (hout_x ▸ hmem))
      have hzx_lek : c.p.partnerRank z x ≤ k := by
        by_contra hgt
        have hd0_z := (c.hasU_and_dNon_zero_of_R1 hz₁).2
        have hnon : x ∈ c.N_non z := Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hz_ne_x.symm, c.R₁_subset_R hx₁⟩, by omega, hxz_gt⟩
        have : 0 < c.dNon z := Finset.card_pos.mpr ⟨x, hnon⟩
        omega
      have hx_ne_wz : x ≠ w_z := fun h ↦ by
        have := congrArg c.μ₁.val h; rw [c.μ₁.prop y₀, c.μ₁.prop z] at this; exact hz_ne_y₀ this.symm
      have hx_in_Qc : x ∈ c.Q₁ u_c := Finset.mem_of_mem_erase (hout_z ▸ Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx_ne_wz,
          Finset.mem_erase.mpr ⟨hz_ne_x.symm, c.R₁_subset_R hx₁⟩⟩, hzx_lek⟩, hx₁⟩)
      -- Similarly `z ∉ N_out_star y₀`, so `rk y₀ z > k`, `rk z y₀ ≤ k`, hence `y₀ ∈ Q₁ u_c`!
      have hy₀z_gt : k < c.p.partnerRank y₀ z := by
        by_contra hle; push Not at hle
        have hmem : z ∈ c.N_out_star y₀ ∩ c.R₁ := Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz_ne_x,
            Finset.mem_erase.mpr ⟨hz_ne_y₀, c.R₁_subset_R hz₁⟩⟩, hle⟩, hz₁⟩
        exact hz_not_Qa (Finset.mem_of_mem_erase (hout_y₀ ▸ hmem))
      have hzy₀_lek : c.p.partnerRank z y₀ ≤ k := by
        by_contra hgt
        have hd0_z := (c.hasU_and_dNon_zero_of_R1 hz₁).2
        have hnon : y₀ ∈ c.N_non z := Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hz_ne_y₀.symm, c.R₁_subset_R (Finset.mem_filter.mp hy₀Q).1⟩, by omega, hy₀z_gt⟩
        have : 0 < c.dNon z := Finset.card_pos.mpr ⟨y₀, hnon⟩
        omega
      have hy₀_ne_wz : y₀ ≠ w_z := fun h ↦ by
        have := congrArg c.μ₁.val h; rw [c.μ₁.prop z] at this; exact hz_ne_x this.symm
      have hy₀_in_Qc : y₀ ∈ c.Q₁ u_c := Finset.mem_of_mem_erase (hout_z ▸ Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy₀_ne_wz,
          Finset.mem_erase.mpr ⟨hz_ne_y₀.symm, c.R₁_subset_R (Finset.mem_filter.mp hy₀Q).1⟩⟩, hzy₀_lek⟩,
          (Finset.mem_filter.mp hy₀Q).1⟩)
      -- `x ∈ Q₁ u_a ∩ Q₁ u_c → u_c = u_a`, while `y₀ ∈ Q₁ u₀ ∩ Q₁ u_c → u_c = u₀`, contradicting `u_a ≠ u₀`!
      have hca : u_c = u_a := by
        by_contra hne; exact Finset.disjoint_left.mp (c.disj_Q₁ huc hua hne) hx_in_Qc hx_Qa
      have hc0 : u_c = u₀ := by
        by_contra hne; exact Finset.disjoint_left.mp (c.disj_Q₁ huc hu₀ hne) hy₀_in_Qc hy₀Q
      exact ha0 (hca.symm.trans hc0)
    obtain ⟨_, n_20, n_01, n_21, hww_0, _⟩ := c.U_eq_triple hu₀
    rw [show c.winv u₀ = u₂ from hww_0.symm] at n_20 n_21
    rcases hx_in_12 with hx1 | hx2
    · exact tournament_kill u₁ u₂ hu₁ hu₂ n_01.symm n_20 n_21 hx1 ⟨y₂, hDQ_2 ▸ hy₂⟩
    · exact tournament_kill u₂ u₁ hu₂ hu₁ n_20 n_01.symm n_21.symm hx2 ⟨y₁, hDQ_1 ▸ hy₁⟩
  -- Dispatch all 8 Boolean patterns of `((D₁ u₀).card = 0, (D₁ u₁).card = 0, (D₁ u₂).card = 0)`:
  by_cases z0 : (c.D₁ u₀).card = 0 <;>
    by_cases z1 : (c.D₁ u₁).card = 0 <;>
    by_cases z2 : (c.D₁ u₂).card = 0
  · exact kill_zero z0 z1 z2
  · exact kill_one u₂ hu₂ (by omega) (by rwa [hw₂_eq_0]) (by rw [hw₂_eq_0]; exact z1)
  · exact kill_one u₁ hu₁ (by omega) z2 (by change (c.D₁ (c.w u₂)).card = 0; rwa [hw₂_eq_0])
  · exact kill_two u₁ hu₁ (by omega) (by change 1 ≤ (c.D₁ u₂).card; omega)
      (by change (c.D₁ (c.w u₂)).card = 0; rwa [hw₂_eq_0])
  · exact kill_one u₀ hu₀ (by omega) z1 z2
  · exact kill_two u₂ hu₂ (by omega) (by rw [hw₂_eq_0]; omega) (by rw [hw₂_eq_0]; exact z1)
  · exact kill_two u₀ hu₀ (by omega) (by change 1 ≤ (c.D₁ u₁).card; omega) z2
  · exact kill_three (by omega) (by omega) (by omega)

end OddCounterexampleCtx

/-! ### 6. Main Odd-Market Existence Theorem, Exact Threshold, & Conjecture Disproof -/

/-- **General Odd-Market Existence Theorem**: For every `k ≥ 3` and every complete strict preference
profile `p` on `2 * k + 1` agents, there exists a `k`-stable matching. -/
theorem exists_kStable_odd {k : ℕ} (hk : 3 ≤ k) (p : CompleteProfile (2 * k + 1)) :
    ∃ μ : Matching (Fin (2 * k + 1)), IsKStable ⊤ p.partnerRank k μ := by
  classical
  by_contra hno
  push Not at hno
  let Good : Finset (Matching (Fin (2 * k + 1))) :=
    Finset.univ.filter (fun μ : Matching (Fin (2 * k + 1)) ↦
      ∀ x : Fin (2 * k + 1), μ.val x ≠ x → p.partnerRank x (μ.val x) ≤ k)
  have hGood_ne : Good.Nonempty :=
    ⟨emptyMatching (Fin (2 * k + 1)), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun x hx ↦ (hx rfl).elim⟩⟩
  obtain ⟨μ₁, hμ₁_mem, hμ₁_max⟩ := Good.exists_max_image Matching.matchedCard hGood_ne
  let c : OddCounterexampleCtx (2 * k + 1) k :=
    { hk := hk
      hn := rfl
      p := p
      hno_stable := hno
      μ₁ := μ₁
      hμ₁_good := (Finset.mem_filter.mp hμ₁_mem).2
      hμ₁_max := fun μ' h' ↦ hμ₁_max μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩) }
  exact c.contradiction

/-- **Exact Stability Threshold for All Odd Markets $2k + 1 \ge 7$**:
For every integer `k ≥ 3`, `stabilityThreshold (2 * k + 1) = k`. -/
theorem stabilityThreshold_odd {k : ℕ} (hk : 3 ≤ k) :
    stabilityThreshold (2 * k + 1) = k := by
  apply Nat.le_antisymm
  · exact stabilityThreshold_le (by omega) (exists_kStable_odd hk)
  · have hge := stabilityThreshold_ge_of_seven_le (N := 2 * k + 1) (by omega)
    omega

/-- **Complete Disproof of `FanelliMoscardelli.stability_threshold_tight`
(`google-deepmind/formal-conjectures`, `FormalConjectures/Paper/ApproximatelyStableMatching.lean`)**:
There is NO eventual threshold `N₀ ≥ 3` beyond which `stabilityThreshold N = (N + 1) / 2` holds;
every odd market size `N = 2 * k + 1 ≥ 7` satisfies `stabilityThreshold (2 * k + 1) = k < k + 1 = (N + 1) / 2`. -/
theorem not_stability_threshold_tight :
    ¬ (∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, stabilityThreshold N = (N + 1) / 2) := by
  rintro ⟨N₀, _, hall⟩
  let k : ℕ := max 3 N₀
  have hk : 3 ≤ k := le_max_left 3 N₀
  have hge : N₀ ≤ 2 * k + 1 := by
    have : N₀ ≤ k := le_max_right 3 N₀
    omega
  have heq := hall (2 * k + 1) hge
  rw [stabilityThreshold_odd hk] at heq
  omega

end Roommates

end
