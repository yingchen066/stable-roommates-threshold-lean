/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import StableRoommatesThreshold.EvenBasic

@[expose] public section

/-!
# Bijective Tournament Structure on $U' = U \setminus \{z\}$ ($N = 2m,\; m \ge 4$)

Building on `EvenCounterexampleCtx.exists_pariah_all_hate`, this module establishes that on
$U' := U \setminus \{\mathrm{pariah}\}$ ($|U'| = 2r - 1 \ge 3$):
1. Every $u \in U'$ has a **unique** top-$(m-1)$ candidate $g(u)$ inside $U'$ (`unique_top_in_U'`);
2. The induced map $g : U' \to U'$ is injective and surjective on $U'$, with no fixed points and no
   $2$-cycles (`g_mem_U'`, `g_ne_self`, `g_g_ne_self`, `g_surjOn_U'`);
3. $|U| \le m + 2$ (`card_U_le_m_add_two`), eliminating all $2r > m + 2$;
4. Every $u \in U'$ satisfies $|A_R(u)| = m - 2$ (`card_A_eq_m_sub_two`);
5. No matched vertex $a \in R$ forms an $H_{m-1}$-edge with `pariah` (`not_hk_pariah_R`).
-/

namespace Roommates

namespace EvenCounterexampleCtx

variable {n m : ℕ} (c : EvenCounterexampleCtx n m)

/-- Distinguished pariah agent `z ∈ U` ranked `2 * m - 1` by all `u ∈ U.erase z`. -/
noncomputable def pariah : Fin n := c.exists_pariah_all_hate.choose

lemma pariah_mem : c.pariah ∈ c.U := c.exists_pariah_all_hate.choose_spec.1

lemma w_eq_pariah {u : Fin n} (hu : u ∈ c.U.erase c.pariah) : c.w u = c.pariah :=
  c.exists_pariah_all_hate.choose_spec.2 u hu

attribute [irreducible] pariah

/-- The `(2r - 1)`-element black core `U' = U \ {pariah}`. -/
noncomputable def U' : Finset (Fin n) := c.U.erase c.pariah

lemma mem_U'_iff {x : Fin n} : x ∈ c.U' ↔ x ≠ c.pariah ∧ x ∈ c.U := Finset.mem_erase

lemma pariah_not_mem_U' : c.pariah ∉ c.U' := Finset.notMem_erase _ _

lemma partnerRank_pariah_of_mem_U' {u : Fin n} (hu : u ∈ c.U') :
    c.p.partnerRank u c.pariah = 2 * m - 1 :=
  (c.eq_w_iff u c.pariah).mp (c.w_eq_pariah hu).symm

lemma three_le_card_U' : 3 ≤ c.U'.card := by
  unfold U'
  rw [Finset.card_erase_of_mem c.pariah_mem]
  have := c.four_le_card_U
  omega

/-- Key Lemma 1: For every `x ∈ U'` with `x ≠ c.w c.pariah`, `y := c.med x` lies in `U'.erase x`,
satisfies `c.p.partnerRank y x ≤ m - 1`, and ranks every `v ∈ (U'.erase x).erase y` at `≥ m`. -/
lemma med_props_of_ne_w_pariah {x : Fin n} (hxU' : x ∈ c.U') (hx_nw : x ≠ c.w c.pariah) :
    c.med x ∈ c.U'.erase x ∧
    c.p.partnerRank (c.med x) x ≤ m - 1 ∧
    (∀ v ∈ (c.U'.erase x).erase (c.med x),
      c.p.partnerRank (c.med x) x + (m - 1) ≤ c.p.partnerRank (c.med x) v) := by
  have hm4 := c.hm
  obtain ⟨r, hr⟩ := c.even_U
  have hr2 : 2 ≤ r := by have := c.four_le_card_U; omega
  have hxU : x ∈ c.U := (c.mem_U'_iff.mp hxU').2
  have hxp : x ≠ c.pariah := (c.mem_U'_iff.mp hxU').1
  -- Step 1: `c.med x ∈ c.U'.erase x`.
  have hmed_mem : c.med x ∈ c.U'.erase x := by
    by_contra hnot
    let S := c.U'.erase x
    have hcardS : S.card = 2 * (r - 1) := by
      dsimp [S]
      rw [Finset.card_erase_of_mem hxU']
      unfold U'
      rw [Finset.card_erase_of_mem c.pariah_mem]; omega
    obtain ⟨μ_S, hfixS, hmemS⟩ := exists_fixedPointFree_on_even (r - 1) S hcardS
    have hp_notS : c.pariah ∉ S := fun h ↦ c.pariah_not_mem_U' (Finset.mem_of_mem_erase h)
    have hx_notS : x ∉ S := Finset.notMem_erase x _
    let μ_U := μ_S.pairSingles hxp.symm (hfixS c.pariah hp_notS) (hfixS x hx_notS)
    have hfix_U : ∀ y ∉ c.U, μ_U.val y = y := by
      intro y hy
      have hyp : y ≠ c.pariah := fun h ↦ hy (h ▸ c.pariah_mem)
      have hyx : y ≠ x := fun h ↦ hy (h ▸ hxU)
      rw [Matching.pairSingles_of_ne μ_S hxp.symm (hfixS c.pariah hp_notS) (hfixS x hx_notS) hyp hyx]
      exact hfixS y (fun h ↦ hy (c.mem_U'_iff.mp (Finset.mem_of_mem_erase h)).2)
    let μ := Matching.disjointComp c.U c.μ₁ μ_U (fun y hy ↦ c.fix_U hy) hfix_U
    refine c.hno_stable μ ⟨isAcceptable_top _, fun i j hblk ↦ ?_⟩
    have hR_dead : ∀ y ∈ c.R, ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ y q := by
      intro y hyR q
      apply c.p.not_isKBlockingPair_of_le μ _ q
      rw [Matching.disjointComp_apply_not_mem _ _ _ _ _ (Finset.disjoint_left.mp c.disj_RU hyR)]
      exact c.hμ₁_good y (c.mem_R_iff.mp hyR)
    have hrk_non_x : ∀ y ∈ c.U.erase x, c.p.partnerRank y (μ.val y) ≤ 2 * m - 2 := by
      intro y hy_er
      have hyU : y ∈ c.U := Finset.mem_of_mem_erase hy_er
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy_er
      rw [Matching.disjointComp_apply_mem _ _ _ _ _ hyU]
      by_cases hyp : y = c.pariah
      · subst hyp
        have hval : μ_U.val c.pariah = x := by simp [μ_U]
        rw [hval]
        exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hxp hx_nw
      · have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyx, c.mem_U'_iff.mpr ⟨hyp, hyU⟩⟩
        rw [Matching.pairSingles_of_ne μ_S hxp.symm (hfixS c.pariah hp_notS) (hfixS x hx_notS) hyp hyx]
        obtain ⟨hm_y, hne⟩ := hmemS y hyS
        have hm_ne_p : μ_S.val y ≠ c.pariah :=
          (c.mem_U'_iff.mp (Finset.mem_of_mem_erase hm_y)).1
        exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hne
          (by rw [c.w_eq_pariah (Finset.mem_of_mem_erase hyS)]; exact hm_ne_p)
    -- Helper ruling out `{x, q}` blocking for `q ∈ c.U`:
    have not_x_blk : ∀ q ∈ c.U, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ x q := by
      intro q hqU ⟨hadj, hne_mu, hgx, hgq⟩
      have hxq : x ≠ q := (SimpleGraph.top_adj _ _).1 hadj
      have hqp : q ≠ c.pariah := fun h ↦ by
        subst h; apply hne_mu
        rw [Matching.disjointComp_apply_mem _ _ _ _ _ hxU]; simp [μ_U]
      have hqS : q ∈ S := Finset.mem_erase.mpr ⟨hxq.symm, c.mem_U'_iff.mpr ⟨hqp, hqU⟩⟩
      have hbq := hrk_non_x q (Finset.mem_erase.mpr ⟨hxq.symm, hqU⟩)
      have hbx : c.p.partnerRank x (μ.val x) ≤ 2 * m - 1 := by
        have hne_xx : μ.val x ≠ x := by
          rw [Matching.disjointComp_apply_mem _ _ _ _ _ hxU]; simp [μ_U, hxp.symm]
        exact c.partnerRank_le_two_m_sub_one_of_ne hne_xx
      have hq_le : c.p.partnerRank q x ≤ m - 1 := by omega
      have hx_ge : m ≤ c.p.partnerRank x q := (c.indep_U hxU hqU hxq).resolve_right (by omega)
      have hx_eq_m : c.p.partnerRank x q = m := by omega
      exact hnot (((c.eq_med_iff x q).mpr hx_eq_m) ▸ hqS)
    rcases c.mem_R_or_U i with hiR | hiU
    · exact hR_dead i hiR j hblk
    · rcases c.mem_R_or_U j with hjR | hjU
      · exact hR_dead j hjR i hblk.symm
      · by_cases hix : i = x
        · subst hix; exact not_x_blk j hjU hblk
        · by_cases hjx : j = x
          · subst hjx; exact not_x_blk i hiU hblk.symm
          · rcases hblk with ⟨hadj, _, hgi, hgj⟩
            have hbi := hrk_non_x i (Finset.mem_erase.mpr ⟨hix, hiU⟩)
            have hbj := hrk_non_x j (Finset.mem_erase.mpr ⟨hjx, hjU⟩)
            rcases c.indep_U hiU hjU ((SimpleGraph.top_adj _ _).1 hadj) with hge | hge <;> omega
  -- Step 2: For EVERY `v ∈ (U'.erase x).erase (c.med x)`, pairing `c.pariah ↔ x`, `c.med x ↔ v`,
  -- and pairing the remaining `2*(r-2)` vertices forces `{x, c.med x}` to block!
  set y := c.med x
  have hgain_all : ∀ v ∈ (c.U'.erase x).erase y,
      c.p.partnerRank y x + (m - 1) ≤ c.p.partnerRank y v := by
    intro v hv_er2
    by_contra hlt_gain
    let W := ((c.U'.erase x).erase y).erase v
    have hcardW : W.card = 2 * (r - 2) := by
      dsimp [W]
      rw [Finset.card_erase_of_mem hv_er2, Finset.card_erase_of_mem hmed_mem,
        Finset.card_erase_of_mem hxU']
      unfold U'
      rw [Finset.card_erase_of_mem c.pariah_mem]
      omega
    obtain ⟨μ_W, hfixW, hmemW⟩ := exists_fixedPointFree_on_even (r - 2) W hcardW
    have hyU' : y ∈ c.U' := Finset.mem_of_mem_erase hmed_mem
    have hyU : y ∈ c.U := (c.mem_U'_iff.mp hyU').2
    have hyp : y ≠ c.pariah := (c.mem_U'_iff.mp hyU').1
    have hyx : y ≠ x := Finset.ne_of_mem_erase hmed_mem
    have hv_er1 : v ∈ c.U'.erase x := Finset.mem_of_mem_erase hv_er2
    have hvU' : v ∈ c.U' := Finset.mem_of_mem_erase hv_er1
    have hvU : v ∈ c.U := (c.mem_U'_iff.mp hvU').2
    have hvp : v ≠ c.pariah := (c.mem_U'_iff.mp hvU').1
    have hvx : v ≠ x := Finset.ne_of_mem_erase hv_er1
    have hvy : v ≠ y := Finset.ne_of_mem_erase hv_er2
    have hfix4 : ∀ z, (z = c.pariah ∨ z = x ∨ z = y ∨ z = v) → μ_W.val z = z := by
      intro z hz
      rcases hz with hz | hz | hz | hz <;> rw [hz]
      · exact hfixW _ (fun h ↦ c.pariah_not_mem_U' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
      · exact hfixW _ (fun h ↦ Finset.notMem_erase x _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
      · exact hfixW _ (fun h ↦ Finset.notMem_erase y _ (Finset.mem_of_mem_erase h))
      · exact hfixW _ (Finset.notMem_erase v _)
    let μ_U := Matching.addTwoPairs c.pariah x y v μ_W hxp.symm hvy.symm
      hyp.symm hvp.symm hyx.symm hvx.symm hfix4
    have hfix_U : ∀ z ∉ c.U, μ_U.val z = z := by
      intro z hz
      dsimp [μ_U]; rw [Matching.addTwoPairs_apply]
      have hzp : z ≠ c.pariah := fun h ↦ hz (h ▸ c.pariah_mem)
      have hzx : z ≠ x := fun h ↦ hz (h ▸ hxU)
      have hzy : z ≠ y := fun h ↦ hz (h ▸ hyU)
      have hzv : z ≠ v := fun h ↦ hz (h ▸ hvU)
      simp only [hzp, hzx, hzy, hzv, ↓reduceIte]
      exact hfixW z (fun h ↦ hz (c.mem_U'_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))).2)
    let μ := Matching.disjointComp c.U c.μ₁ μ_U (fun z hz ↦ c.fix_U hz) hfix_U
    refine c.hno_stable μ ⟨isAcceptable_top _, fun i j hblk ↦ ?_⟩
    have hR_dead : ∀ z ∈ c.R, ∀ q, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ z q := by
      intro z hzR q
      apply c.p.not_isKBlockingPair_of_le μ _ q
      rw [Matching.disjointComp_apply_not_mem _ _ _ _ _ (Finset.disjoint_left.mp c.disj_RU hzR)]
      exact c.hμ₁_good z (c.mem_R_iff.mp hzR)
    have hrk_non_x : ∀ z ∈ c.U.erase x, c.p.partnerRank z (μ.val z) ≤ 2 * m - 2 := by
      intro z hz_er
      have hzU : z ∈ c.U := Finset.mem_of_mem_erase hz_er
      have hzx : z ≠ x := Finset.ne_of_mem_erase hz_er
      rw [Matching.disjointComp_apply_mem _ _ _ _ _ hzU]
      dsimp [μ_U]; rw [Matching.addTwoPairs_apply]
      by_cases hzp : z = c.pariah
      · subst hzp; simp; exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hxp hx_nw
      · by_cases hzy : z = y
        · subst hzy; simp [hyp, hyx]
          exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hvy (by rw [c.w_eq_pariah hyU']; exact hvp)
        · by_cases hzv : z = v
          · subst hzv; simp [hvp, hvx, hvy]
            exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hvy.symm (by rw [c.w_eq_pariah hvU']; exact hyp)
          · simp only [hzp, hzx, hzy, hzv, ↓reduceIte]
            have hzW : z ∈ W := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzy,
              Finset.mem_erase.mpr ⟨hzx, c.mem_U'_iff.mpr ⟨hzp, hzU⟩⟩⟩⟩
            obtain ⟨hm_z, hne⟩ := hmemW z hzW
            have hm_ne_p : μ_W.val z ≠ c.pariah :=
              (c.mem_U'_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm_z)))).1
            exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hne
              (by rw [c.w_eq_pariah (c.mem_U'_iff.mpr ⟨hzp, hzU⟩)]; exact hm_ne_p)
    have not_x_blk : ∀ q ∈ c.U, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ x q := by
      intro q hqU ⟨hadj, hne_mu, hgx, hgq⟩
      have hxq : x ≠ q := (SimpleGraph.top_adj _ _).1 hadj
      have hqp : q ≠ c.pariah := fun h ↦ by
        subst h; apply hne_mu
        rw [Matching.disjointComp_apply_mem _ _ _ _ _ hxU]
        dsimp [μ_U]; rw [Matching.addTwoPairs_apply]; simp [hxp]
      have hbq := hrk_non_x q (Finset.mem_erase.mpr ⟨hxq.symm, hqU⟩)
      have hbx : c.p.partnerRank x (μ.val x) ≤ 2 * m - 1 := by
        have hne_xx : μ.val x ≠ x := by
          rw [Matching.disjointComp_apply_mem _ _ _ _ _ hxU]
          dsimp [μ_U]; rw [Matching.addTwoPairs_apply]; simp [hxp, hxp.symm]
        exact c.partnerRank_le_two_m_sub_one_of_ne hne_xx
      have hq_le : c.p.partnerRank q x ≤ m - 1 := by omega
      have hx_ge : m ≤ c.p.partnerRank x q := (c.indep_U hxU hqU hxq).resolve_right (by omega)
      have hq_eq_y : q = y := ((c.eq_med_iff x q).mpr (by omega))
      subst hq_eq_y
      have hval_y : μ.val y = v := by
        rw [Matching.disjointComp_apply_mem _ _ _ _ _ hyU]
        dsimp [μ_U]; rw [Matching.addTwoPairs_apply]; simp [hyp, hyx]
      rw [hval_y] at hgq
      exact hlt_gain hgq
    rcases c.mem_R_or_U i with hiR | hiU
    · exact hR_dead i hiR j hblk
    · rcases c.mem_R_or_U j with hjR | hjU
      · exact hR_dead j hjR i hblk.symm
      · by_cases hix : i = x
        · subst hix; exact not_x_blk j hjU hblk
        · by_cases hjx : j = x
          · subst hjx; exact not_x_blk i hiU hblk.symm
          · rcases hblk with ⟨hadj, _, hgi, hgj⟩
            have hbi := hrk_non_x i (Finset.mem_erase.mpr ⟨hix, hiU⟩)
            have hbj := hrk_non_x j (Finset.mem_erase.mpr ⟨hjx, hjU⟩)
            rcases c.indep_U hiU hjU ((SimpleGraph.top_adj _ _).1 hadj) with hge | hge <;> omega
  -- Pick one `v₀ ∈ (U'.erase x).erase y` (card = 2*r - 3 ≥ 1) to conclude `rank y x ≤ m - 1`.
  have hcard_rem : ((c.U'.erase x).erase y).card = 2 * r - 3 := by
    rw [Finset.card_erase_of_mem hmed_mem, Finset.card_erase_of_mem hxU']
    unfold U'; rw [Finset.card_erase_of_mem c.pariah_mem]; omega
  obtain ⟨v₀, hv₀_er2⟩ := Finset.card_pos.mp (show 0 < ((c.U'.erase x).erase y).card by omega)
  have hgain₀ := hgain_all v₀ hv₀_er2
  have hv₀U' : v₀ ∈ c.U' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₀_er2)
  have hv₀_ne_y : v₀ ≠ y := Finset.ne_of_mem_erase hv₀_er2
  have hv₀_ne_p : v₀ ≠ c.pariah := (c.mem_U'_iff.mp hv₀U').1
  have hyU' : y ∈ c.U' := Finset.mem_of_mem_erase hmed_mem
  have hrk_yv₀ := c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hv₀_ne_y (by rw [c.w_eq_pariah hyU']; exact hv₀_ne_p)
  exact ⟨hmed_mem, by omega, hgain_all⟩

/-- `c.med` is injective on `U'.erase (c.w c.pariah)`. -/
lemma med_injOn_erase_w_pariah :
    Set.InjOn c.med ↑(c.U'.erase (c.w c.pariah)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rcases Finset.mem_erase.mp (Finset.mem_coe.mp hx₁) with ⟨hx₁_nw, hx₁U'⟩
  rcases Finset.mem_erase.mp (Finset.mem_coe.mp hx₂) with ⟨hx₂_nw, hx₂U'⟩
  by_contra hne
  obtain ⟨hm₁, _, hall₁⟩ := c.med_props_of_ne_w_pariah hx₁U' hx₁_nw
  obtain ⟨hm₂, hle₂, _⟩ := c.med_props_of_ne_w_pariah hx₂U' hx₂_nw
  have hx₂_ne_med₁ : x₂ ≠ c.med x₁ := by
    rw [heq]; exact (Finset.ne_of_mem_erase hm₂).symm
  have hx₂_in : x₂ ∈ (c.U'.erase x₁).erase (c.med x₁) :=
    Finset.mem_erase.mpr ⟨hx₂_ne_med₁, Finset.mem_erase.mpr ⟨Ne.symm hne, hx₂U'⟩⟩
  have hge := hall₁ x₂ hx₂_in
  rw [heq] at hge
  have := c.p.partnerRank_pos (c.med x₂) x₁
  omega

private lemma sdiff_ne_w_pariah {r : ℕ} (hr : c.U.card = 2 * r)
    (hqU' : c.w c.pariah ∈ c.U') {u₀ : Fin n}
    (hu₀_eq : c.U' \ ((c.U'.erase (c.w c.pariah)).image c.med) = {u₀}) :
    u₀ ≠ c.w c.pariah := by
  have hm4 := c.hm
  have hr2 : 2 ≤ r := by have := c.four_le_card_U; omega
  set q := c.w c.pariah
  let X := c.U'.erase q
  have hcardX : X.card = 2 * (r - 1) := by
    dsimp [X]; rw [Finset.card_erase_of_mem hqU']
    unfold U'; rw [Finset.card_erase_of_mem c.pariah_mem]; omega
  let Y := X.image c.med
  intro heq_q
  obtain ⟨μ_X, hfixX, hmemX⟩ := exists_fixedPointFree_on_even (r - 1) X hcardX
  have hqU : q ∈ c.U := (c.mem_U'_iff.mp hqU').2
  have hqp : q ≠ c.pariah := (c.mem_U'_iff.mp hqU').1
  have hp_notX : c.pariah ∉ X := fun h ↦ c.pariah_not_mem_U' (Finset.mem_of_mem_erase h)
  have hq_notX : q ∉ X := Finset.notMem_erase q _
  let μ_U := μ_X.pairSingles hqp.symm (hfixX c.pariah hp_notX) (hfixX q hq_notX)
  have hfix_U : ∀ z ∉ c.U, μ_U.val z = z := by
    intro z hz
    have hzp : z ≠ c.pariah := fun h ↦ hz (h ▸ c.pariah_mem)
    have hzq : z ≠ q := fun h ↦ hz (h ▸ hqU)
    rw [Matching.pairSingles_of_ne μ_X hqp.symm (hfixX c.pariah hp_notX) (hfixX q hq_notX) hzp hzq]
    exact hfixX z (fun h ↦ hz (c.mem_U'_iff.mp (Finset.mem_of_mem_erase h)).2)
  let μ := Matching.disjointComp c.U c.μ₁ μ_U (fun z hz ↦ c.fix_U hz) hfix_U
  refine c.hno_stable μ ⟨isAcceptable_top _, fun i j hblk ↦ ?_⟩
  have hR_dead : ∀ z ∈ c.R, ∀ s, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ z s := by
    intro z hzR s
    apply c.p.not_isKBlockingPair_of_le μ _ s
    rw [Matching.disjointComp_apply_not_mem _ _ _ _ _ (Finset.disjoint_left.mp c.disj_RU hzR)]
    exact c.hμ₁_good z (c.mem_R_iff.mp hzR)
  have hrk_X : ∀ z ∈ X, c.p.partnerRank z (μ.val z) ≤ 2 * m - 2 ∧ m ≤ c.p.partnerRank z q := by
    intro z hzX
    have hzU' : z ∈ c.U' := Finset.mem_of_mem_erase hzX
    have hzU : z ∈ c.U := (c.mem_U'_iff.mp hzU').2
    have hzp : z ≠ c.pariah := (c.mem_U'_iff.mp hzU').1
    have hzq : z ≠ q := Finset.ne_of_mem_erase hzX
    have hzY : z ∈ Y := by
      by_contra hnzY
      have hmem_sd : z ∈ c.U' \ Y := Finset.mem_sdiff.mpr ⟨hzU', hnzY⟩
      rw [hu₀_eq, Finset.mem_singleton] at hmem_sd
      exact hzq (hmem_sd.trans heq_q)
    obtain ⟨x, hxX, hx_med⟩ := Finset.mem_image.mp hzY
    obtain ⟨_, _, hall_x⟩ := c.med_props_of_ne_w_pariah (Finset.mem_of_mem_erase hxX) (Finset.ne_of_mem_erase hxX)
    have hq_in : q ∈ (c.U'.erase x).erase (c.med x) :=
      Finset.mem_erase.mpr ⟨hx_med ▸ hzq.symm, Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hxX).symm, hqU'⟩⟩
    have hge_q : m ≤ c.p.partnerRank z q := by
      have hg := hall_x q hq_in
      have hp_pos := c.p.partnerRank_pos (c.med x) x
      rw [hx_med] at hg hp_pos; omega
    rw [Matching.disjointComp_apply_mem _ _ _ _ _ hzU,
      Matching.pairSingles_of_ne μ_X hqp.symm (hfixX c.pariah hp_notX) (hfixX q hq_notX) hzp hzq]
    obtain ⟨hm_z, hne⟩ := hmemX z hzX
    have hm_ne_p : μ_X.val z ≠ c.pariah := (c.mem_U'_iff.mp (Finset.mem_of_mem_erase hm_z)).1
    exact ⟨c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hne (by rw [c.w_eq_pariah hzU']; exact hm_ne_p), hge_q⟩
  have not_pq_blk : ∀ a b : Fin n, (a = c.pariah ∨ a = q) → b ∈ c.U →
      ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ a b := by
    intro a b ha hbU ⟨hadj, hne_mu, _, hgb⟩
    have hab : a ≠ b := (SimpleGraph.top_adj _ _).1 hadj
    by_cases hbp : b = c.pariah
    · subst hbp
      rcases ha with rfl | rfl
      · exact hab rfl
      · apply hne_mu
        rw [Matching.disjointComp_apply_mem _ _ _ _ _ hqU]; simp [μ_U]
    · by_cases hbq : b = q
      · subst hbq
        rcases ha with rfl | rfl
        · apply hne_mu
          rw [Matching.disjointComp_apply_mem _ _ _ _ _ c.pariah_mem]; simp [μ_U]
        · exact hab rfl
      · have hbX : b ∈ X := Finset.mem_erase.mpr ⟨hbq, c.mem_U'_iff.mpr ⟨hbp, hbU⟩⟩
        obtain ⟨hrk_b, hge_bq⟩ := hrk_X b hbX
        rcases ha with rfl | rfl
        · have := c.partnerRank_pariah_of_mem_U' (Finset.mem_of_mem_erase hbX); omega
        · omega
  rcases c.mem_R_or_U i with hiR | hiU
  · exact hR_dead i hiR j hblk
  · rcases c.mem_R_or_U j with hjR | hjU
    · exact hR_dead j hjR i hblk.symm
    · by_cases hipq : i = c.pariah ∨ i = q
      · exact not_pq_blk i j hipq hjU hblk
      · by_cases hjpq : j = c.pariah ∨ j = q
        · exact not_pq_blk j i hjpq hiU hblk.symm
        · push Not at hipq hjpq
          have hiX : i ∈ X := Finset.mem_erase.mpr ⟨hipq.2, c.mem_U'_iff.mpr ⟨hipq.1, hiU⟩⟩
          have hjX : j ∈ X := Finset.mem_erase.mpr ⟨hjpq.2, c.mem_U'_iff.mpr ⟨hjpq.1, hjU⟩⟩
          rcases hblk with ⟨hadj, _, hgi, hgj⟩
          have hbi := (hrk_X i hiX).1
          have hbj := (hrk_X j hjX).1
          rcases c.indep_U hiU hjU ((SimpleGraph.top_adj _ _).1 hadj) with hge | hge <;> omega

set_option maxHeartbeats 600000 in
private lemma sdiff_props_of_w_pariah_mem {r : ℕ} (hr : c.U.card = 2 * r)
    (hqU' : c.w c.pariah ∈ c.U') {u₀ : Fin n} (hu₀U' : u₀ ∈ c.U') (hu₀_ne_q : u₀ ≠ c.w c.pariah)
    (hmem_Y_of_ne_u₀ : ∀ z ∈ c.U', z ≠ u₀ → z ∈ (c.U'.erase (c.w c.pariah)).image c.med) :
    c.p.partnerRank u₀ (c.w c.pariah) ≤ m - 1 ∧
    ∀ v ∈ (c.U'.erase (c.w c.pariah)).erase u₀,
      c.p.partnerRank u₀ (c.w c.pariah) + (m - 1) ≤ c.p.partnerRank u₀ v := by
  have hm4 := c.hm
  have hr2 : 2 ≤ r := by have := c.four_le_card_U; omega
  set q := c.w c.pariah
  let X := c.U'.erase q
  have hcardX : X.card = 2 * (r - 1) := by
    dsimp [X]; rw [Finset.card_erase_of_mem hqU']
    unfold U'; rw [Finset.card_erase_of_mem c.pariah_mem]; omega
  let Y := X.image c.med
  have hu₀X : u₀ ∈ X := Finset.mem_erase.mpr ⟨hu₀_ne_q, hu₀U'⟩
  have hall_v : ∀ v ∈ X.erase u₀, c.p.partnerRank u₀ q + (m - 1) ≤ c.p.partnerRank u₀ v := by
    intro v hv_er
    by_contra hlt_v
    let W := (X.erase u₀).erase v
    have hcardW : W.card = 2 * (r - 2) := by
      dsimp [W]
      rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem hu₀X, hcardX]; omega
    obtain ⟨μ_W, hfixW, hmemW⟩ := exists_fixedPointFree_on_even (r - 2) W hcardW
    have hqU : q ∈ c.U := (c.mem_U'_iff.mp hqU').2
    have hqp : q ≠ c.pariah := (c.mem_U'_iff.mp hqU').1
    have hu₀U : u₀ ∈ c.U := (c.mem_U'_iff.mp hu₀U').2
    have hu₀p : u₀ ≠ c.pariah := (c.mem_U'_iff.mp hu₀U').1
    have hvX : v ∈ X := Finset.mem_of_mem_erase hv_er
    have hvU' : v ∈ c.U' := Finset.mem_of_mem_erase hvX
    have hvU : v ∈ c.U := (c.mem_U'_iff.mp hvU').2
    have hvp : v ≠ c.pariah := (c.mem_U'_iff.mp hvU').1
    have hvq : v ≠ q := Finset.ne_of_mem_erase hvX
    have hvu₀ : v ≠ u₀ := Finset.ne_of_mem_erase hv_er
    have hfix4 : ∀ z, (z = c.pariah ∨ z = q ∨ z = u₀ ∨ z = v) → μ_W.val z = z := by
      intro z hz
      rcases hz with hz | hz | hz | hz <;> rw [hz]
      · exact hfixW _ (fun h ↦ c.pariah_not_mem_U' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))
      · exact hfixW _ (fun h ↦ Finset.notMem_erase q _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
      · exact hfixW _ (fun h ↦ Finset.notMem_erase u₀ _ (Finset.mem_of_mem_erase h))
      · exact hfixW _ (Finset.notMem_erase v _)
    let μ_U := Matching.addTwoPairs c.pariah q u₀ v μ_W hqp.symm hvu₀.symm
      hu₀p.symm hvp.symm hu₀_ne_q.symm hvq.symm hfix4
    have hfix_U : ∀ z ∉ c.U, μ_U.val z = z := by
      intro z hz
      dsimp [μ_U]; rw [Matching.addTwoPairs_apply]
      simp only [show z ≠ c.pariah from fun h ↦ hz (h ▸ c.pariah_mem),
        show z ≠ q from fun h ↦ hz (h ▸ hqU),
        show z ≠ u₀ from fun h ↦ hz (h ▸ hu₀U),
        show z ≠ v from fun h ↦ hz (h ▸ hvU), ↓reduceIte]
      exact hfixW z (fun h ↦ hz (c.mem_U'_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))).2)
    let μ := Matching.disjointComp c.U c.μ₁ μ_U (fun z hz ↦ c.fix_U hz) hfix_U
    refine c.hno_stable μ ⟨isAcceptable_top _, fun i j hblk ↦ ?_⟩
    have hR_dead : ∀ z ∈ c.R, ∀ s, ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ z s := by
      intro z hzR s
      apply c.p.not_isKBlockingPair_of_le μ _ s
      rw [Matching.disjointComp_apply_not_mem _ _ _ _ _ (Finset.disjoint_left.mp c.disj_RU hzR)]
      exact c.hμ₁_good z (c.mem_R_iff.mp hzR)
    have hrk_X : ∀ z ∈ X, c.p.partnerRank z (μ.val z) ≤ 2 * m - 2 := by
      intro z hzX
      have hzU' : z ∈ c.U' := Finset.mem_of_mem_erase hzX
      have hzU : z ∈ c.U := (c.mem_U'_iff.mp hzU').2
      have hzp : z ≠ c.pariah := (c.mem_U'_iff.mp hzU').1
      have hzq : z ≠ q := Finset.ne_of_mem_erase hzX
      rw [Matching.disjointComp_apply_mem _ _ _ _ _ hzU]
      dsimp [μ_U]; rw [Matching.addTwoPairs_apply]
      by_cases hzu₀ : z = u₀
      · subst hzu₀; simp only [hzp, hzq, ↓reduceIte]
        exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hvu₀ (by rw [c.w_eq_pariah hu₀U']; exact hvp)
      · by_cases hzv : z = v
        · subst hzv; simp only [hzp, hzq, hzu₀, ↓reduceIte]
          exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hvu₀.symm (by rw [c.w_eq_pariah hvU']; exact hu₀p)
        · simp only [hzp, hzq, hzu₀, hzv, ↓reduceIte]
          have hzW : z ∈ W := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu₀, hzX⟩⟩
          obtain ⟨hm_z, hne⟩ := hmemW z hzW
          have hm_ne_p : μ_W.val z ≠ c.pariah :=
            (c.mem_U'_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm_z)))).1
          exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hne (by rw [c.w_eq_pariah hzU']; exact hm_ne_p)
    have not_pq_blk : ∀ a b : Fin n, (a = c.pariah ∨ a = q) → b ∈ c.U →
        ¬ IsKBlockingPair ⊤ c.p.partnerRank (m - 1) μ a b := by
      intro a b ha hbU ⟨hadj, hne_mu, _, hgb⟩
      have hab : a ≠ b := (SimpleGraph.top_adj _ _).1 hadj
      by_cases hbp : b = c.pariah
      · subst hbp
        rcases ha with rfl | rfl
        · exact hab rfl
        · apply hne_mu
          rw [Matching.disjointComp_apply_mem _ _ _ _ _ hqU]
          dsimp [μ_U]; rw [Matching.addTwoPairs_apply]; simp [hqp]
      · by_cases hbq : b = q
        · subst hbq
          rcases ha with rfl | rfl
          · apply hne_mu
            rw [Matching.disjointComp_apply_mem _ _ _ _ _ c.pariah_mem]
            dsimp [μ_U]; rw [Matching.addTwoPairs_apply]; simp
          · exact hab rfl
        · have hbU' : b ∈ c.U' := c.mem_U'_iff.mpr ⟨hbp, hbU⟩
          have hbX : b ∈ X := Finset.mem_erase.mpr ⟨hbq, hbU'⟩
          have hrkb := hrk_X b hbX
          rcases ha with rfl | rfl
          · have := c.partnerRank_pariah_of_mem_U' hbU'; omega
          · by_cases hbu₀ : b = u₀
            · subst hbu₀
              have hval_u₀ : μ.val b = v := by
                rw [Matching.disjointComp_apply_mem _ _ _ _ _ hbU]
                dsimp [μ_U]; rw [Matching.addTwoPairs_apply]; simp only [hu₀p, hbq, ↓reduceIte]
              rw [hval_u₀] at hgb
              exact hlt_v hgb
            · have hbY : b ∈ Y := hmem_Y_of_ne_u₀ b hbU' hbu₀
              obtain ⟨x, hxX, hx_med⟩ := Finset.mem_image.mp hbY
              obtain ⟨_, _, hall_x⟩ := c.med_props_of_ne_w_pariah (Finset.mem_of_mem_erase hxX) (Finset.ne_of_mem_erase hxX)
              have hq_in : q ∈ (c.U'.erase x).erase (c.med x) :=
                Finset.mem_erase.mpr ⟨hx_med ▸ Ne.symm hbq, Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hxX).symm, hqU'⟩⟩
              have hge := hall_x q hq_in
              have hp_pos := c.p.partnerRank_pos (c.med x) x
              rw [hx_med] at hge hp_pos; omega
    rcases c.mem_R_or_U i with hiR | hiU
    · exact hR_dead i hiR j hblk
    · rcases c.mem_R_or_U j with hjR | hjU
      · exact hR_dead j hjR i hblk.symm
      · by_cases hipq : i = c.pariah ∨ i = q
        · exact not_pq_blk i j hipq hjU hblk
        · by_cases hjpq : j = c.pariah ∨ j = q
          · exact not_pq_blk j i hjpq hiU hblk.symm
          · push Not at hipq hjpq
            have hiX : i ∈ X := Finset.mem_erase.mpr ⟨hipq.2, c.mem_U'_iff.mpr ⟨hipq.1, hiU⟩⟩
            have hjX : j ∈ X := Finset.mem_erase.mpr ⟨hjpq.2, c.mem_U'_iff.mpr ⟨hjpq.1, hjU⟩⟩
            rcases hblk with ⟨hadj, _, hgi, hgj⟩
            have hbi := hrk_X i hiX
            have hbj := hrk_X j hjX
            rcases c.indep_U hiU hjU ((SimpleGraph.top_adj _ _).1 hadj) with hge | hge <;> omega
  have hcard_Xu₀ : (X.erase u₀).card = 2 * r - 3 := by
    rw [Finset.card_erase_of_mem hu₀X, hcardX]; omega
  obtain ⟨v₀, hv₀_er⟩ := Finset.card_pos.mp (show 0 < (X.erase u₀).card by omega)
  have hgain₀ := hall_v v₀ hv₀_er
  have hv₀U' : v₀ ∈ c.U' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₀_er)
  have hv₀_ne_u₀ : v₀ ≠ u₀ := Finset.ne_of_mem_erase hv₀_er
  have hrk_u₀v₀ := c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hv₀_ne_u₀
    (by rw [c.w_eq_pariah hu₀U']; exact (c.mem_U'_iff.mp hv₀U').1)
  exact ⟨by omega, hall_v⟩

/-- **Unique Top-`(m - 1)` Bijection Theorem on `U'`**:
Every `u ∈ U'` has a unique `v ∈ U'` with `c.p.partnerRank u v ≤ m - 1` (and ranks all other
elements of `U'` at `≥ m`). -/
theorem unique_top_in_U' :
    (∀ u ∈ c.U', ∃ v ∈ c.U', v ≠ u ∧ c.p.partnerRank u v ≤ m - 1 ∧
      ∀ v' ∈ c.U', v' ≠ v → m ≤ c.p.partnerRank u v') ∧
    (∀ v ∈ c.U', ∃ u ∈ c.U', v ≠ u ∧ c.p.partnerRank u v ≤ m - 1) := by
  have hm4 := c.hm
  obtain ⟨r, hr⟩ := c.even_U
  have hr2 : 2 ≤ r := by have := c.four_le_card_U; omega
  by_cases hqU' : c.w c.pariah ∈ c.U'
  · let X := c.U'.erase (c.w c.pariah)
    have hcardX : X.card = 2 * (r - 1) := by
      dsimp [X]; rw [Finset.card_erase_of_mem hqU']
      unfold U'; rw [Finset.card_erase_of_mem c.pariah_mem]; omega
    let Y := X.image c.med
    have hY_sub : Y ⊆ c.U' := by
      intro y hy
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_of_mem_erase (c.med_props_of_ne_w_pariah (Finset.mem_of_mem_erase hxX) (Finset.ne_of_mem_erase hxX)).1
    have hcardY : Y.card = 2 * (r - 1) := by
      rw [Finset.card_image_of_injOn c.med_injOn_erase_w_pariah, hcardX]
    have hcard_sdiff : (c.U' \ Y).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hY_sub, hcardY]
      unfold U'; rw [Finset.card_erase_of_mem c.pariah_mem]; omega
    obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hu₀_mem : u₀ ∈ c.U' \ Y := hu₀_eq ▸ Finset.mem_singleton_self u₀
    rcases Finset.mem_sdiff.mp hu₀_mem with ⟨hu₀U', _⟩
    have hu₀_ne_q : u₀ ≠ c.w c.pariah := c.sdiff_ne_w_pariah hr hqU' hu₀_eq
    have hmem_Y_of_ne_u₀ : ∀ z ∈ c.U', z ≠ u₀ → z ∈ Y := by
      intro z hzU' hzu₀
      by_contra hnzY
      have hsd : z ∈ c.U' \ Y := Finset.mem_sdiff.mpr ⟨hzU', hnzY⟩
      rw [hu₀_eq, Finset.mem_singleton] at hsd
      exact hzu₀ hsd
    have hu₀_props := c.sdiff_props_of_w_pariah_mem hr hqU' hu₀U' hu₀_ne_q hmem_Y_of_ne_u₀
    refine ⟨?_, ?_⟩
    · intro u huU'
      by_cases hu_u₀ : u = u₀
      · subst hu_u₀
        refine ⟨c.w c.pariah, hqU', hu₀_ne_q.symm, hu₀_props.1, fun v' hv' hne_q ↦ ?_⟩
        by_cases hv'_u : v' = u
        · subst hv'_u; rw [c.p.partnerRank_self, c.hn]; omega
        · have hv'X : v' ∈ X.erase u := Finset.mem_erase.mpr ⟨hv'_u, Finset.mem_erase.mpr ⟨hne_q, hv'⟩⟩
          have hg := hu₀_props.2 v' hv'X
          have := c.p.partnerRank_pos u (c.w c.pariah)
          omega
      · obtain ⟨x, hxX, hx_eq⟩ := Finset.mem_image.mp (hmem_Y_of_ne_u₀ u huU' hu_u₀)
        obtain ⟨hm_x, hle_x, hall_x⟩ := c.med_props_of_ne_w_pariah (Finset.mem_of_mem_erase hxX) (Finset.ne_of_mem_erase hxX)
        rw [hx_eq] at hm_x hle_x hall_x
        refine ⟨x, Finset.mem_of_mem_erase hxX, (Finset.ne_of_mem_erase hm_x).symm, hle_x, fun v' hv' hne_x ↦ ?_⟩
        by_cases hv'_u : v' = u
        · subst hv'_u; rw [c.p.partnerRank_self, c.hn]; omega
        · have hv'_in : v' ∈ (c.U'.erase x).erase u :=
            Finset.mem_erase.mpr ⟨hv'_u, Finset.mem_erase.mpr ⟨hne_x, hv'⟩⟩
          have hg := hall_x v' hv'_in
          have := c.p.partnerRank_pos u x
          omega
    · intro v hvU'
      by_cases hvq : v = c.w c.pariah
      · subst hvq
        exact ⟨u₀, hu₀U', hu₀_ne_q.symm, hu₀_props.1⟩
      · obtain ⟨hm_v, hle_v, _⟩ := c.med_props_of_ne_w_pariah hvU' hvq
        exact ⟨c.med v, Finset.mem_of_mem_erase hm_v, (Finset.ne_of_mem_erase hm_v).symm, hle_v⟩
  · have hX_eq : c.U'.erase (c.w c.pariah) = c.U' := Finset.erase_eq_of_notMem hqU'
    have hinj : Set.InjOn c.med ↑c.U' := hX_eq ▸ c.med_injOn_erase_w_pariah
    let Y := c.U'.image c.med
    have hY_sub : Y ⊆ c.U' := by
      intro y hy
      obtain ⟨x, hxU', rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_of_mem_erase (c.med_props_of_ne_w_pariah hxU' (fun h ↦ hqU' (h ▸ hxU'))).1
    have hY_eq : Y = c.U' :=
      Finset.eq_of_subset_of_card_le hY_sub (by rw [Finset.card_image_of_injOn hinj])
    refine ⟨?_, ?_⟩
    · intro u huU'
      obtain ⟨x, hxU', hx_eq⟩ := Finset.mem_image.mp (hY_eq.symm ▸ huU')
      obtain ⟨hm_x, hle_x, hall_x⟩ := c.med_props_of_ne_w_pariah hxU' (fun h ↦ hqU' (h ▸ hxU'))
      rw [hx_eq] at hm_x hle_x hall_x
      refine ⟨x, hxU', (Finset.ne_of_mem_erase hm_x).symm, hle_x, fun v' hv' hne_x ↦ ?_⟩
      by_cases hv'_u : v' = u
      · subst hv'_u; rw [c.p.partnerRank_self, c.hn]; omega
      · have hv'_in : v' ∈ (c.U'.erase x).erase u :=
          Finset.mem_erase.mpr ⟨hv'_u, Finset.mem_erase.mpr ⟨hne_x, hv'⟩⟩
        have hg := hall_x v' hv'_in
        have := c.p.partnerRank_pos u x
        omega
    · intro v hvU'
      obtain ⟨hm_v, hle_v, _⟩ := c.med_props_of_ne_w_pariah hvU' (fun h ↦ hqU' (h ▸ hvU'))
      exact ⟨c.med v, Finset.mem_of_mem_erase hm_v, (Finset.ne_of_mem_erase hm_v).symm, hle_v⟩

/-- Unique top-`(m - 1)` predecessor `g u ∈ U'` of `u ∈ U'` (or `u` outside `U'`). -/
noncomputable def g (u : Fin n) : Fin n :=
  if hu : u ∈ c.U' then (c.unique_top_in_U'.1 u hu).choose else u

lemma g_spec {u : Fin n} (hu : u ∈ c.U') :
    c.g u ∈ c.U' ∧ c.g u ≠ u ∧ c.p.partnerRank u (c.g u) ≤ m - 1 ∧
    (∀ v' ∈ c.U', v' ≠ c.g u → m ≤ c.p.partnerRank u v') := by
  unfold g
  simp only [hu, ↓reduceDIte]
  exact (c.unique_top_in_U'.1 u hu).choose_spec

attribute [irreducible] g

lemma g_eq_iff {u v : Fin n} (hu : u ∈ c.U') (hv : v ∈ c.U') :
    v = c.g u ↔ c.p.partnerRank u v ≤ m - 1 := by
  have hm4 := c.hm
  obtain ⟨_, _, hle, hall⟩ := c.g_spec hu
  constructor
  · rintro rfl; exact hle
  · intro h
    by_contra hne
    have := hall v hv hne
    omega

lemma g_g_ne_self {u : Fin n} (hu : u ∈ c.U') : c.g (c.g u) ≠ u := by
  have hm4 := c.hm
  obtain ⟨hgu, hne, hle1, _⟩ := c.g_spec hu
  obtain ⟨_, _, hle2, _⟩ := c.g_spec hgu
  intro heq
  rw [heq] at hle2
  rcases c.indep_U (c.mem_U'_iff.mp hu).2 (c.mem_U'_iff.mp hgu).2 hne.symm with hge | hge <;> omega

lemma g_injOn_U' : Set.InjOn c.g ↑c.U' := by
  -- `g` has a right-inverse on `U'` by `unique_top_in_U'.2` (`∀ v ∈ U', ∃ u ∈ U', g u = v`),
  -- hence `U'.image g = U'`, so `card (U'.image g) = U'.card`, making `g` injective on `U'`!
  have hsurj : c.U' ⊆ c.U'.image c.g := by
    intro v hvU'
    obtain ⟨u, huU', _, hle⟩ := c.unique_top_in_U'.2 v hvU'
    exact Finset.mem_image.mpr ⟨u, huU', ((c.g_eq_iff huU' hvU').mpr hle).symm⟩
  have hsub : c.U'.image c.g ⊆ c.U' := by
    intro v hv
    obtain ⟨u, huU', rfl⟩ := Finset.mem_image.mp hv
    exact (c.g_spec huU').1
  have hcard_eq : (c.U'.image c.g).card = c.U'.card :=
    le_antisymm (Finset.card_le_card hsub) (Finset.card_le_card hsurj)
  exact Finset.injOn_of_card_image_eq hcard_eq

lemma exists_g_eq {v : Fin n} (hv : v ∈ c.U') : ∃ u ∈ c.U', c.g u = v := by
  obtain ⟨u, huU', _, hle⟩ := c.unique_top_in_U'.2 v hv
  exact ⟨u, huU', ((c.g_eq_iff huU' hv).mpr hle).symm⟩

/-- **Slot Bound (`U.card ≤ m + 2`)**: Since any `u ∈ U'` ranks all `U.card - 3` elements of
`(U'.erase u).erase (g u)` in `{m, ..., 2*m - 2}` (which has `m - 1` slots), `U.card ≤ m + 2`. -/
theorem card_U_le_m_add_two : c.U.card ≤ m + 2 := by
  have hm4 := c.hm
  obtain ⟨u, huU'⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) c.three_le_card_U')
  obtain ⟨hgu, hne_gu, _, hall⟩ := c.g_spec huU'
  let Mid := (c.U'.erase u).erase (c.g u)
  have hcard_Mid : Mid.card = c.U.card - 3 := by
    dsimp [Mid]
    have hgu_er : c.g u ∈ c.U'.erase u := Finset.mem_erase.mpr ⟨hne_gu, hgu⟩
    rw [Finset.card_erase_of_mem hgu_er, Finset.card_erase_of_mem huU']
    unfold U'
    rw [Finset.card_erase_of_mem c.pariah_mem]
    have := c.four_le_card_U; omega
  let Slots := (Finset.univ : Finset (Fin n)).filter
    (fun v ↦ m ≤ c.p.partnerRank u v ∧ c.p.partnerRank u v ≤ 2 * m - 2)
  have hMid_sub : Mid ⊆ Slots := by
    intro v hv
    have hv_ne_gu : v ≠ c.g u := Finset.ne_of_mem_erase hv
    have hv_ne_u : v ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
    have hvU' : v ∈ c.U' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall v hvU' hv_ne_gu, ?_⟩
    exact c.partnerRank_le_two_m_sub_two_of_ne_of_ne_w hv_ne_u
      (by rw [c.w_eq_pariah huU']; exact (c.mem_U'_iff.mp hvU').1)
  -- `Slots ⊆ {v | partnerRank u v ≤ 2*m - 2} \ {v | partnerRank u v ≤ m - 1}` of card `(2m - 2) - (m - 1) = m - 1`!
  let Top2m2 := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c.p.partnerRank u v ≤ 2 * m - 2)
  let TopK := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c.p.partnerRank u v ≤ m - 1)
  have hTopK_sub : TopK ⊆ Top2m2 := by
    intro v hv
    simp only [TopK, Top2m2, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega
  have hSlots_eq : Slots = Top2m2 \ TopK := by
    ext v; simp only [Slots, Top2m2, TopK, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard_Slots : Slots.card = m - 1 := by
    rw [hSlots_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hTopK_sub,
      c.p.card_partnerRank_le u (by have := c.hn; omega),
      c.p.card_partnerRank_le u (by have := c.hn; omega)]
    omega
  have hle := Finset.card_le_card hMid_sub
  have := c.four_le_card_U
  omega

/-- **Exact Red Target Cardinality**: Every `u ∈ U'` satisfies `(c.A u).card = m - 2`. -/
theorem card_A_eq_m_sub_two {u : Fin n} (hu : u ∈ c.U') : (c.A u).card = m - 2 := by
  have hm4 := c.hm
  obtain ⟨hgu, hne_gu, hle_gu, hall⟩ := c.g_spec hu
  let TopK := (Finset.univ : Finset (Fin n)).filter (fun v ↦ c.p.partnerRank u v ≤ m - 1)
  have hcard_TopK : TopK.card = m - 1 := c.p.card_partnerRank_le u (by have := c.hn; omega)
  have hTopK_eq : TopK = insert (c.g u) (c.A u) := by
    ext v
    simp only [TopK, A, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hle
      rcases c.mem_R_or_U v with hvR | hvU
      · exact Or.inr ⟨hvR, hle⟩
      · by_cases hvp : v = c.pariah
        · subst hvp; have := c.partnerRank_pariah_of_mem_U' hu; omega
        · exact Or.inl ((c.g_eq_iff hu (c.mem_U'_iff.mpr ⟨hvp, hvU⟩)).mpr hle)
    · rintro (rfl | ⟨_, hle⟩)
      · exact hle_gu
      · exact hle
  have hgu_not_A : c.g u ∉ c.A u := fun h ↦
    c.ne_of_U_R (c.mem_U'_iff.mp hgu).2 (Finset.mem_filter.mp h).1 rfl
  rw [hTopK_eq, Finset.card_insert_of_notMem hgu_not_A] at hcard_TopK
  omega

end EvenCounterexampleCtx

end Roommates

end
