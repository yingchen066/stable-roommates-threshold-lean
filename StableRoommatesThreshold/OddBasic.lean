/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import StableRoommatesThreshold.UpperBoundSeven

@[expose] public section

/-!
# General Odd-Market Surgical Foundations ($N = 2k + 1,\; k \ge 3$)

This module generalizes the foundational structural and surgical machinery of `UpperBoundSeven`
from $N = 7, k = 3$ to **arbitrary odd market sizes** $N = 2k + 1$ with threshold $k \ge 3$:

1. **`OddCounterexampleCtx n k`**: Symbolic counterexample context (`hn : n = 2 * k + 1`, `hk : 3 ≤ k`)
   with a maximum-cardinality matching `μ₁` in $H_k = \{\{x, y\} : \mathrm{rk}_x(y) \le k \land \mathrm{rk}_y(x) \le k\}$,
   partitioning `Fin n` into matched agents `R` (`|R| = 2t`) and unmatched agents `U` (`|U| = 2r + 1 ≥ 3`).
2. **Move 1 (`move1_master`, `w`, `winv`, `card_A`)**: Establishes the fixed-point-free, $2$-cycle-free
   bijection `w : U → U` (`partnerRank u (w u) = k + 1`) with inverse `winv` (`partnerRank u (winv u) = 1`)
   and `|A(u)| = k - 1` for all `u ∈ U`, with zero dependence on the cycle decomposition of `w`.
3. **`Exposable2` and `Exposable4` Combinators & Universal Surgical Axioms**:
   - `E_hI3` (2-bridge Move 2 on `Exposable2`),
   - `E_hI4` (1-bridge Move 3 on `Exposable2`),
   - `E_Move4` (2-bridge Move 4 on `Exposable4`), and
   - `exists_red_block_of_R0_single` (`E_Single_Move2` and `E_Single_Move4` — 1-bridge single-`R₀`
     exposure).
-/

namespace Roommates

/-- Counterexample context for a complete strict preference profile on `n = 2 * k + 1` agents
(`k ≥ 3`) admitting no `k`-stable matching, paired with a maximum-cardinality matching `μ₁` in `H_k`. -/
structure OddCounterexampleCtx (n k : ℕ) where
  hk : 3 ≤ k
  hn : n = 2 * k + 1
  p : CompleteProfile n
  hno_stable : ∀ μ : Matching (Fin n), ¬ IsKStable ⊤ p.partnerRank k μ
  μ₁ : Matching (Fin n)
  hμ₁_good : ∀ x : Fin n, μ₁.val x ≠ x → p.partnerRank x (μ₁.val x) ≤ k
  hμ₁_max : ∀ μ' : Matching (Fin n),
    (∀ x : Fin n, μ'.val x ≠ x → p.partnerRank x (μ'.val x) ≤ k) →
    μ'.matchedCard ≤ μ₁.matchedCard

namespace OddCounterexampleCtx

variable {n k : ℕ} (c : OddCounterexampleCtx n k)

/-- Matched ("red") agents of `c.μ₁`. -/
def R : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ c.μ₁.val x ≠ x)

/-- Unmatched ("black") agents of `c.μ₁`. -/
def U : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ c.μ₁.val x = x)

/-- Unique candidate of `partnerRank = k + 1` (`0`-based rank `k`) for `x`. -/
def w (x : Fin n) : Fin n := (c.p.rank x).symm ⟨k, by have := c.hk; have := c.hn; omega⟩

/-- Red top-`k` target set of `u`. -/
def A (u : Fin n) : Finset (Fin n) := c.R.filter (fun r ↦ c.p.partnerRank u r ≤ k)

/-- Mutual top-`k` edge predicate `H_k`. -/
def IsHkEdge (x y : Fin n) : Prop :=
  x ≠ y ∧ c.p.partnerRank x y ≤ k ∧ c.p.partnerRank y x ≤ k

lemma IsHkEdge.symm {x y : Fin n} (h : c.IsHkEdge x y) : c.IsHkEdge y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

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

lemma card_RU : c.R.card + c.U.card = 2 * k + 1 := by
  have h := congrArg Finset.card c.union_RU
  rw [Finset.card_union_of_disjoint c.disj_RU, Finset.card_univ, Fintype.card_fin] at h
  exact h.trans c.hn

lemma even_R : ∃ t : ℕ, c.R.card = 2 * t := c.μ₁.even_matchedCard

lemma fix_U {x : Fin n} (hx : x ∈ c.U) : c.μ₁.val x = x := (Finset.mem_filter.mp hx).2

lemma mem_R_iff {x : Fin n} : x ∈ c.R ↔ c.μ₁.val x ≠ x := by
  simp [R]

lemma mem_U_iff {x : Fin n} : x ∈ c.U ↔ c.μ₁.val x = x := by
  simp [U]

lemma closed_R {x : Fin n} (hx : x ∈ c.R) : c.μ₁.val x ∈ c.R := by
  rw [mem_R_iff, c.μ₁.prop x]
  exact (c.mem_R_iff.mp hx).symm

lemma mate_ne_self {x : Fin n} (hx : x ∈ c.R) : c.μ₁.val x ≠ x :=
  c.mem_R_iff.mp hx

lemma isHkEdge_mate {x : Fin n} (hx : x ∈ c.R) : c.IsHkEdge x (c.μ₁.val x) :=
  ⟨(c.mate_ne_self hx).symm, c.hμ₁_good x (c.mate_ne_self hx),
   by have hm := c.closed_R hx; have h := c.hμ₁_good (c.μ₁.val x) (c.mate_ne_self hm); rwa [c.μ₁.prop x] at h⟩

lemma ne_of_U_R {u r : Fin n} (hu : u ∈ c.U) (hr : r ∈ c.R) : u ≠ r :=
  fun h ↦ Finset.disjoint_right.mp c.disj_RU hu (h ▸ hr)

lemma partnerRank_lt_of_ne {x y : Fin n} (hne : y ≠ x) : c.p.partnerRank x y < 2 * k + 1 := by
  have := c.p.partnerRank_lt_card_of_ne hne
  have := c.hn
  omega

lemma partnerRank_le_two_k_of_ne {x y : Fin n} (hne : y ≠ x) : c.p.partnerRank x y ≤ 2 * k := by
  have := c.partnerRank_lt_of_ne hne
  omega

lemma no_good_edge_in_U {u v : Fin n} (hu : u ∈ c.U) (hv : v ∈ c.U) (huv : u ≠ v) :
    ¬ (c.p.partnerRank u v ≤ k ∧ c.p.partnerRank v u ≤ k) := by
  rintro ⟨h1, h2⟩
  have hfu := c.fix_U hu
  have hfv := c.fix_U hv
  let μ' := c.μ₁.pairSingles huv hfu hfv
  have hgood' : ∀ x : Fin n, μ'.val x ≠ x → c.p.partnerRank x (μ'.val x) ≤ k := by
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

lemma hrk_w (x : Fin n) : c.p.partnerRank x (c.w x) = k + 1 := by
  simp [CompleteProfile.partnerRank, w]

lemma eq_w_iff (x z : Fin n) : c.p.partnerRank x z = k + 1 ↔ z = c.w x := by
  constructor
  · intro h; exact c.p.partnerRank_injective x (h.trans (c.hrk_w x).symm)
  · rintro rfl; exact c.hrk_w x

lemma w_ne_self (x : Fin n) : c.w x ≠ x := by
  intro h
  have := c.hrk_w x
  rw [h, c.p.partnerRank_self, c.hn] at this
  have := c.hk
  omega

/-! ### 1. Move 1 (`0-swap`): Cycle Bijection `w : U → U` and `|A(u)| = k - 1` -/

/-- **Move 1 (`0-swap`) Master Lemma**: For any `s ∈ U` and any fixed-point-free matching `μ₂` on
`U.erase s`, `(s, w s)` must `k`-block `disjointComp (U.erase s) μ₁ μ₂`. -/
lemma move1_master {s : Fin n} (hsU : s ∈ c.U) (μ₂ : Matching (Fin n))
    (hfix2 : ∀ x ∉ c.U.erase s, μ₂.val x = x)
    (hmem2 : ∀ x ∈ c.U.erase s, μ₂.val x ∈ c.U.erase s ∧ μ₂.val x ≠ x) :
    c.w s ∈ c.U ∧ c.p.partnerRank (c.w s) s ≤ k ∧
      c.p.partnerRank (c.w s) s + k ≤ c.p.partnerRank (c.w s) (μ₂.val (c.w s)) := by
  have h1 : ∀ x ∈ c.U.erase s, c.μ₁.val x = x := fun x hx ↦ c.fix_U (Finset.mem_of_mem_erase hx)
  let μ := Matching.disjointComp (c.U.erase s) c.μ₁ μ₂ h1 hfix2
  have hnot := c.hno_stable μ
  rw [IsKStable, not_and_or] at hnot
  have hblk_ex := hnot.resolve_left (fun h ↦ h (isAcceptable_top μ))
  push Not at hblk_ex
  obtain ⟨i, j, hblk⟩ := hblk_ex
  have hnotR : ∀ z ∈ c.R, ∀ v, ¬ IsKBlockingPair ⊤ c.p.partnerRank k μ z v := by
    intro z hzR v hb
    have hzn : z ∉ c.U.erase s := fun hzU ↦
      Finset.disjoint_left.mp c.disj_RU hzR (Finset.mem_of_mem_erase hzU)
    have hrk : c.p.partnerRank z (μ.val z) ≤ k := by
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
    have hri_lt := c.partnerRank_lt_of_ne (show μ.val i ≠ i by
      rw [Matching.disjointComp_apply_mem _ _ _ h1 hfix2 hi_er]; exact (hmem2 i hi_er).2)
    have hrj_lt := c.partnerRank_lt_of_ne (show μ.val j ≠ j by
      rw [Matching.disjointComp_apply_mem _ _ _ h1 hfix2 hj_er]; exact (hmem2 j hj_er).2)
    rcases hblk with ⟨_, _, hgi, hgj⟩
    exact c.no_good_edge_in_U hiU hjU hij ⟨by omega, by omega⟩
  have extract : ∀ q : Fin n, q ∈ c.U → q ≠ s → IsKBlockingPair ⊤ c.p.partnerRank k μ s q →
      c.w s ∈ c.U ∧ c.p.partnerRank (c.w s) s ≤ k ∧
        c.p.partnerRank (c.w s) s + k ≤ c.p.partnerRank (c.w s) (μ₂.val (c.w s)) := by
    intro q hqU hqs hb
    have hq_er : q ∈ c.U.erase s := Finset.mem_erase.mpr ⟨hqs, hqU⟩
    have hμs : μ.val s = s := by
      rw [Matching.disjointComp_apply_not_mem _ _ _ h1 hfix2 (Finset.notMem_erase s c.U)]
      exact c.fix_U hsU
    have hμq_eq : μ.val q = μ₂.val q := Matching.disjointComp_apply_mem _ _ _ h1 hfix2 hq_er
    have hrq_lt := c.partnerRank_lt_of_ne (hμq_eq ▸ (hmem2 q hq_er).2)
    rcases hb with ⟨_, _, hgs, hgq⟩
    have hnn := c.hn
    rw [hμs, c.p.partnerRank_self] at hgs
    rw [hμq_eq] at hrq_lt hgq
    have hq_lek : c.p.partnerRank q s ≤ k := by omega
    have hs_gek1 : k + 1 ≤ c.p.partnerRank s q := by
      by_contra hlt; exact c.no_good_edge_in_U hsU hqU hqs.symm ⟨by omega, hq_lek⟩
    have hq_eq : q = c.w s := (c.eq_w_iff s q).mp (by omega)
    subst hq_eq
    exact ⟨hqU, hq_lek, hgq⟩
  rcases h_one_s with rfl | rfl
  · exact extract j hjU hij.symm hblk
  · exact extract i hiU hij hblk.symm

lemma move1a {s : Fin n} (hsU : s ∈ c.U) : c.w s ∈ c.U ∧ c.p.partnerRank (c.w s) s ≤ k := by
  obtain ⟨t, ht⟩ := c.even_R
  have hsum := c.card_RU
  have heven : (c.U.erase s).card = 2 * ((c.U.card - 1) / 2) := by
    rw [Finset.card_erase_of_mem hsU]; omega
  obtain ⟨μ₂, hfix2, hmem2⟩ := exists_fixedPointFree_on_even _ (c.U.erase s) heven
  have hm := c.move1_master hsU μ₂ hfix2 hmem2
  exact ⟨hm.1, hm.2.1⟩

lemma move1b {s q : Fin n} (hsU : s ∈ c.U) (hq_mem : q ∈ (c.U.erase s).erase (c.w s)) :
    c.p.partnerRank (c.w s) s + k ≤ c.p.partnerRank (c.w s) q := by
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
    · subst hx1; exact ⟨by simpa [μ₂] using hq_er1, by simpa [μ₂] using hq_ne_ws⟩
    · by_cases hx2 : x = q
      · subst hx2; exact ⟨by simpa [μ₂] using hws_er, by simpa [μ₂] using hq_ne_ws.symm⟩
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

/-- Preimage of `u ∈ U` under the bijection `w : U → U`. -/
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
  have hk1 := c.hrk_w (c.w s)
  rw [h2] at hk1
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

lemma card_A {u : Fin n} (hu : u ∈ c.U) : (c.A u).card = k - 1 := by
  let Tk := Finset.univ.filter (fun z : Fin n ↦ c.p.partnerRank u z ≤ k)
  have hTk_card : Tk.card = k := c.p.card_partnerRank_le u (by have := c.hk; have := c.hn; omega)
  have hTk_eq : Tk = insert (c.winv u) (c.A u) := by
    ext z
    simp only [Tk, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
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
      · rw [c.hrk_winv hu]; have := c.hk; omega
      · exact hz_le
  have hnot_in_A : c.winv u ∉ c.A u := fun hA ↦
    c.ne_of_U_R (c.winv_mem hu) (Finset.mem_filter.mp hA).1 rfl
  rw [hTk_eq, Finset.card_insert_of_notMem hnot_in_A] at hTk_card
  omega

/-! ### 2. `Exposable2` and `Exposable4` Predicates and Step Combinators -/

/-- `(a, z)` is 2-exposable in `c.R` if `c.R \ {a, z}` admits a fixed-point-free matching in `H_k`. -/
def Exposable2 (a z : Fin n) : Prop :=
  a ∈ c.R ∧ z ∈ c.R ∧ a ≠ z ∧
    ∃ μ_R : Matching (Fin n),
      (∀ x ∉ (c.R.erase a).erase z, μ_R.val x = x) ∧
      (∀ x ∈ (c.R.erase a).erase z,
        μ_R.val x ∈ (c.R.erase a).erase z ∧ c.IsHkEdge x (μ_R.val x))

/-- `(z₁, a₁, z₂, a₂)` is 4-exposable in `c.R` if the 4 vertices are pairwise distinct in `c.R` and
`c.R \ {z₁, a₁, z₂, a₂}` admits a fixed-point-free matching in `H_k`. -/
def Exposable4 (z₁ a₁ z₂ a₂ : Fin n) : Prop :=
  z₁ ∈ c.R ∧ a₁ ∈ c.R ∧ z₂ ∈ c.R ∧ a₂ ∈ c.R ∧
  z₁ ≠ a₁ ∧ z₁ ≠ z₂ ∧ z₁ ≠ a₂ ∧ a₁ ≠ z₂ ∧ a₁ ≠ a₂ ∧ z₂ ≠ a₂ ∧
    ∃ μ_R : Matching (Fin n),
      (∀ x ∉ (((c.R.erase z₁).erase a₁).erase z₂).erase a₂, μ_R.val x = x) ∧
      (∀ x ∈ (((c.R.erase z₁).erase a₁).erase z₂).erase a₂,
        μ_R.val x ∈ (((c.R.erase z₁).erase a₁).erase z₂).erase a₂ ∧ c.IsHkEdge x (μ_R.val x))

lemma Exposable2.symm {c : OddCounterexampleCtx n k} {a z : Fin n} (h : c.Exposable2 a z) :
    c.Exposable2 z a := by
  rcases h with ⟨ha, hz, hne, μ_R, hfix, hgood⟩
  have heq : (c.R.erase z).erase a = (c.R.erase a).erase z := by
    ext x; simp only [Finset.mem_erase]; tauto
  exact ⟨hz, ha, hne.symm, μ_R, fun x hx ↦ hfix x (heq ▸ hx),
    fun x hx ↦ by obtain ⟨hm, he⟩ := hgood x (heq ▸ hx); exact ⟨heq.symm ▸ hm, he⟩⟩

lemma exposable2_mate {a : Fin n} (ha : a ∈ c.R) : c.Exposable2 a (c.μ₁.val a) := by
  set z := c.μ₁.val a
  have hz : z ∈ c.R := c.closed_R ha
  have hne : a ≠ z := (c.mate_ne_self ha).symm
  let S_keep := (c.R.erase a).erase z
  let S_clr := Finset.univ \ S_keep
  have hinv : ∀ x, x ∉ S_clr → c.μ₁.val x ∉ S_clr := by
    intro x hx hy
    simp only [S_clr, Finset.mem_sdiff, Finset.mem_univ, true_and, Classical.not_not] at hx
    simp only [S_clr, Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
    apply hy
    rcases Finset.mem_erase.mp hx with ⟨hxz, hxa_er⟩
    rcases Finset.mem_erase.mp hxa_er with ⟨hxa, hxR⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, c.closed_R hxR⟩⟩
    · intro h; have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.μ₁.prop a] at this; exact hxa this
    · intro h; have := congrArg c.μ₁.val h; rw [c.μ₁.prop x] at this; exact hxz this
  let μ_R := Matching.clearOn S_clr c.μ₁ hinv
  refine ⟨ha, hz, hne, μ_R, ?_, ?_⟩
  · intro x hx
    exact Matching.clearOn_apply_mem _ _ hinv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
  · intro x hx
    have hnot : x ∉ S_clr := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hx
    rw [Matching.clearOn_apply_not_mem _ _ hinv hnot]
    rcases Finset.mem_erase.mp hx with ⟨hxz, hxa_er⟩
    rcases Finset.mem_erase.mp hxa_er with ⟨hxa, hxR⟩
    refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, c.closed_R hxR⟩⟩, c.isHkEdge_mate hxR⟩
    · intro h; have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.μ₁.prop a] at this; exact hxa this
    · intro h; have := congrArg c.μ₁.val h; rw [c.μ₁.prop x] at this; exact hxz this

/-- Alternating step from an `Exposable2 a z` witness `μ_R` along an `H_k`-edge `IsHkEdge z y`
(`y ∈ (R.erase a).erase z`): simultaneously establishes `Exposable4 a z y (μ_R y)` and
`Exposable2 a (μ_R y)`. -/
lemma exposable2_step_and_exposable4 {a z y : Fin n}
    (ha : a ∈ c.R) (hz : z ∈ c.R) (haz : a ≠ z)
    (μ_R : Matching (Fin n))
    (hfix : ∀ x ∉ (c.R.erase a).erase z, μ_R.val x = x)
    (hgood : ∀ x ∈ (c.R.erase a).erase z,
      μ_R.val x ∈ (c.R.erase a).erase z ∧ c.IsHkEdge x (μ_R.val x))
    (hy_mem : y ∈ (c.R.erase a).erase z)
    (hzy : c.IsHkEdge z y) :
    c.Exposable4 a z y (μ_R.val y) ∧ c.Exposable2 a (μ_R.val y) := by
  set w' := μ_R.val y
  obtain ⟨hw'_mem, hyw'_hk⟩ := hgood y hy_mem
  have hy_ne_z : y ≠ z := Finset.ne_of_mem_erase hy_mem
  have hy_ne_a : y ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy_mem)
  have hyR : y ∈ c.R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_mem)
  have hw'_ne_z : w' ≠ z := Finset.ne_of_mem_erase hw'_mem
  have hw'_ne_a : w' ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw'_mem)
  have hw'R : w' ∈ c.R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw'_mem)
  have hy_ne_w' : y ≠ w' := hyw'_hk.1
  let S4 := (((c.R.erase a).erase z).erase y).erase w'
  let C_clr : Finset (Fin n) := {y, w'}
  have hinv_c : ∀ x, x ∉ C_clr → μ_R.val x ∉ C_clr := by
    intro x hx hm
    simp only [C_clr, Finset.mem_insert, Finset.mem_singleton] at hx hm
    rcases hm with h1 | h2
    · have := congrArg μ_R.val h1; rw [μ_R.prop x] at this; exact hx (Or.inr this)
    · have := congrArg μ_R.val h2; rw [μ_R.prop x, μ_R.prop y] at this; exact hx (Or.inl this)
  let μ_4 := Matching.clearOn C_clr μ_R hinv_c
  have hfix4 : ∀ x ∉ S4, μ_4.val x = x := by
    intro x hx
    by_cases hxc : x ∈ C_clr
    · exact Matching.clearOn_apply_mem _ _ hinv_c hxc
    · rw [Matching.clearOn_apply_not_mem _ _ hinv_c hxc]
      apply hfix x
      intro hx2
      apply hx
      simp only [C_clr, Finset.mem_insert, Finset.mem_singleton, not_or] at hxc
      exact Finset.mem_erase.mpr ⟨hxc.2, Finset.mem_erase.mpr ⟨hxc.1, hx2⟩⟩
  have hgood4 : ∀ x ∈ S4, μ_4.val x ∈ S4 ∧ c.IsHkEdge x (μ_4.val x) := by
    intro x hx
    have hxw' : x ≠ w' := Finset.ne_of_mem_erase hx
    have hxy : x ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hx2 : x ∈ (c.R.erase a).erase z := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hxc : x ∉ C_clr := by simp [C_clr, hxy, hxw']
    rw [Matching.clearOn_apply_not_mem _ _ hinv_c hxc]
    obtain ⟨hm2, hk2⟩ := hgood x hx2
    have hmx_c : μ_R.val x ∉ C_clr := hinv_c x hxc
    simp only [C_clr, Finset.mem_insert, Finset.mem_singleton, not_or] at hmx_c
    exact ⟨Finset.mem_erase.mpr ⟨hmx_c.2, Finset.mem_erase.mpr ⟨hmx_c.1, hm2⟩⟩, hk2⟩
  have hexp4 : c.Exposable4 a z y w' :=
    ⟨ha, hz, hyR, hw'R, haz, hy_ne_a.symm, hw'_ne_a.symm, hy_ne_z.symm, hw'_ne_z.symm, hy_ne_w',
      μ_4, hfix4, hgood4⟩
  -- Pair `z ↔ y` on top of `μ_4` to get `Exposable2 a w'`!
  have hz_not4 : z ∉ S4 := by simp [S4]
  have hy_not4 : y ∉ S4 := by simp [S4]
  let μ_2 := μ_4.pairSingles hzy.1 (hfix4 z hz_not4) (hfix4 y hy_not4)
  refine ⟨hexp4, ha, hw'R, hw'_ne_a.symm, μ_2, ?_, ?_⟩
  · intro x hx
    have hxz : x ≠ z := fun h ↦ hx (h ▸ Finset.mem_erase.mpr ⟨hw'_ne_z.symm, Finset.mem_erase.mpr ⟨haz.symm, hz⟩⟩)
    have hxy : x ≠ y := fun h ↦ hx (h ▸ Finset.mem_erase.mpr ⟨hy_ne_w', Finset.mem_erase.mpr ⟨hy_ne_a, hyR⟩⟩)
    rw [Matching.pairSingles_of_ne μ_4 hzy.1 _ _ hxz hxy]
    exact hfix4 x (fun hs4 ↦ hx (by
      have hxw' := Finset.ne_of_mem_erase hs4
      have hx2 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs4)
      exact Finset.mem_erase.mpr ⟨hxw', Finset.mem_of_mem_erase hx2⟩))
  · intro x hx
    by_cases hxz : x = z
    · subst hxz
      refine ⟨?_, ?_⟩
      · simpa [μ_2] using Finset.mem_erase.mpr ⟨hy_ne_w', Finset.mem_erase.mpr ⟨hy_ne_a, hyR⟩⟩
      · simpa [μ_2] using hzy
    · by_cases hxy : x = y
      · subst hxy
        refine ⟨?_, ?_⟩
        · simpa [μ_2] using Finset.mem_erase.mpr ⟨hw'_ne_z.symm, Finset.mem_erase.mpr ⟨haz.symm, hz⟩⟩
        · simpa [μ_2] using hzy.symm
      · rw [Matching.pairSingles_of_ne μ_4 hzy.1 _ _ hxz hxy]
        rcases Finset.mem_erase.mp hx with ⟨hxw', hxa_er⟩
        have hs4 : x ∈ S4 := Finset.mem_erase.mpr ⟨hxw', Finset.mem_erase.mpr ⟨hxy, Finset.mem_erase.mpr ⟨hxz, hxa_er⟩⟩⟩
        obtain ⟨hm4, hk4⟩ := hgood4 x hs4
        have hmw' := Finset.ne_of_mem_erase hm4
        have hma := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm4))
        exact ⟨Finset.mem_erase.mpr ⟨hmw', hma⟩, hk4⟩

lemma Exposable4.perm_2134 {c : OddCounterexampleCtx n k} {z₁ a₁ z₂ a₂ : Fin n}
    (h : c.Exposable4 z₁ a₁ z₂ a₂) : c.Exposable4 a₁ z₁ z₂ a₂ := by
  rcases h with ⟨h1, h2, h3, h4, n12, n13, n14, n23, n24, n34, μ_R, hfix, hgood⟩
  have heq : (((c.R.erase a₁).erase z₁).erase z₂).erase a₂ =
      (((c.R.erase z₁).erase a₁).erase z₂).erase a₂ := by
    ext x; simp only [Finset.mem_erase]; tauto
  exact ⟨h2, h1, h3, h4, n12.symm, n23, n24, n13, n14, n34, μ_R,
    fun x hx ↦ hfix x (heq ▸ hx),
    fun x hx ↦ by obtain ⟨hm, hk⟩ := hgood x (heq ▸ hx); exact ⟨heq.symm ▸ hm, hk⟩⟩

lemma Exposable4.perm_3412 {c : OddCounterexampleCtx n k} {z₁ a₁ z₂ a₂ : Fin n}
    (h : c.Exposable4 z₁ a₁ z₂ a₂) : c.Exposable4 z₂ a₂ z₁ a₁ := by
  rcases h with ⟨h1, h2, h3, h4, n12, n13, n14, n23, n24, n34, μ_R, hfix, hgood⟩
  have heq : (((c.R.erase z₂).erase a₂).erase z₁).erase a₁ =
      (((c.R.erase z₁).erase a₁).erase z₂).erase a₂ := by
    ext x; simp only [Finset.mem_erase]; tauto
  exact ⟨h3, h4, h1, h2, n34, n13.symm, n23.symm, n14.symm, n24.symm, n12, μ_R,
    fun x hx ↦ hfix x (heq ▸ hx),
    fun x hx ↦ by obtain ⟨hm, hk⟩ := hgood x (heq ▸ hx); exact ⟨heq.symm ▸ hm, hk⟩⟩

lemma Exposable4.perm_1243 {c : OddCounterexampleCtx n k} {z₁ a₁ z₂ a₂ : Fin n}
    (h : c.Exposable4 z₁ a₁ z₂ a₂) : c.Exposable4 z₁ a₁ a₂ z₂ := by
  rcases h with ⟨h1, h2, h3, h4, n12, n13, n14, n23, n24, n34, μ_R, hfix, hgood⟩
  have heq : (((c.R.erase z₁).erase a₁).erase a₂).erase z₂ =
      (((c.R.erase z₁).erase a₁).erase z₂).erase a₂ := by
    ext x; simp only [Finset.mem_erase]; tauto
  exact ⟨h1, h2, h4, h3, n12, n14, n13, n24, n23, n34.symm, μ_R,
    fun x hx ↦ hfix x (heq ▸ hx),
    fun x hx ↦ by obtain ⟨hm, hk⟩ := hgood x (heq ▸ hx); exact ⟨heq.symm ▸ hm, hk⟩⟩

lemma exposable4_mates {z₁ z₂ : Fin n} (hz₁ : z₁ ∈ c.R) (hz₂ : z₂ ∈ c.R)
    (hne1 : z₂ ≠ z₁) (hne2 : z₂ ≠ c.μ₁.val z₁) :
    c.Exposable4 z₁ (c.μ₁.val z₁) z₂ (c.μ₁.val z₂) := by
  set a₁ := c.μ₁.val z₁
  set a₂ := c.μ₁.val z₂
  have ha₁ : a₁ ∈ c.R := c.closed_R hz₁
  have ha₂ : a₂ ∈ c.R := c.closed_R hz₂
  have n12 : z₁ ≠ a₁ := (c.mate_ne_self hz₁).symm
  have n34 : z₂ ≠ a₂ := (c.mate_ne_self hz₂).symm
  have n14 : z₁ ≠ a₂ := fun h ↦ hne2 (by have := congrArg c.μ₁.val h; rw [c.μ₁.prop z₂] at this; exact this.symm)
  have n24 : a₁ ≠ a₂ := c.μ₁.val.injective.ne hne1.symm
  let S4 := (((c.R.erase z₁).erase a₁).erase z₂).erase a₂
  let S_clr := Finset.univ \ S4
  have hinv : ∀ x, x ∉ S_clr → c.μ₁.val x ∉ S_clr := by
    intro x hx hy
    simp only [S_clr, Finset.mem_sdiff, Finset.mem_univ, true_and, Classical.not_not] at hx
    simp only [S_clr, Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
    apply hy
    have hxa₂ := Finset.ne_of_mem_erase hx
    have hxz₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hxa₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    have hxz₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
    have hxR := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, c.closed_R hxR⟩⟩⟩⟩
    · intro h; have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.μ₁.prop z₂] at this; exact hxz₂ this
    · intro h; have := congrArg c.μ₁.val h; rw [c.μ₁.prop x] at this; exact hxa₂ this
    · intro h; have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.μ₁.prop z₁] at this; exact hxz₁ this
    · intro h; have := congrArg c.μ₁.val h; rw [c.μ₁.prop x] at this; exact hxa₁ this
  let μ_R := Matching.clearOn S_clr c.μ₁ hinv
  refine ⟨hz₁, ha₁, hz₂, ha₂, n12, hne1.symm, n14, hne2.symm, n24, n34, μ_R, ?_, ?_⟩
  · intro x hx
    exact Matching.clearOn_apply_mem _ _ hinv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
  · intro x hx
    have hnot : x ∉ S_clr := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hx
    rw [Matching.clearOn_apply_not_mem _ _ hinv hnot]
    have hxR := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
    have hm_not : c.μ₁.val x ∉ S_clr := hinv x hnot
    simp only [S_clr, Finset.mem_sdiff, Finset.mem_univ, true_and, Classical.not_not] at hm_not
    exact ⟨hm_not, c.isHkEdge_mate hxR⟩

lemma Exposable4.pair_middle {c : OddCounterexampleCtx n k} {a z y w' : Fin n}
    (h : c.Exposable4 a z y w') (hzy : c.IsHkEdge z y) : c.Exposable2 a w' := by
  rcases h with ⟨ha, hz, hy, hw', haz, hay, haw', _, hzw', hyw', μ_4, hfix4, hgood4⟩
  let S4 := (((c.R.erase a).erase z).erase y).erase w'
  have hz_not4 : z ∉ S4 := by simp [S4]
  have hy_not4 : y ∉ S4 := by simp [S4]
  let μ_2 := μ_4.pairSingles hzy.1 (hfix4 z hz_not4) (hfix4 y hy_not4)
  refine ⟨ha, hw', haw', μ_2, ?_, ?_⟩
  · intro x hx
    have hxz : x ≠ z := fun h ↦ hx (h ▸ Finset.mem_erase.mpr ⟨hzw', Finset.mem_erase.mpr ⟨haz.symm, hz⟩⟩)
    have hxy : x ≠ y := fun h ↦ hx (h ▸ Finset.mem_erase.mpr ⟨hyw', Finset.mem_erase.mpr ⟨hay.symm, hy⟩⟩)
    rw [Matching.pairSingles_of_ne μ_4 hzy.1 _ _ hxz hxy]
    exact hfix4 x (fun hs4 ↦ hx (by
      have hxw' := Finset.ne_of_mem_erase hs4
      have hx2 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs4)
      exact Finset.mem_erase.mpr ⟨hxw', Finset.mem_of_mem_erase hx2⟩))
  · intro x hx
    by_cases hxz : x = z
    · subst hxz
      refine ⟨?_, ?_⟩
      · simpa [μ_2] using Finset.mem_erase.mpr ⟨hyw', Finset.mem_erase.mpr ⟨hay.symm, hy⟩⟩
      · simpa [μ_2] using hzy
    · by_cases hxy : x = y
      · subst hxy
        refine ⟨?_, ?_⟩
        · simpa [μ_2] using Finset.mem_erase.mpr ⟨hzw', Finset.mem_erase.mpr ⟨haz.symm, hz⟩⟩
        · simpa [μ_2] using hzy.symm
      · rw [Matching.pairSingles_of_ne μ_4 hzy.1 _ _ hxz hxy]
        rcases Finset.mem_erase.mp hx with ⟨hxw', hxa_er⟩
        have hs4 : x ∈ S4 :=
          Finset.mem_erase.mpr ⟨hxw', Finset.mem_erase.mpr ⟨hxy, Finset.mem_erase.mpr ⟨hxz, hxa_er⟩⟩⟩
        obtain ⟨hm4, hk4⟩ := hgood4 x hs4
        have hmw' := Finset.ne_of_mem_erase hm4
        have hma := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm4))
        exact ⟨Finset.mem_erase.mpr ⟨hmw', hma⟩, hk4⟩

lemma exposable2_mate_step {y z₂ : Fin n} (hy : y ∈ c.R) (hz₂ : z₂ ∈ c.R)
    (h_edge : c.IsHkEdge (c.μ₁.val y) z₂) :
    c.Exposable2 y (c.μ₁.val z₂) := by
  by_cases hzy : z₂ = y
  · subst hzy; exact c.exposable2_mate hy
  · exact (c.exposable4_mates hy hz₂ hzy h_edge.1.symm).pair_middle h_edge

lemma exposable2_of_three_mates_reconfig {x₁ x₂ x₃ u v p₁ q₁ p₂ q₂ : Fin n}
    (hx₁ : x₁ ∈ c.R) (hx₂ : x₂ ∈ c.R) (hx₃ : x₃ ∈ c.R)
    (huv : u ≠ v)
    (hu_disj : u ≠ p₁ ∧ u ≠ q₁ ∧ u ≠ p₂ ∧ u ≠ q₂)
    (hv_disj : v ≠ p₁ ∧ v ≠ q₁ ∧ v ≠ p₂ ∧ v ≠ q₂)
    (hpq_disj : p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂)
    (he1 : c.IsHkEdge p₁ q₁) (he2 : c.IsHkEdge p₂ q₂)
    (hset : ({u, v, p₁, q₁, p₂, q₂} : Finset (Fin n)) =
            {x₁, c.μ₁.val x₁, x₂, c.μ₁.val x₂, x₃, c.μ₁.val x₃}) :
    c.Exposable2 u v := by
  let T : Finset (Fin n) := {x₁, c.μ₁.val x₁, x₂, c.μ₁.val x₂, x₃, c.μ₁.val x₃}
  have hT_sub : ∀ z ∈ T, z ∈ c.R := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hx₁
    · exact c.closed_R hx₁
    · exact hx₂
    · exact c.closed_R hx₂
    · exact hx₃
    · exact c.closed_R hx₃
  have hmemT : ∀ z ∈ ({u, v, p₁, q₁, p₂, q₂} : Finset (Fin n)), z ∈ T := by
    intro z hz; dsimp only [T]; rwa [← hset]
  have huR : u ∈ c.R := hT_sub u (hmemT u (by simp))
  have hvR : v ∈ c.R := hT_sub v (hmemT v (by simp))
  have hp₁R : p₁ ∈ c.R := hT_sub p₁ (hmemT p₁ (by simp))
  have hq₁R : q₁ ∈ c.R := hT_sub q₁ (hmemT q₁ (by simp))
  have hp₂R : p₂ ∈ c.R := hT_sub p₂ (hmemT p₂ (by simp))
  have hq₂R : q₂ ∈ c.R := hT_sub q₂ (hmemT q₂ (by simp))
  have hT_inv : ∀ x, x ∉ T → c.μ₁.val x ∉ T := by
    intro x hx hm
    apply hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h | h | h | h
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x] at this; exact Or.inr (Or.inl this)
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.μ₁.prop x₁] at this; exact Or.inl this
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x] at this; exact Or.inr (Or.inr (Or.inr (Or.inl this)))
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.μ₁.prop x₂] at this; exact Or.inr (Or.inr (Or.inl this))
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x] at this; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr this))))
    · have := congrArg c.μ₁.val h; rw [c.μ₁.prop x, c.μ₁.prop x₃] at this; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this))))
  let f : Fin n → Fin n := fun x ↦
    if x = p₁ then q₁
    else if x = q₁ then p₁
    else if x = p₂ then q₂
    else if x = q₂ then p₂
    else if x ∈ c.R \ T then c.μ₁.val x
    else x
  have h_not_pq : ∀ x ∈ c.R \ T, x ≠ p₁ ∧ x ≠ q₁ ∧ x ≠ p₂ ∧ x ≠ q₂ := by
    intro x hx
    have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
    exact ⟨fun h ↦ hxT (h ▸ hmemT p₁ (by simp)),
           fun h ↦ hxT (h ▸ hmemT q₁ (by simp)),
           fun h ↦ hxT (h ▸ hmemT p₂ (by simp)),
           fun h ↦ hxT (h ▸ hmemT q₂ (by simp))⟩
  have h_mate_RT : ∀ x ∈ c.R \ T, c.μ₁.val x ∈ c.R \ T := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxR, hxT⟩
    exact Finset.mem_sdiff.mpr ⟨c.closed_R hxR, hT_inv x hxT⟩
  have hf_inv : Function.Involutive f := by
    intro x
    by_cases h1 : x = p₁
    · subst h1; simp only [f, ↓reduceIte, he1.1.symm]
    · by_cases h2 : x = q₁
      · subst h2; simp only [f, h1, ↓reduceIte]
      · by_cases h3 : x = p₂
        · subst h3; simp only [f, h1, h2, hpq_disj.2.1.symm, hpq_disj.2.2.2.symm, he2.1.symm, ↓reduceIte]
        · by_cases h4 : x = q₂
          · subst h4; simp only [f, h1, h2, h3, hpq_disj.1.symm, hpq_disj.2.2.1.symm, ↓reduceIte]
          · by_cases h5 : x ∈ c.R \ T
            · have hm5 := h_mate_RT x h5
              rcases h_not_pq (c.μ₁.val x) hm5 with ⟨m1, m2, m3, m4⟩
              simp only [f, h1, h2, h3, h4, h5, hm5, m1, m2, m3, m4, ↓reduceIte, c.μ₁.prop x]
            · simp only [f, h1, h2, h3, h4, h5, ↓reduceIte]
  refine ⟨huR, hvR, huv, ⟨hf_inv.toPerm f, fun x ↦ by simpa using hf_inv x⟩, ?_, ?_⟩
  · intro x hx
    rw [Function.Involutive.coe_toPerm]
    have h1 : x ≠ p₁ := fun h ↦ hx (h ▸ Finset.mem_erase.mpr ⟨hv_disj.1.symm, Finset.mem_erase.mpr ⟨hu_disj.1.symm, hp₁R⟩⟩)
    have h2 : x ≠ q₁ := fun h ↦ hx (h ▸ Finset.mem_erase.mpr ⟨hv_disj.2.1.symm, Finset.mem_erase.mpr ⟨hu_disj.2.1.symm, hq₁R⟩⟩)
    have h3 : x ≠ p₂ := fun h ↦ hx (h ▸ Finset.mem_erase.mpr ⟨hv_disj.2.2.1.symm, Finset.mem_erase.mpr ⟨hu_disj.2.2.1.symm, hp₂R⟩⟩)
    have h4 : x ≠ q₂ := fun h ↦ hx (h ▸ Finset.mem_erase.mpr ⟨hv_disj.2.2.2.symm, Finset.mem_erase.mpr ⟨hu_disj.2.2.2.symm, hq₂R⟩⟩)
    have h5 : x ∉ c.R \ T := by
      intro hm
      rcases Finset.mem_sdiff.mp hm with ⟨hxR, hxT⟩
      have hxu : x ≠ u := fun h ↦ hxT (h ▸ hmemT u (by simp))
      have hxv : x ≠ v := fun h ↦ hxT (h ▸ hmemT v (by simp))
      exact hx (Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hxR⟩⟩)
    simp only [f, h1, h2, h3, h4, h5, ↓reduceIte]
  · intro x hx
    rw [Function.Involutive.coe_toPerm]
    rcases Finset.mem_erase.mp hx with ⟨hxv, hxu_er⟩
    rcases Finset.mem_erase.mp hxu_er with ⟨hxu, hxR⟩
    by_cases h1 : x = p₁
    · subst h1
      simp only [f, ↓reduceIte]
      exact ⟨Finset.mem_erase.mpr ⟨hv_disj.2.1.symm, Finset.mem_erase.mpr ⟨hu_disj.2.1.symm, hq₁R⟩⟩, he1⟩
    · by_cases h2 : x = q₁
      · subst h2
        simp only [f, h1, ↓reduceIte]
        exact ⟨Finset.mem_erase.mpr ⟨hv_disj.1.symm, Finset.mem_erase.mpr ⟨hu_disj.1.symm, hp₁R⟩⟩, he1.symm⟩
      · by_cases h3 : x = p₂
        · subst h3
          simp only [f, h1, h2, ↓reduceIte]
          exact ⟨Finset.mem_erase.mpr ⟨hv_disj.2.2.2.symm, Finset.mem_erase.mpr ⟨hu_disj.2.2.2.symm, hq₂R⟩⟩, he2⟩
        · by_cases h4 : x = q₂
          · subst h4
            simp only [f, h1, h2, h3, ↓reduceIte]
            exact ⟨Finset.mem_erase.mpr ⟨hv_disj.2.2.1.symm, Finset.mem_erase.mpr ⟨hu_disj.2.2.1.symm, hp₂R⟩⟩, he2.symm⟩
          · have hxT : x ∉ T := by
              dsimp only [T]; rw [← hset]
              simp [hxu, hxv, h1, h2, h3, h4]
            have h5 : x ∈ c.R \ T := Finset.mem_sdiff.mpr ⟨hxR, hxT⟩
            simp only [f, h1, h2, h3, h4, h5, ↓reduceIte]
            have hm5 := h_mate_RT x h5
            rcases Finset.mem_sdiff.mp hm5 with ⟨hmR, hmT⟩
            have hmu : c.μ₁.val x ≠ u := fun h ↦ hmT (h ▸ hmemT u (by simp))
            have hmv : c.μ₁.val x ≠ v := fun h ↦ hmT (h ▸ hmemT v (by simp))
            exact ⟨Finset.mem_erase.mpr ⟨hmv, Finset.mem_erase.mpr ⟨hmu, hmR⟩⟩, c.isHkEdge_mate hxR⟩

lemma exposable4_of_disjoint_clopen {S₁ S₂ : Finset (Fin n)} {v₁ v₂ z₀ x₀ : Fin n}
    (hS₁_sub : S₁ ⊆ c.R) (hS₂_sub : S₂ ⊆ c.R) (hdisj : Disjoint S₁ S₂)
    (hS₁_clopen : ∀ a ∈ S₁, ∀ b ∈ c.R, c.IsHkEdge a b → b ∈ S₁)
    (hS₂_clopen : ∀ a ∈ S₂, ∀ b ∈ c.R, c.IsHkEdge a b → b ∈ S₂)
    (hz₀ : z₀ ∈ S₁) (hv₁ : v₁ ∈ S₁) (hx₀ : x₀ ∈ S₂) (hv₂ : v₂ ∈ S₂)
    (hexp₁ : c.Exposable2 z₀ v₁) (hexp₂ : c.Exposable2 x₀ v₂) :
    c.Exposable4 v₁ v₂ z₀ x₀ := by
  rcases hexp₁ with ⟨hz₀R, hv₁R, hzv₁, μ_A, _, hgoodA⟩
  rcases hexp₂ with ⟨hx₀R, hv₂R, hxv₂, μ_B, _, hgoodB⟩
  have ne_S : ∀ a ∈ S₁, ∀ b ∈ S₂, a ≠ b := fun a ha b hb h ↦
    Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  let A' := (S₁.erase z₀).erase v₁
  let B' := (S₂.erase x₀).erase v₂
  let C' := c.R \ (S₁ ∪ S₂)
  have hA'_closed : ∀ x ∈ A', μ_A.val x ∈ A' ∧ c.IsHkEdge x (μ_A.val x) := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hxv₁, hxz₀_er⟩
    rcases Finset.mem_erase.mp hxz₀_er with ⟨hxz₀, hxS₁⟩
    obtain ⟨hmR, hk⟩ := hgoodA x (Finset.mem_erase.mpr ⟨hxv₁, Finset.mem_erase.mpr ⟨hxz₀, hS₁_sub hxS₁⟩⟩)
    rcases Finset.mem_erase.mp hmR with ⟨hmv₁, hmz₀_er⟩
    rcases Finset.mem_erase.mp hmz₀_er with ⟨hmz₀, hm_inR⟩
    exact ⟨Finset.mem_erase.mpr ⟨hmv₁, Finset.mem_erase.mpr ⟨hmz₀, hS₁_clopen x hxS₁ _ hm_inR hk⟩⟩, hk⟩
  have hB'_closed : ∀ x ∈ B', μ_B.val x ∈ B' ∧ c.IsHkEdge x (μ_B.val x) := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hxv₂, hxx₀_er⟩
    rcases Finset.mem_erase.mp hxx₀_er with ⟨hxx₀, hxS₂⟩
    obtain ⟨hmR, hk⟩ := hgoodB x (Finset.mem_erase.mpr ⟨hxv₂, Finset.mem_erase.mpr ⟨hxx₀, hS₂_sub hxS₂⟩⟩)
    rcases Finset.mem_erase.mp hmR with ⟨hmv₂, hmx₀_er⟩
    rcases Finset.mem_erase.mp hmx₀_er with ⟨hmx₀, hm_inR⟩
    exact ⟨Finset.mem_erase.mpr ⟨hmv₂, Finset.mem_erase.mpr ⟨hmx₀, hS₂_clopen x hxS₂ _ hm_inR hk⟩⟩, hk⟩
  have hC'_closed : ∀ x ∈ C', c.μ₁.val x ∈ C' ∧ c.IsHkEdge x (c.μ₁.val x) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxR, hx_not⟩
    have he := c.isHkEdge_mate hxR
    refine ⟨Finset.mem_sdiff.mpr ⟨c.closed_R hxR, ?_⟩, he⟩
    intro hm_in
    apply hx_not
    rcases Finset.mem_union.mp hm_in with hm1 | hm2
    · exact Finset.mem_union_left _ (hS₁_clopen _ hm1 x hxR he.symm)
    · exact Finset.mem_union_right _ (hS₂_clopen _ hm2 x hxR he.symm)
  have hdisj_AB : ∀ x, x ∈ A' → x ∉ B' := fun x ha hb ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
  have hdisj_AC : ∀ x, x ∈ A' → x ∉ C' := fun x ha hc ↦
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)))
  have hdisj_BC : ∀ x, x ∈ B' → x ∉ C' := fun x hb hc ↦
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_right _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)))
  let f : Fin n → Fin n := fun x ↦
    if x ∈ A' then μ_A.val x
    else if x ∈ B' then μ_B.val x
    else if x ∈ C' then c.μ₁.val x
    else x
  have hf_inv : Function.Involutive f := by
    intro x
    by_cases ha : x ∈ A'
    · have hma := (hA'_closed x ha).1
      simp [f, ha, hma, μ_A.prop x]
    · by_cases hb : x ∈ B'
      · have hmb := (hB'_closed x hb).1
        have hmb_notA : μ_B.val x ∉ A' := fun h ↦ hdisj_AB _ h hmb
        simp [f, ha, hb, hmb, hmb_notA, μ_B.prop x]
      · by_cases hc : x ∈ C'
        · have hmc := (hC'_closed x hc).1
          have hmc_notA : c.μ₁.val x ∉ A' := fun h ↦ hdisj_AC _ h hmc
          have hmc_notB : c.μ₁.val x ∉ B' := fun h ↦ hdisj_BC _ h hmc
          simp [f, ha, hb, hc, hmc, hmc_notA, hmc_notB, c.μ₁.prop x]
        · simp [f, ha, hb, hc]
  let S4 := (((c.R.erase v₁).erase v₂).erase z₀).erase x₀
  have hS4_iff : ∀ x, x ∈ S4 ↔ x ∈ A' ∨ x ∈ B' ∨ x ∈ C' := by
    intro x
    constructor
    · intro hx
      have h4 := Finset.ne_of_mem_erase hx
      have h3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      have hxR := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      by_cases hxS₁ : x ∈ S₁
      · exact Or.inl (Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h3, hxS₁⟩⟩)
      · by_cases hxS₂ : x ∈ S₂
        · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h4, hxS₂⟩⟩))
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hxR, by simp [hxS₁, hxS₂]⟩))
    · rintro (ha | hb | hc)
      · rcases Finset.mem_erase.mp ha with ⟨h1, ha2⟩
        rcases Finset.mem_erase.mp ha2 with ⟨h3, hxS₁⟩
        exact Finset.mem_erase.mpr ⟨ne_S x hxS₁ x₀ hx₀,
          Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨ne_S x hxS₁ v₂ hv₂,
            Finset.mem_erase.mpr ⟨h1, hS₁_sub hxS₁⟩⟩⟩⟩
      · rcases Finset.mem_erase.mp hb with ⟨h2, hb2⟩
        rcases Finset.mem_erase.mp hb2 with ⟨h4, hxS₂⟩
        exact Finset.mem_erase.mpr ⟨h4,
          Finset.mem_erase.mpr ⟨(ne_S z₀ hz₀ x hxS₂).symm, Finset.mem_erase.mpr ⟨h2,
            Finset.mem_erase.mpr ⟨(ne_S v₁ hv₁ x hxS₂).symm, hS₂_sub hxS₂⟩⟩⟩⟩
      · rcases Finset.mem_sdiff.mp hc with ⟨hxR, hx_not⟩
        have hnot1 : x ∉ S₁ := fun h ↦ hx_not (Finset.mem_union_left _ h)
        have hnot2 : x ∉ S₂ := fun h ↦ hx_not (Finset.mem_union_right _ h)
        exact Finset.mem_erase.mpr ⟨fun h ↦ hnot2 (h ▸ hx₀),
          Finset.mem_erase.mpr ⟨fun h ↦ hnot1 (h ▸ hz₀), Finset.mem_erase.mpr ⟨fun h ↦ hnot2 (h ▸ hv₂),
            Finset.mem_erase.mpr ⟨fun h ↦ hnot1 (h ▸ hv₁), hxR⟩⟩⟩⟩
  refine ⟨hv₁R, hv₂R, hz₀R, hx₀R, ne_S v₁ hv₁ v₂ hv₂, hzv₁.symm, ne_S v₁ hv₁ x₀ hx₀,
    (ne_S z₀ hz₀ v₂ hv₂).symm, hxv₂.symm, ne_S z₀ hz₀ x₀ hx₀,
    ⟨hf_inv.toPerm f, fun x ↦ by simpa using hf_inv x⟩, ?_, ?_⟩
  · intro x hx
    rw [Function.Involutive.coe_toPerm]
    have hnot := mt (hS4_iff x).mpr hx
    push Not at hnot
    rcases hnot with ⟨hna, hnb, hnc⟩
    simp only [f, hna, hnb, hnc, ↓reduceIte]
  · intro x hx
    rw [Function.Involutive.coe_toPerm]
    by_cases ha : x ∈ A'
    · obtain ⟨hma, hk⟩ := hA'_closed x ha
      simp only [f, ha, ↓reduceIte]
      exact ⟨(hS4_iff _).mpr (Or.inl hma), hk⟩
    · by_cases hb : x ∈ B'
      · obtain ⟨hmb, hk⟩ := hB'_closed x hb
        simp only [f, ha, hb, ↓reduceIte]
        exact ⟨(hS4_iff _).mpr (Or.inr (Or.inl hmb)), hk⟩
      · have hc : x ∈ C' := ((hS4_iff x).mp hx).resolve_left ha |>.resolve_left hb
        obtain ⟨hmc, hk⟩ := hC'_closed x hc
        simp only [f, ha, hb, hc, ↓reduceIte]
        exact ⟨(hS4_iff _).mpr (Or.inr (Or.inr hmc)), hk⟩

/-! ### 3. Cross-Augmenting Exclusion, `no_good_edge_UR`, and `E_hI3` (Axiom 2) -/

lemma cross_aug_excl {u v r : Fin n} (hu : u ∈ c.U) (hv : v ∈ c.U) (huv : u ≠ v) (hr : r ∈ c.R)
    (hu_r : c.p.partnerRank u r ≤ k) (hr_u : c.p.partnerRank r u ≤ k) :
    ¬ (c.p.partnerRank v (c.μ₁.val r) ≤ k ∧ c.p.partnerRank (c.μ₁.val r) v ≤ k) := by
  rintro ⟨hv_rp, hrp_v⟩
  set r' := c.μ₁.val r
  have hr' : r' ∈ c.R := c.closed_R hr
  have hrr' : r ≠ r' := (c.mate_ne_self hr).symm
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
  have hgood' : ∀ x : Fin n, μ'.val x ≠ x → c.p.partnerRank x (μ'.val x) ≤ k := by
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

/-- **General Move 2 Master Lemma on `Exposable2 r r'`**: Given `Exposable2 r r'`, `u ∈ U` with
`r ∈ A u`, and `q ∈ (U.erase (winv u)).erase u`, builds `μ` leaving `s = winv u` single, matching
`u ↔ r` and `q ↔ r'`, keeping the `H_k` matching on `(R.erase r).erase r'`, and pairing the rest of `U`. -/
lemma move2_exposable_master {u r r' q : Fin n}
    (hexp : c.Exposable2 r r') (hu : u ∈ c.U) (hrA : r ∈ c.A u)
    (hq_mem : q ∈ (c.U.erase (c.winv u)).erase u) :
    ∃ (μ : Matching (Fin n)) (i j : Fin n),
      μ.val (c.winv u) = c.winv u ∧ μ.val u = r ∧ μ.val r = u ∧
      μ.val q = r' ∧ μ.val r' = q ∧
      (∀ v ∈ c.U, v ≠ c.winv u → μ.val v ≠ v) ∧
      ((i ∈ c.U ∧ i ≠ u) ∨ i = r ∨ i = r') ∧
      ((j ∈ c.U ∧ j ≠ u) ∨ j = r ∨ j = r') ∧
      IsKBlockingPair ⊤ c.p.partnerRank k μ i j := by
  obtain ⟨t, ht⟩ := c.even_R
  have hsum := c.card_RU
  have hge3 := c.card_U_ge_three
  rcases hexp with ⟨hrR, hr'R, hrr', μ_R, hfixR, hgoodR⟩
  have hur_lek : c.p.partnerRank u r ≤ k := (Finset.mem_filter.mp hrA).2
  set s := c.winv u
  have hsU : s ∈ c.U := c.winv_mem hu
  have hsu : s ≠ u := c.winv_ne_self hu
  have hq_ne_u : q ≠ u := Finset.ne_of_mem_erase hq_mem
  have hq_er1 : q ∈ c.U.erase s := Finset.mem_of_mem_erase hq_mem
  have hq_ne_s : q ≠ s := Finset.ne_of_mem_erase hq_er1
  have hqU : q ∈ c.U := Finset.mem_of_mem_erase hq_er1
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
  let μ_a := Matching.addTwoPairs u r q r' μ_rest hur hqr' hq_ne_u.symm hur' hqr.symm hrr' hfix4
  have hfb : ∀ x ∈ S_act, μ_R.val x = x := by
    intro x hx
    apply hfixR x
    intro hxR2
    have hxr' := Finset.ne_of_mem_erase hxR2
    have hxr := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxR2)
    have hxR := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxR2)
    simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hSr | rfl | rfl | rfl | rfl
    · exact c.ne_of_U_R (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))) hxR rfl
    · exact c.ne_of_U_R hu hxR rfl
    · exact hxr rfl
    · exact c.ne_of_U_R hqU hxR rfl
    · exact hxr' rfl
  have hfa : ∀ x ∉ S_act, μ_a.val x = x := by
    intro x hx
    simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases hx with ⟨hnS, h1, h2, h3, h4⟩
    rw [Matching.addTwoPairs_apply]
    simp [h1, h2, h3, h4, hfix_r x hnS]
  let μ := Matching.disjointComp S_act μ_R μ_a hfb hfa
  have hμs : μ.val s = s := by
    have hn : s ∉ S_act := by
      simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hSr ↦ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))) rfl,
        hsu, c.ne_of_U_R hsU hrR, hq_ne_s.symm, c.ne_of_U_R hsU hr'R⟩
    rw [Matching.disjointComp_apply_not_mem _ _ _ hfb hfa hn]
    exact hfixR s (fun hm ↦ c.ne_of_U_R hsU (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)) rfl)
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
  have hcand : ∀ x y : Fin n, IsKBlockingPair ⊤ c.p.partnerRank k μ x y →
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
          have hrk : c.p.partnerRank x (μ.val x) ≤ k := by
            rw [Matching.disjointComp_apply_not_mem _ _ _ hfb hfa hn]
            exact (hgoodR x (Finset.mem_erase.mpr ⟨hxr', Finset.mem_erase.mpr ⟨hxr, hxR⟩⟩)).2.2.1
          exact (c.p.not_isKBlockingPair_of_le μ hrk y hb).elim
    · by_cases hxu : x = u
      · subst hxu
        exact (c.p.not_isKBlockingPair_of_le μ (hμu ▸ hur_lek) y hb).elim
      · exact Or.inl ⟨hxU, hxu⟩
  exact ⟨μ, i, j, hμs, hμu, hμr, hμq, hμr', hmatched_U,
    hcand i j hblk, hcand j i hblk.symm, hblk⟩

lemma no_good_edge_UR {u r : Fin n} (hu : u ∈ c.U) (hr : r ∈ c.R) :
    ¬ (c.p.partnerRank u r ≤ k ∧ c.p.partnerRank r u ≤ k) := by
  rintro ⟨h1, h2⟩
  have hrA : r ∈ c.A u := Finset.mem_filter.mpr ⟨hr, h1⟩
  obtain ⟨μ, i, j, hμs, hμu, hμr, hμq, hμr', hmatched_U, hi_c, hj_c, hblk⟩ :=
    c.move2_exposable_master (c.exposable2_mate hr) hu hrA (c.w_mem_rem hu)
  have hnot_r : ∀ y, ¬ IsKBlockingPair ⊤ c.p.partnerRank k μ r y :=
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
  have hrr'_lt := c.partnerRank_lt_of_ne (hμr' ▸ hqr')
  have kill_U : ∀ v y : Fin n, v ∈ c.U → v ≠ u → ((y ∈ c.U ∧ y ≠ u) ∨ y = r') →
      IsKBlockingPair ⊤ c.p.partnerRank k μ v y → False := by
    intro v y hvU hvu hy_2 hb
    have hvy : v ≠ y := (SimpleGraph.top_adj _ _).1 hb.1
    have hnn := c.hn
    rcases hy_2 with ⟨hyU, hyu⟩ | rfl
    · by_cases hvs : v = s
      · subst hvs
        have hry := c.partnerRank_lt_of_ne (hmatched_U y hyU hvy.symm)
        rcases hb with ⟨_, _, hgs, hgy⟩
        rw [hμs, c.p.partnerRank_self] at hgs
        have hy_lek : c.p.partnerRank y s ≤ k := by omega
        have hs_gek1 : k + 1 ≤ c.p.partnerRank s y := by
          by_contra hlt; exact c.no_good_edge_in_U hsU hyU hvy ⟨by omega, hy_lek⟩
        exact hyu (((c.eq_w_iff s y).mp (by omega)).trans hws_eq)
      · by_cases hys : y = s
        · subst hys
          have hrv := c.partnerRank_lt_of_ne (hmatched_U v hvU hvy)
          rcases hb with ⟨_, _, hgv, hgs⟩
          rw [hμs, c.p.partnerRank_self] at hgs
          have hv_lek : c.p.partnerRank v s ≤ k := by omega
          have hs_gek1 : k + 1 ≤ c.p.partnerRank s v := by
            by_contra hlt; exact c.no_good_edge_in_U hsU hvU hvy.symm ⟨by omega, hv_lek⟩
          exact hvu (((c.eq_w_iff s v).mp (by omega)).trans hws_eq)
        · have hrv := c.partnerRank_lt_of_ne (hmatched_U v hvU hvs)
          have hry := c.partnerRank_lt_of_ne (hmatched_U y hyU hys)
          rcases hb with ⟨_, _, hgv, hgy⟩
          exact c.no_good_edge_in_U hvU hyU hvy ⟨by omega, by omega⟩
    · by_cases hvs : v = s
      · subst hvs
        rcases hb with ⟨_, _, hgs, hgr'⟩
        rw [hμs, c.p.partnerRank_self] at hgs
        have hr'_lek : c.p.partnerRank r' s ≤ k := by omega
        have hs_nek1 : c.p.partnerRank s r' ≠ k + 1 := fun hk1 ↦
          c.ne_of_U_R hu hr'R (hws_eq.symm.trans ((c.eq_w_iff s r').mp hk1).symm)
        have hs_lek : c.p.partnerRank s r' ≤ k := by omega
        exact c.cross_aug_excl hu hsU hvu.symm hr h1 h2 ⟨hs_lek, hr'_lek⟩
      · have hrv := c.partnerRank_lt_of_ne (hmatched_U v hvU hvs)
        rcases hb with ⟨_, _, hgv, hgr'⟩
        have hgv' : c.p.partnerRank v r' ≤ k := by omega
        have hgr'' : c.p.partnerRank r' v ≤ k := by omega
        exact c.cross_aug_excl hu hvU hvu.symm hr h1 h2 ⟨hgv', hgr''⟩
  rcases hi_2 with ⟨hiU, hiu⟩ | rfl
  · exact kill_U i j hiU hiu hj_2 hblk
  · rcases hj_2 with ⟨hjU, hju⟩ | rfl
    · exact kill_U j r' hjU hju (Or.inr rfl) hblk.symm
    · exact hij rfl

lemma not_isHkEdge_of_mem_U {u x : Fin n} (hu : u ∈ c.U) : ¬ c.IsHkEdge u x := by
  rintro ⟨hux, h1, h2⟩
  rcases c.mem_R_or_U x with hxR | hxU
  · exact c.no_good_edge_UR hu hxR ⟨h1, h2⟩
  · exact c.no_good_edge_in_U hu hxU hux ⟨h1, h2⟩

/-- **Axiom 2 (`E_hI3` — Move 2 on `Exposable2`)**: For any `Exposable2 r r'`, `u ∈ U` with
`r ∈ A u`, and `q ∈ U \ {winv u, u}`, `(r, r')` must `k`-block `(u ↔ r, q ↔ r')`. -/
lemma E_hI3 {u r r' q : Fin n} (hexp : c.Exposable2 r r') (hu : u ∈ c.U) (hrA : r ∈ c.A u)
    (hq_mem : q ∈ (c.U.erase (c.winv u)).erase u) :
    c.p.partnerRank r r' + k ≤ c.p.partnerRank r u ∧
    c.p.partnerRank r' r + k ≤ c.p.partnerRank r' q := by
  have hrR : r ∈ c.R := hexp.1
  have hr'R : r' ∈ c.R := hexp.2.1
  have hqU : q ∈ c.U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_mem)
  obtain ⟨μ, i, j, hμs, hμu, hμr, hμq, hμr', hmatched_U, hi_c, hj_c, hblk⟩ :=
    c.move2_exposable_master hexp hu hrA hq_mem
  set s := c.winv u
  have hsU : s ∈ c.U := c.winv_mem hu
  have hws_eq : c.w s = u := c.w_winv hu
  have hrr_lt := c.partnerRank_lt_of_ne (hμr ▸ c.ne_of_U_R hu hrR)
  have hrr'_lt := c.partnerRank_lt_of_ne (hμr' ▸ c.ne_of_U_R hqU hr'R)
  have no_U_endpoint : ∀ v y : Fin n, v ∈ c.U → v ≠ u →
      ((y ∈ c.U ∧ y ≠ u) ∨ y = r ∨ y = r') → IsKBlockingPair ⊤ c.p.partnerRank k μ v y → False := by
    intro v y hvU hvu hy_c hb
    have hvy : v ≠ y := (SimpleGraph.top_adj _ _).1 hb.1
    have hnn := c.hn
    rcases hy_c with ⟨hyU, hyu⟩ | hy_eq | hy_eq
    · by_cases hvs : v = s
      · subst hvs
        have hry := c.partnerRank_lt_of_ne (hmatched_U y hyU hvy.symm)
        rcases hb with ⟨_, _, hgs, hgy⟩
        rw [hμs, c.p.partnerRank_self] at hgs
        have hy_lek : c.p.partnerRank y s ≤ k := by omega
        have hs_gek1 : k + 1 ≤ c.p.partnerRank s y := by
          by_contra hlt; exact c.no_good_edge_in_U hsU hyU hvy ⟨by omega, hy_lek⟩
        exact hyu (((c.eq_w_iff s y).mp (by omega)).trans hws_eq)
      · by_cases hys : y = s
        · subst hys
          have hrv := c.partnerRank_lt_of_ne (hmatched_U v hvU hvy)
          rcases hb with ⟨_, _, hgv, hgs⟩
          rw [hμs, c.p.partnerRank_self] at hgs
          have hv_lek : c.p.partnerRank v s ≤ k := by omega
          have hs_gek1 : k + 1 ≤ c.p.partnerRank s v := by
            by_contra hlt; exact c.no_good_edge_in_U hsU hvU hvy.symm ⟨by omega, hv_lek⟩
          exact hvu (((c.eq_w_iff s v).mp (by omega)).trans hws_eq)
        · have hrv := c.partnerRank_lt_of_ne (hmatched_U v hvU hvs)
          have hry := c.partnerRank_lt_of_ne (hmatched_U y hyU hys)
          rcases hb with ⟨_, _, hgv, hgy⟩
          exact c.no_good_edge_in_U hvU hyU hvy ⟨by omega, by omega⟩
    · rw [hy_eq] at hb
      by_cases hvs : v = s
      · subst hvs
        rcases hb with ⟨_, _, hgs, hgr⟩
        rw [hμs, c.p.partnerRank_self] at hgs
        have hs_nek1 : c.p.partnerRank s r ≠ k + 1 := fun hk1 ↦
          c.ne_of_U_R hu hrR (hws_eq.symm.trans ((c.eq_w_iff s r).mp hk1).symm)
        exact c.no_good_edge_UR hsU hrR ⟨by omega, by omega⟩
      · have hrv := c.partnerRank_lt_of_ne (hmatched_U v hvU hvs)
        rcases hb with ⟨_, _, hgv, hgr⟩
        exact c.no_good_edge_UR hvU hrR ⟨by omega, by omega⟩
    · rw [hy_eq] at hb
      by_cases hvs : v = s
      · subst hvs
        rcases hb with ⟨_, _, hgs, hgr'⟩
        rw [hμs, c.p.partnerRank_self] at hgs
        have hs_nek1 : c.p.partnerRank s r' ≠ k + 1 := fun hk1 ↦
          c.ne_of_U_R hu hr'R (hws_eq.symm.trans ((c.eq_w_iff s r').mp hk1).symm)
        exact c.no_good_edge_UR hsU hr'R ⟨by omega, by omega⟩
      · have hrv := c.partnerRank_lt_of_ne (hmatched_U v hvU hvs)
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

/-! ### 4. Universal Single-`R` Helper, `E_hI4` (Axiom 3), and `Lemma A` (`E_Single_Move2/4`) -/

/-- Helper constructing a fixed-point-free matching on `U.erase u₀` that protects `c.w y` against
blocking with single `y ∈ R` (`partnerRank (w y) y + k > partnerRank (w y) (μ_U (w y))`). -/
lemma exists_protected_U_matching {u₀ y : Fin n} (hu₀ : u₀ ∈ c.U) (hyR : y ∈ c.R) :
    ∃ μ_U : Matching (Fin n),
      (∀ z ∉ c.U.erase u₀, μ_U.val z = z) ∧
      (∀ z ∈ c.U.erase u₀, μ_U.val z ∈ c.U.erase u₀ ∧ μ_U.val z ≠ z) ∧
      (c.w y ∈ c.U.erase u₀ →
        ¬ (c.p.partnerRank (c.w y) y + k ≤ c.p.partnerRank (c.w y) (μ_U.val (c.w y)))) := by
  obtain ⟨t, ht⟩ := c.even_R
  have hsum := c.card_RU
  have hge3 := c.card_U_ge_three
  set x_star := c.w y
  by_cases hxs_mem : x_star ∈ c.U.erase u₀
  · have hxstarU : x_star ∈ c.U := Finset.mem_of_mem_erase hxs_mem
    let partner : Fin n := if c.winv x_star = u₀ then c.w x_star else c.winv x_star
    have hp_mem : partner ∈ (c.U.erase u₀).erase x_star := by
      dsimp [partner]
      by_cases heq_w : c.winv x_star = u₀
      · simp only [heq_w, ↓reduceIte]
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨c.w_ne_self x_star, ?_, (c.move1a hxstarU).1⟩
        intro hws_s
        have h1 : x_star = c.w u₀ := by rw [← heq_w, c.w_winv hxstarU]
        rw [h1] at hws_s
        exact c.w_no_two_cycle hu₀ hws_s
      · simp only [heq_w, ↓reduceIte]
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨c.winv_ne_self hxstarU, heq_w, c.winv_mem hxstarU⟩
    have hp_ne_xs : partner ≠ x_star := Finset.ne_of_mem_erase hp_mem
    let S_r := ((c.U.erase u₀).erase x_star).erase partner
    have hev : S_r.card = 2 * ((c.U.card - 3) / 2) := by
      dsimp [S_r]
      rw [Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem hxs_mem,
        Finset.card_erase_of_mem hu₀]; omega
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
      · subst hz1; exact ⟨by simpa [μ_U] using Finset.mem_of_mem_erase hp_mem, by simpa [μ_U] using hp_ne_xs⟩
      · by_cases hz2 : z = partner
        · subst hz2; exact ⟨by simpa [μ_U] using hxs_mem, by simpa [μ_U] using hp_ne_xs.symm⟩
        · have hz3 : z ∈ S_r := Finset.mem_erase.mpr ⟨hz2, Finset.mem_erase.mpr ⟨hz1, hz⟩⟩
          rw [Matching.pairSingles_of_ne μ_r hp_ne_xs.symm _ _ hz1 hz2]
          obtain ⟨hm, hne⟩ := hmr z hz3
          exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm), hne⟩
    · intro _ hgain
      have hμxs : μ_U.val x_star = partner := by simp [μ_U]
      rw [hμxs] at hgain
      have hrk_winv1 : c.p.partnerRank x_star (c.winv x_star) = 1 := c.hrk_winv hxstarU
      have hy_ne_winv : y ≠ c.winv x_star := (c.ne_of_U_R (c.winv_mem hxstarU) hyR).symm
      have hrk_ne1 : c.p.partnerRank x_star y ≠ 1 := fun h1 ↦
        hy_ne_winv (c.p.partnerRank_injective x_star (h1.trans hrk_winv1.symm))
      have hpos := c.p.partnerRank_pos x_star y
      have hp_le : c.p.partnerRank x_star partner ≤ k + 1 := by
        dsimp [partner]
        by_cases heq_w : c.winv x_star = u₀
        · simp [heq_w, c.hrk_w x_star]
        · simp [heq_w, hrk_winv1]
      omega
  · have hev : (c.U.erase u₀).card = 2 * ((c.U.card - 1) / 2) := by
      rw [Finset.card_erase_of_mem hu₀]; omega
    obtain ⟨μ_U, hfr, hmr⟩ := exists_fixedPointFree_on_even _ (c.U.erase u₀) hev
    exact ⟨μ_U, hfr, hmr, fun h ↦ (hxs_mem h).elim⟩

/-- **Axiom 3 (`E_hI4` — Move 3 on `Exposable2`)**: For any `Exposable2 a z` and `s ∈ U` with
`partnerRank z s ≤ k`, we have `partnerRank a s = k + 1` and `a ∈ A s`. -/
lemma E_hI4 {a z s : Fin n} (hexp : c.Exposable2 a z) (hsU : s ∈ c.U)
    (hzs_lek : c.p.partnerRank z s ≤ k) :
    c.p.partnerRank a s = k + 1 ∧ a ∈ c.A s := by
  rcases hexp with ⟨haR, hzR, haz, μ_R, hfixR, hgoodR⟩
  have hzs_ne : z ≠ s := (c.ne_of_U_R hsU hzR).symm
  have has_ne : a ≠ s := (c.ne_of_U_R hsU haR).symm
  obtain ⟨μ_U, hfrU, hmrU, hno_xstar⟩ := c.exists_protected_U_matching hsU haR
  let S_act : Finset (Fin n) := (c.U.erase s) ∪ {z, s, a}
  have hz_not_Ue : z ∉ c.U.erase s := fun h ↦ c.ne_of_U_R (Finset.mem_of_mem_erase h) hzR rfl
  have hs_not_Ue : s ∉ c.U.erase s := Finset.notMem_erase s _
  have ha_not_Ue : a ∉ c.U.erase s := fun h ↦ c.ne_of_U_R (Finset.mem_of_mem_erase h) haR rfl
  let μ_f := μ_U.pairSingles hzs_ne (hfrU z hz_not_Ue) (hfrU s hs_not_Ue)
  have hfb : ∀ w' ∈ S_act, μ_R.val w' = w' := by
    intro w' hw'
    apply hfixR w'
    intro hm
    have hw'z := Finset.ne_of_mem_erase hm
    have hw'a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    have hw'R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
    simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with hUe | rfl | rfl | rfl
    · exact c.ne_of_U_R (Finset.mem_of_mem_erase hUe) hw'R rfl
    · exact hw'z rfl
    · exact c.ne_of_U_R hsU hw'R rfl
    · exact hw'a rfl
  have hff : ∀ w' ∉ S_act, μ_f.val w' = w' := by
    intro w' hw'
    simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rcases hw' with ⟨hnU, h1, h2, _⟩
    rw [Matching.pairSingles_of_ne μ_U hzs_ne _ _ h1 h2]
    exact hfrU w' hnU
  let μ := Matching.disjointComp S_act μ_R μ_f hfb hff
  have hμz : μ.val z = s := by
    have hm : z ∈ S_act := by simp [S_act]
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hff hm]; simp [μ_f]
  have hμs : μ.val s = z := by simpa [hμz] using μ.prop z
  have hμa : μ.val a = a := by
    have hm : a ∈ S_act := by simp [S_act]
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hff hm,
      Matching.pairSingles_of_ne μ_U hzs_ne _ _ haz has_ne]
    exact hfrU a ha_not_Ue
  have hμ_Ue : ∀ v ∈ c.U.erase s, μ.val v = μ_U.val v := by
    intro v hv
    have hm : v ∈ S_act := Finset.mem_union_left _ hv
    have nvz : v ≠ z := c.ne_of_U_R (Finset.mem_of_mem_erase hv) hzR
    have nvs : v ≠ s := Finset.ne_of_mem_erase hv
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hff hm,
      Matching.pairSingles_of_ne μ_U hzs_ne _ _ nvz nvs]
  have hnot := c.hno_stable μ
  rw [IsKStable, not_and_or] at hnot
  have hblk_ex := hnot.resolve_left (fun h ↦ h (isAcceptable_top μ))
  push Not at hblk_ex
  obtain ⟨i, j, hblk⟩ := hblk_ex
  have hcand : ∀ p₁ p₂ : Fin n, IsKBlockingPair ⊤ c.p.partnerRank k μ p₁ p₂ → p₁ ∈ c.U ∨ p₁ = a := by
    intro p₁ p₂ hb
    rcases c.mem_R_or_U p₁ with hpR | hpU
    · by_cases hpz : p₁ = z
      · subst hpz; exact (c.p.not_isKBlockingPair_of_le μ (hμz ▸ hzs_lek) p₂ hb).elim
      · by_cases hpa : p₁ = a
        · exact Or.inr hpa
        · have hn : p₁ ∉ S_act := by
            simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun hUe ↦ c.ne_of_U_R (Finset.mem_of_mem_erase hUe) hpR rfl,
              hpz, (c.ne_of_U_R hsU hpR).symm, hpa⟩
          have hrk : c.p.partnerRank p₁ (μ.val p₁) ≤ k := by
            rw [Matching.disjointComp_apply_not_mem _ _ _ hfb hff hn]
            exact (hgoodR p₁ (Finset.mem_erase.mpr ⟨hpz, Finset.mem_erase.mpr ⟨hpa, hpR⟩⟩)).2.2.1
          exact (c.p.not_isKBlockingPair_of_le μ hrk p₂ hb).elim
    · exact Or.inl hpU
  have hno_Ue : ∀ v ∈ c.U.erase s, ∀ b : Fin n, ¬ IsKBlockingPair ⊤ c.p.partnerRank k μ v b := by
    intro v hv b hb
    have hvU : v ∈ c.U := Finset.mem_of_mem_erase hv
    have hvb : v ≠ b := (SimpleGraph.top_adj _ _).1 hb.1
    have hrv_lt := c.partnerRank_lt_of_ne (show μ.val v ≠ v by rw [hμ_Ue v hv]; exact (hmrU v hv).2)
    rcases hcand b v hb.symm with hbU | hb_eq
    · have hrb_lt : c.p.partnerRank b (μ.val b) < 2 * k + 1 := by
        by_cases hbs : b = s
        · subst hbs; exact c.partnerRank_lt_of_ne (hμs ▸ hzs_ne)
        · have hb_er : b ∈ c.U.erase s := Finset.mem_erase.mpr ⟨hbs, hbU⟩
          exact c.partnerRank_lt_of_ne (show μ.val b ≠ b by rw [hμ_Ue b hb_er]; exact (hmrU b hb_er).2)
      rcases hb with ⟨_, _, hgv, hgb⟩
      exact c.no_good_edge_in_U hvU hbU hvb ⟨by omega, by omega⟩
    · rw [hb_eq] at hb
      rcases hb with ⟨_, _, hgv, hga⟩
      have hnn := c.hn
      rw [hμa, c.p.partnerRank_self] at hga
      have hv_lek : c.p.partnerRank v a ≤ k := by omega
      have ha_gek1 : k + 1 ≤ c.p.partnerRank a v := by
        by_contra hlt; exact c.no_good_edge_UR hvU haR ⟨hv_lek, by omega⟩
      have hv_eq : v = c.w a := (c.eq_w_iff a v).mp (by omega)
      subst hv_eq
      rw [hμ_Ue (c.w a) hv] at hgv
      exact hno_xstar hv hgv
  have hi_sa : i = s ∨ i = a := by
    rcases hcand i j hblk with hiU | hi_eq
    · by_cases his : i = s
      · exact Or.inl his
      · exact (hno_Ue i (Finset.mem_erase.mpr ⟨his, hiU⟩) j hblk).elim
    · exact Or.inr hi_eq
  have hj_sa : j = s ∨ j = a := by
    rcases hcand j i hblk.symm with hjU | hj_eq
    · by_cases hjs : j = s
      · exact Or.inl hjs
      · exact (hno_Ue j (Finset.mem_erase.mpr ⟨hjs, hjU⟩) i hblk.symm).elim
    · exact Or.inr hj_eq
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hblk.1
  have hrs_lt := c.partnerRank_lt_of_ne (hμs ▸ hzs_ne)
  have hblk_sa : IsKBlockingPair ⊤ c.p.partnerRank k μ s a := by
    rcases hi_sa with hi_eq | hi_eq <;> rcases hj_sa with hj_eq | hj_eq
    · exact (hij (hi_eq.trans hj_eq.symm)).elim
    · rwa [hi_eq, hj_eq] at hblk
    · rw [hi_eq, hj_eq] at hblk; exact hblk.symm
    · exact (hij (hi_eq.trans hj_eq.symm)).elim
  rcases hblk_sa with ⟨_, _, hgs, hga⟩
  have hnn := c.hn
  rw [hμa, c.p.partnerRank_self] at hga
  have hs_lek : c.p.partnerRank s a ≤ k := by omega
  have ha_gek1 : k + 1 ≤ c.p.partnerRank a s := by
    by_contra hlt; exact c.no_good_edge_UR hsU haR ⟨hs_lek, by omega⟩
  exact ⟨by omega, Finset.mem_filter.mpr ⟨haR, hs_lek⟩⟩

/-- **Lemma A (`exists_red_block_of_R0_single` — Master 1-Bridge Single-`R₀` Reduction)**:
Given `s_R ∈ R` with `∀ u ∈ U, k < partnerRank s_R u` (`¬ hasU s_R`), `b₀ ∈ R \ {s_R}`,
`u₀ ∈ U \ {w s_R}`, and *any* fixed-point-free matching `μ_R` on `(R.erase b₀).erase s_R`,
there is a `k`-blocking pair `(i, j)` entirely inside `c.R` for the surgical matching leaving
`s_R` single, pairing `b₀ ↔ u₀`, and applying `μ_R` on `(R.erase b₀).erase s_R`. -/
lemma exists_red_block_of_R0_single {s_R b₀ u₀ : Fin n}
    (hsR : s_R ∈ c.R) (hno_hasU : ∀ u ∈ c.U, k < c.p.partnerRank s_R u)
    (hb₀ : b₀ ∈ c.R) (hb₀_ne : b₀ ≠ s_R)
    (hu₀ : u₀ ∈ c.U) (hu₀_ne : u₀ ≠ c.w s_R)
    (μ_R : Matching (Fin n))
    (hfixR : ∀ x ∉ (c.R.erase b₀).erase s_R, μ_R.val x = x)
    (hmemR : ∀ x ∈ (c.R.erase b₀).erase s_R,
      μ_R.val x ∈ (c.R.erase b₀).erase s_R ∧ μ_R.val x ≠ x) :
    ∃ (μ : Matching (Fin n)) (i j : Fin n),
      μ.val s_R = s_R ∧ μ.val b₀ = u₀ ∧ μ.val u₀ = b₀ ∧
      (∀ x ∈ (c.R.erase b₀).erase s_R, μ.val x = μ_R.val x) ∧
      i ∈ c.R ∧ j ∈ c.R ∧ IsKBlockingPair ⊤ c.p.partnerRank k μ i j := by
  have hb₀_u₀ : b₀ ≠ u₀ := (c.ne_of_U_R hu₀ hb₀).symm
  have hsR_u₀ : s_R ≠ u₀ := (c.ne_of_U_R hu₀ hsR).symm
  obtain ⟨μ_U, hfrU, hmrU, hno_xstar⟩ := c.exists_protected_U_matching hu₀ hsR
  let S_act : Finset (Fin n) := (c.U.erase u₀) ∪ {b₀, u₀, s_R}
  have hb₀_not_Ue : b₀ ∉ c.U.erase u₀ := fun h ↦ c.ne_of_U_R (Finset.mem_of_mem_erase h) hb₀ rfl
  have hu₀_not_Ue : u₀ ∉ c.U.erase u₀ := Finset.notMem_erase u₀ _
  have hsR_not_Ue : s_R ∉ c.U.erase u₀ := fun h ↦ c.ne_of_U_R (Finset.mem_of_mem_erase h) hsR rfl
  let μ_f := μ_U.pairSingles hb₀_u₀ (hfrU b₀ hb₀_not_Ue) (hfrU u₀ hu₀_not_Ue)
  have hfb : ∀ w' ∈ S_act, μ_R.val w' = w' := by
    intro w' hw'
    apply hfixR w'
    intro hm
    have hw's := Finset.ne_of_mem_erase hm
    have hw'b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    have hw'R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
    simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with hUe | rfl | rfl | rfl
    · exact c.ne_of_U_R (Finset.mem_of_mem_erase hUe) hw'R rfl
    · exact hw'b rfl
    · exact c.ne_of_U_R hu₀ hw'R rfl
    · exact hw's rfl
  have hff : ∀ w' ∉ S_act, μ_f.val w' = w' := by
    intro w' hw'
    simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rcases hw' with ⟨hnU, h1, h2, _⟩
    rw [Matching.pairSingles_of_ne μ_U hb₀_u₀ _ _ h1 h2]
    exact hfrU w' hnU
  let μ := Matching.disjointComp S_act μ_R μ_f hfb hff
  have hμb₀ : μ.val b₀ = u₀ := by
    have hm : b₀ ∈ S_act := by simp [S_act]
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hff hm]; simp [μ_f]
  have hμu₀ : μ.val u₀ = b₀ := by simpa [hμb₀] using μ.prop b₀
  have hμsR : μ.val s_R = s_R := by
    have hm : s_R ∈ S_act := by simp [S_act]
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hff hm,
      Matching.pairSingles_of_ne μ_U hb₀_u₀ _ _ hb₀_ne.symm hsR_u₀]
    exact hfrU s_R hsR_not_Ue
  have hμ_Ue : ∀ v ∈ c.U.erase u₀, μ.val v = μ_U.val v := by
    intro v hv
    have hm : v ∈ S_act := Finset.mem_union_left _ hv
    have nvb : v ≠ b₀ := c.ne_of_U_R (Finset.mem_of_mem_erase hv) hb₀
    have nvu : v ≠ u₀ := Finset.ne_of_mem_erase hv
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hff hm,
      Matching.pairSingles_of_ne μ_U hb₀_u₀ _ _ nvb nvu]
  have hμ_Rrem : ∀ x ∈ (c.R.erase b₀).erase s_R, μ.val x = μ_R.val x := by
    intro x hx
    have hxs : x ≠ s_R := Finset.ne_of_mem_erase hx
    have hxb : x ≠ b₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hxR : x ∈ c.R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hn : x ∉ S_act := by
      simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hUe ↦ c.ne_of_U_R (Finset.mem_of_mem_erase hUe) hxR rfl,
        hxb, (c.ne_of_U_R hu₀ hxR).symm, hxs⟩
    exact Matching.disjointComp_apply_not_mem _ _ _ hfb hff hn
  have hmatched_ne_sR : ∀ y : Fin n, y ≠ s_R → μ.val y ≠ y := by
    intro y hys
    rcases c.mem_R_or_U y with hyR | hyU
    · by_cases hyb : y = b₀
      · subst hyb; rw [hμb₀]; exact hb₀_u₀.symm
      · have hm : y ∈ (c.R.erase b₀).erase s_R := Finset.mem_erase.mpr ⟨hys, Finset.mem_erase.mpr ⟨hyb, hyR⟩⟩
        rw [hμ_Rrem y hm]; exact (hmemR y hm).2
    · by_cases hyu : y = u₀
      · subst hyu; rw [hμu₀]; exact hb₀_u₀
      · have hm : y ∈ c.U.erase u₀ := Finset.mem_erase.mpr ⟨hyu, hyU⟩
        rw [hμ_Ue y hm]; exact (hmrU y hm).2
  have hnot := c.hno_stable μ
  rw [IsKStable, not_and_or] at hnot
  have hblk_ex := hnot.resolve_left (fun h ↦ h (isAcceptable_top μ))
  push Not at hblk_ex
  obtain ⟨i, j, hblk⟩ := hblk_ex
  have no_U_blk : ∀ v y : Fin n, v ∈ c.U → ¬ IsKBlockingPair ⊤ c.p.partnerRank k μ v y := by
    intro v y hvU hb
    have hvy : v ≠ y := (SimpleGraph.top_adj _ _).1 hb.1
    have hvs : v ≠ s_R := c.ne_of_U_R hvU hsR
    have hrv_lt := c.partnerRank_lt_of_ne (hmatched_ne_sR v hvs)
    by_cases hys : y = s_R
    · subst y
      rcases hb with ⟨_, _, hgv, hgs⟩
      have hnn := c.hn
      rw [hμsR, c.p.partnerRank_self] at hgs
      have hs_gt : k < c.p.partnerRank s_R v := hno_hasU v hvU
      have hv_eq : v = c.w s_R := (c.eq_w_iff s_R v).mp (by omega)
      subst hv_eq
      have hv_er : c.w s_R ∈ c.U.erase u₀ := Finset.mem_erase.mpr ⟨hu₀_ne.symm, hvU⟩
      rw [hμ_Ue (c.w s_R) hv_er] at hgv
      exact hno_xstar hv_er hgv
    · have hry_lt := c.partnerRank_lt_of_ne (hmatched_ne_sR y hys)
      rcases hb with ⟨_, _, hgv, hgy⟩
      exact c.not_isHkEdge_of_mem_U hvU ⟨hvy, by omega, by omega⟩
  have hiR : i ∈ c.R := (c.mem_R_or_U i).resolve_right (fun hiU ↦ (no_U_blk i j hiU hblk).elim)
  have hjR : j ∈ c.R := (c.mem_R_or_U j).resolve_right (fun hjU ↦ (no_U_blk j i hjU hblk.symm).elim)
  exact ⟨μ, i, j, hμsR, hμb₀, hμu₀, hμ_Rrem, hiR, hjR, hblk⟩

/-- **1-Bridge Specialization `E_Single_Move2`**: On `Exposable2 b₀ s_R` with `¬ hasU s_R`,
for every `u₀ ∈ U \ {w s_R}`, `(b₀, s_R)` must `k`-block `(b₀ ↔ u₀, s_R` single`)`. -/
lemma E_Single_Move2 {b₀ s_R u₀ : Fin n}
    (hexp : c.Exposable2 b₀ s_R)
    (hno_hasU : ∀ u ∈ c.U, k < c.p.partnerRank s_R u)
    (hu₀ : u₀ ∈ c.U) (hu₀_ne : u₀ ≠ c.w s_R) :
    c.p.partnerRank b₀ s_R + k ≤ c.p.partnerRank b₀ u₀ ∧
    c.p.partnerRank s_R b₀ ≤ k + 1 := by
  rcases hexp with ⟨hb₀, hsR, hb₀_ne, μ_R, hfixR, hgoodR⟩
  have hmemR : ∀ x ∈ (c.R.erase b₀).erase s_R, μ_R.val x ∈ (c.R.erase b₀).erase s_R ∧ μ_R.val x ≠ x :=
    fun x hx ↦ ⟨(hgoodR x hx).1, (hgoodR x hx).2.1.symm⟩
  obtain ⟨μ, i, j, hμsR, hμb₀, _, hμ_Rrem, hiR, hjR, hblk⟩ :=
    c.exists_red_block_of_R0_single hsR hno_hasU hb₀ hb₀_ne hu₀ hu₀_ne μ_R hfixR hmemR
  have hcand : ∀ x y : Fin n, x ∈ c.R → IsKBlockingPair ⊤ c.p.partnerRank k μ x y → x = b₀ ∨ x = s_R := by
    intro x y hxR hb
    by_cases hxb : x = b₀
    · exact Or.inl hxb
    · by_cases hxs : x = s_R
      · exact Or.inr hxs
      · have hm : x ∈ (c.R.erase b₀).erase s_R := Finset.mem_erase.mpr ⟨hxs, Finset.mem_erase.mpr ⟨hxb, hxR⟩⟩
        have hrk : c.p.partnerRank x (μ.val x) ≤ k := by
          rw [hμ_Rrem x hm]; exact (hgoodR x hm).2.2.1
        exact (c.p.not_isKBlockingPair_of_le μ hrk y hb).elim
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hblk.1
  have hnn := c.hn
  rcases hcand i j hiR hblk with rfl | rfl <;> rcases hcand j i hjR hblk.symm with rfl | rfl
  · exact (hij rfl).elim
  · rcases hblk with ⟨_, _, h1, h2⟩
    rw [hμb₀] at h1; rw [hμsR, c.p.partnerRank_self] at h2
    exact ⟨h1, by omega⟩
  · rcases hblk with ⟨_, _, h1, h2⟩
    rw [hμsR, c.p.partnerRank_self] at h1; rw [hμb₀] at h2
    exact ⟨h2, by omega⟩
  · exact (hij rfl).elim

/-- **1-Bridge Specialization `E_Single_Move4`**: On `Exposable4 b₀ s_R z₁ z₂` with `¬ hasU s_R`,
for every `u₀ ∈ U \ {w s_R}`, at least one of the 5 unmatched pairs in `{b₀, s_R, z₁, z₂}`
`k`-blocks `(b₀ ↔ u₀, s_R` single`, z₁ ↔ z₂)`. -/
lemma E_Single_Move4 {b₀ s_R z₁ z₂ u₀ : Fin n}
    (hexp : c.Exposable4 b₀ s_R z₁ z₂)
    (hno_hasU : ∀ u ∈ c.U, k < c.p.partnerRank s_R u)
    (hu₀ : u₀ ∈ c.U) (hu₀_ne : u₀ ≠ c.w s_R) :
    (c.p.partnerRank b₀ s_R + k ≤ c.p.partnerRank b₀ u₀ ∧ c.p.partnerRank s_R b₀ ≤ k + 1) ∨
    (c.p.partnerRank b₀ z₁ + k ≤ c.p.partnerRank b₀ u₀ ∧ c.p.partnerRank z₁ b₀ + k ≤ c.p.partnerRank z₁ z₂) ∨
    (c.p.partnerRank b₀ z₂ + k ≤ c.p.partnerRank b₀ u₀ ∧ c.p.partnerRank z₂ b₀ + k ≤ c.p.partnerRank z₂ z₁) ∨
    (c.p.partnerRank z₁ s_R + k ≤ c.p.partnerRank z₁ z₂ ∧ c.p.partnerRank s_R z₁ ≤ k + 1) ∨
    (c.p.partnerRank z₂ s_R + k ≤ c.p.partnerRank z₂ z₁ ∧ c.p.partnerRank s_R z₂ ≤ k + 1) := by
  rcases hexp with ⟨hb₀, hsR, hz₁, hz₂, nbs, nb1, nb2, ns1, ns2, n12, μ_4, hfix4, hgood4⟩
  let S4 := (((c.R.erase b₀).erase s_R).erase z₁).erase z₂
  have hz₁_not4 : z₁ ∉ S4 := by simp [S4]
  have hz₂_not4 : z₂ ∉ S4 := by simp [S4]
  let μ_R := μ_4.pairSingles n12 (hfix4 z₁ hz₁_not4) (hfix4 z₂ hz₂_not4)
  have hfixR : ∀ x ∉ (c.R.erase b₀).erase s_R, μ_R.val x = x := by
    intro x hx
    have hxz₁ : x ≠ z₁ := fun h ↦ hx (h ▸ Finset.mem_erase.mpr ⟨ns1.symm, Finset.mem_erase.mpr ⟨nb1.symm, hz₁⟩⟩)
    have hxz₂ : x ≠ z₂ := fun h ↦ hx (h ▸ Finset.mem_erase.mpr ⟨ns2.symm, Finset.mem_erase.mpr ⟨nb2.symm, hz₂⟩⟩)
    rw [Matching.pairSingles_of_ne μ_4 n12 _ _ hxz₁ hxz₂]
    exact hfix4 x (fun hs4 ↦ hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs4)))
  have hmemR : ∀ x ∈ (c.R.erase b₀).erase s_R, μ_R.val x ∈ (c.R.erase b₀).erase s_R ∧ μ_R.val x ≠ x := by
    intro x hx
    by_cases hx1 : x = z₁
    · subst hx1
      exact ⟨by simpa [μ_R] using Finset.mem_erase.mpr ⟨ns2.symm, Finset.mem_erase.mpr ⟨nb2.symm, hz₂⟩⟩,
        by simpa [μ_R] using n12.symm⟩
    · by_cases hx2 : x = z₂
      · subst hx2
        exact ⟨by simpa [μ_R] using Finset.mem_erase.mpr ⟨ns1.symm, Finset.mem_erase.mpr ⟨nb1.symm, hz₁⟩⟩,
          by simpa [μ_R] using n12⟩
      · rw [Matching.pairSingles_of_ne μ_4 n12 _ _ hx1 hx2]
        have hs4 : x ∈ S4 := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩
        obtain ⟨hm4, hk4⟩ := hgood4 x hs4
        exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm4), hk4.1.symm⟩
  obtain ⟨μ, i, j, hμsR, hμb₀, _, hμ_Rrem, hiR, hjR, hblk⟩ :=
    c.exists_red_block_of_R0_single hsR hno_hasU hb₀ nbs hu₀ hu₀_ne μ_R hfixR hmemR
  have hμz₁ : μ.val z₁ = z₂ := by
    rw [hμ_Rrem z₁ (Finset.mem_erase.mpr ⟨ns1.symm, Finset.mem_erase.mpr ⟨nb1.symm, hz₁⟩⟩)]
    simp [μ_R]
  have hμz₂ : μ.val z₂ = z₁ := by simpa [hμz₁] using μ.prop z₁
  have hcand : ∀ x y : Fin n, x ∈ c.R → IsKBlockingPair ⊤ c.p.partnerRank k μ x y →
      x = b₀ ∨ x = s_R ∨ x = z₁ ∨ x = z₂ := by
    intro x y hxR hb
    by_cases hxb : x = b₀
    · exact Or.inl hxb
    · by_cases hxs : x = s_R
      · exact Or.inr (Or.inl hxs)
      · by_cases hx1 : x = z₁
        · exact Or.inr (Or.inr (Or.inl hx1))
        · by_cases hx2 : x = z₂
          · exact Or.inr (Or.inr (Or.inr hx2))
          · have hm2 : x ∈ (c.R.erase b₀).erase s_R := Finset.mem_erase.mpr ⟨hxs, Finset.mem_erase.mpr ⟨hxb, hxR⟩⟩
            have hs4 : x ∈ S4 := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hm2⟩⟩
            have hrk : c.p.partnerRank x (μ.val x) ≤ k := by
              rw [hμ_Rrem x hm2, Matching.pairSingles_of_ne μ_4 n12 _ _ hx1 hx2]
              exact (hgood4 x hs4).2.2.1
            exact (c.p.not_isKBlockingPair_of_le μ hrk y hb).elim
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hblk.1
  have hnot_m : μ.val i ≠ j := hblk.2.1
  have hnn := c.hn
  rcases hcand i j hiR hblk with rfl | rfl | rfl | rfl <;>
    rcases hcand j i hjR hblk.symm with rfl | rfl | rfl | rfl
  · exact (hij rfl).elim
  · left; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμb₀] at h1; rw [hμsR, c.p.partnerRank_self] at h2; exact ⟨h1, by omega⟩
  · right; left; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμb₀] at h1; rw [hμz₁] at h2; exact ⟨h1, h2⟩
  · right; right; left; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμb₀] at h1; rw [hμz₂] at h2; exact ⟨h1, h2⟩
  · left; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμsR, c.p.partnerRank_self] at h1; rw [hμb₀] at h2; exact ⟨h2, by omega⟩
  · exact (hij rfl).elim
  · right; right; right; left; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμsR, c.p.partnerRank_self] at h1; rw [hμz₁] at h2; exact ⟨h2, by omega⟩
  · right; right; right; right; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμsR, c.p.partnerRank_self] at h1; rw [hμz₂] at h2; exact ⟨h2, by omega⟩
  · right; left; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμz₁] at h1; rw [hμb₀] at h2; exact ⟨h2, h1⟩
  · right; right; right; left; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμz₁] at h1; rw [hμsR, c.p.partnerRank_self] at h2; exact ⟨h1, by omega⟩
  · exact (hij rfl).elim
  · exact (hnot_m hμz₁).elim
  · right; right; left; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμz₂] at h1; rw [hμb₀] at h2; exact ⟨h2, h1⟩
  · right; right; right; right; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμz₂] at h1; rw [hμsR, c.p.partnerRank_self] at h2; exact ⟨h1, by omega⟩
  · exact (hnot_m hμz₂).elim
  · exact (hij rfl).elim

/-! ### 5. Axiom 4 (`E_Move4` — 2-Bridge Move 4 on `Exposable4`) -/

/-- **Axiom 4 (`E_Move4` — 2-Bridge Move 4 on `Exposable4`)**: Given `Exposable4 z₁ a₁ z₂ a₂` with
`partnerRank z₁ z₂ ≤ k`, `u ∈ U` with `a₁ ∈ A u`, and `q ∈ U \ {winv u, u}`, at least one of the
three pairs in `{z₂, a₁, a₂}` `k`-blocks `(z₁ ↔ z₂, u ↔ a₁, q ↔ a₂)`. -/
lemma E_Move4 {z₁ a₁ z₂ a₂ u q : Fin n}
    (hexp : c.Exposable4 z₁ a₁ z₂ a₂)
    (hr12 : c.p.partnerRank z₁ z₂ ≤ k)
    (hu : u ∈ c.U) (ha₁A : a₁ ∈ c.A u)
    (hq_mem : q ∈ (c.U.erase (c.winv u)).erase u) :
    (c.p.partnerRank z₂ a₁ + k ≤ c.p.partnerRank z₂ z₁ ∧
      c.p.partnerRank a₁ z₂ + k ≤ c.p.partnerRank a₁ u) ∨
    (c.p.partnerRank z₂ a₂ + k ≤ c.p.partnerRank z₂ z₁ ∧
      c.p.partnerRank a₂ z₂ + k ≤ c.p.partnerRank a₂ q) ∨
    (c.p.partnerRank a₁ a₂ + k ≤ c.p.partnerRank a₁ u ∧
      c.p.partnerRank a₂ a₁ + k ≤ c.p.partnerRank a₂ q) := by
  rcases hexp with ⟨hz₁, ha₁, hz₂, ha₂, n1a1, n12, n1a2, na12, na1a2, n2a2, μ_4, hfix4, hgood4⟩
  let S4 := (((c.R.erase z₁).erase a₁).erase z₂).erase a₂
  have hz₁_not4 : z₁ ∉ S4 := by simp [S4]
  have hz₂_not4 : z₂ ∉ S4 := by simp [S4]
  let μ_R2 := μ_4.pairSingles n12 (hfix4 z₁ hz₁_not4) (hfix4 z₂ hz₂_not4)
  -- Build `(u ↔ a₁, q ↔ a₂)` on top of `μ_R2` via the exact `move2_exposable_master` pattern!
  obtain ⟨t, ht⟩ := c.even_R
  have hsum := c.card_RU
  have hge3 := c.card_U_ge_three
  have hua₁_lek : c.p.partnerRank u a₁ ≤ k := (Finset.mem_filter.mp ha₁A).2
  set s := c.winv u
  have hsU : s ∈ c.U := c.winv_mem hu
  have hsu : s ≠ u := c.winv_ne_self hu
  have hq_ne_u : q ≠ u := Finset.ne_of_mem_erase hq_mem
  have hq_er1 : q ∈ c.U.erase s := Finset.mem_of_mem_erase hq_mem
  have hq_ne_s : q ≠ s := Finset.ne_of_mem_erase hq_er1
  have hqU : q ∈ c.U := Finset.mem_of_mem_erase hq_er1
  have hua₁ : u ≠ a₁ := c.ne_of_U_R hu ha₁
  have hua₂ : u ≠ a₂ := c.ne_of_U_R hu ha₂
  have hqa₁ : q ≠ a₁ := c.ne_of_U_R hqU ha₁
  have hqa₂ : q ≠ a₂ := c.ne_of_U_R hqU ha₂
  let S_rest := ((c.U.erase s).erase u).erase q
  have hu_er : u ∈ c.U.erase s := Finset.mem_erase.mpr ⟨hsu.symm, hu⟩
  have heven : S_rest.card = 2 * ((c.U.card - 3) / 2) := by
    dsimp [S_rest]
    rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem hu_er,
      Finset.card_erase_of_mem hsU]; omega
  obtain ⟨μ_rest, hfix_r, hmem_r⟩ := exists_fixedPointFree_on_even _ S_rest heven
  have hfix_4u : ∀ z, (z = u ∨ z = a₁ ∨ z = q ∨ z = a₂) → μ_rest.val z = z := by
    intro z hz
    apply hfix_r z
    intro hSr
    have hzU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))
    have hzq := Finset.ne_of_mem_erase hSr
    have hzu := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hSr)
    rcases hz with rfl | rfl | rfl | rfl
    · exact hzu rfl
    · exact c.ne_of_U_R hzU ha₁ rfl
    · exact hzq rfl
    · exact c.ne_of_U_R hzU ha₂ rfl
  let S_act : Finset (Fin n) := S_rest ∪ {u, a₁, q, a₂}
  let μ_a := Matching.addTwoPairs u a₁ q a₂ μ_rest hua₁ hqa₂ hq_ne_u.symm hua₂ hqa₁.symm na1a2 hfix_4u
  have hfb : ∀ x ∈ S_act, μ_R2.val x = x := by
    intro x hx
    have hxz₁ : x ≠ z₁ := by
      simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hSr | rfl | rfl | rfl | rfl
      · exact c.ne_of_U_R (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))) hz₁
      · exact c.ne_of_U_R hu hz₁
      · exact n1a1.symm
      · exact c.ne_of_U_R hqU hz₁
      · exact n1a2.symm
    have hxz₂ : x ≠ z₂ := by
      simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hSr | rfl | rfl | rfl | rfl
      · exact c.ne_of_U_R (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))) hz₂
      · exact c.ne_of_U_R hu hz₂
      · exact na12
      · exact c.ne_of_U_R hqU hz₂
      · exact n2a2.symm
    rw [Matching.pairSingles_of_ne μ_4 n12 _ _ hxz₁ hxz₂]
    apply hfix4 x
    intro hs4
    have hxa₂ := Finset.ne_of_mem_erase hs4
    have hxa₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs4))
    have hxR := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs4)))
    simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hSr | rfl | rfl | rfl | rfl
    · exact c.ne_of_U_R (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))) hxR rfl
    · exact c.ne_of_U_R hu hxR rfl
    · exact hxa₁ rfl
    · exact c.ne_of_U_R hqU hxR rfl
    · exact hxa₂ rfl
  have hfa : ∀ x ∉ S_act, μ_a.val x = x := by
    intro x hx
    simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases hx with ⟨hnS, h1, h2, h3, h4⟩
    rw [Matching.addTwoPairs_apply]
    simp [h1, h2, h3, h4, hfix_r x hnS]
  let μ := Matching.disjointComp S_act μ_R2 μ_a hfb hfa
  have hμs : μ.val s = s := by
    have hn : s ∉ S_act := by
      simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hSr ↦ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))) rfl,
        hsu, c.ne_of_U_R hsU ha₁, hq_ne_s.symm, c.ne_of_U_R hsU ha₂⟩
    rw [Matching.disjointComp_apply_not_mem _ _ _ hfb hfa hn,
      Matching.pairSingles_of_ne μ_4 n12 _ _ (c.ne_of_U_R hsU hz₁) (c.ne_of_U_R hsU hz₂)]
    exact hfix4 s (fun hs4 ↦ c.ne_of_U_R hsU
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs4)))) rfl)
  have hμu : μ.val u = a₁ := by
    have hm : u ∈ S_act := by simp [S_act]
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hfa hm, Matching.addTwoPairs_apply]; simp
  have hμa₁ : μ.val a₁ = u := by simpa [hμu] using μ.prop u
  have hμq : μ.val q = a₂ := by
    have hm : q ∈ S_act := by simp [S_act]
    rw [Matching.disjointComp_apply_mem _ _ _ hfb hfa hm, Matching.addTwoPairs_apply]
    simp [hq_ne_u, hqa₁]
  have hμa₂ : μ.val a₂ = q := by simpa [hμq] using μ.prop q
  have hμz₁ : μ.val z₁ = z₂ := by
    have hn : z₁ ∉ S_act := by
      simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hSr ↦ c.ne_of_U_R
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))) hz₁ rfl,
        (c.ne_of_U_R hu hz₁).symm, n1a1, (c.ne_of_U_R hqU hz₁).symm, n1a2⟩
    rw [Matching.disjointComp_apply_not_mem _ _ _ hfb hfa hn]; simp [μ_R2]
  have hμz₂ : μ.val z₂ = z₁ := by simpa [hμz₁] using μ.prop z₁
  have hmatched_ne_s : ∀ y : Fin n, y ≠ s → μ.val y ≠ y := by
    intro y hys
    rcases c.mem_R_or_U y with hyR | hyU
    · by_cases hy1 : y = z₁
      · subst hy1; rw [hμz₁]; exact n12.symm
      · by_cases hy2 : y = z₂
        · subst hy2; rw [hμz₂]; exact n12
        · by_cases hya₁ : y = a₁
          · subst hya₁; rw [hμa₁]; exact hua₁
          · by_cases hya₂ : y = a₂
            · subst hya₂; rw [hμa₂]; exact hqa₂
            · have hn : y ∉ S_act := by
                simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun hSr ↦ c.ne_of_U_R
                  (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))) hyR rfl,
                  (c.ne_of_U_R hu hyR).symm, hya₁, (c.ne_of_U_R hqU hyR).symm, hya₂⟩
              rw [Matching.disjointComp_apply_not_mem _ _ _ hfb hfa hn,
                Matching.pairSingles_of_ne μ_4 n12 _ _ hy1 hy2]
              have hs4 : y ∈ S4 := Finset.mem_erase.mpr ⟨hya₂, Finset.mem_erase.mpr ⟨hy2,
                Finset.mem_erase.mpr ⟨hya₁, Finset.mem_erase.mpr ⟨hy1, hyR⟩⟩⟩⟩
              exact (hgood4 y hs4).2.1.symm
    · by_cases hyu : y = u
      · subst hyu; rw [hμu]; exact hua₁.symm
      · by_cases hyq : y = q
        · subst hyq; rw [hμq]; exact hqa₂.symm
        · have hvSr : y ∈ S_rest :=
            Finset.mem_erase.mpr ⟨hyq, Finset.mem_erase.mpr ⟨hyu, Finset.mem_erase.mpr ⟨hys, hyU⟩⟩⟩
          have hm : y ∈ S_act := Finset.mem_union_left _ hvSr
          rw [Matching.disjointComp_apply_mem _ _ _ hfb hfa hm, Matching.addTwoPairs_apply]
          simp [hyu, c.ne_of_U_R hyU ha₁, hyq, c.ne_of_U_R hyU ha₂, (hmem_r y hvSr).2]
  have hnot := c.hno_stable μ
  rw [IsKStable, not_and_or] at hnot
  have hblk_ex := hnot.resolve_left (fun h ↦ h (isAcceptable_top μ))
  push Not at hblk_ex
  obtain ⟨i, j, hblk⟩ := hblk_ex
  have hws_eq : c.w s = u := c.w_winv hu
  have hcand3 : ∀ x y : Fin n, IsKBlockingPair ⊤ c.p.partnerRank k μ x y →
      x = z₂ ∨ x = a₁ ∨ x = a₂ := by
    intro x y hb
    have hxy : x ≠ y := (SimpleGraph.top_adj _ _).1 hb.1
    have hy_ne_u : y ≠ u := fun h ↦ by
      subst h; exact c.p.not_isKBlockingPair_of_le μ (hμu ▸ hua₁_lek) x hb.symm
    rcases c.mem_R_or_U x with hxR | hxU
    · by_cases hx1 : x = z₁
      · subst hx1; exact (c.p.not_isKBlockingPair_of_le μ (hμz₁ ▸ hr12) y hb).elim
      · by_cases hx2 : x = z₂
        · exact Or.inl hx2
        · by_cases hxa₁ : x = a₁
          · exact Or.inr (Or.inl hxa₁)
          · by_cases hxa₂ : x = a₂
            · exact Or.inr (Or.inr hxa₂)
            · have hn : x ∉ S_act := by
                simp only [S_act, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun hSr ↦ c.ne_of_U_R
                  (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hSr))) hxR rfl,
                  (c.ne_of_U_R hu hxR).symm, hxa₁, (c.ne_of_U_R hqU hxR).symm, hxa₂⟩
              have hrk : c.p.partnerRank x (μ.val x) ≤ k := by
                rw [Matching.disjointComp_apply_not_mem _ _ _ hfb hfa hn,
                  Matching.pairSingles_of_ne μ_4 n12 _ _ hx1 hx2]
                exact (hgood4 x (Finset.mem_erase.mpr ⟨hxa₂, Finset.mem_erase.mpr ⟨hx2,
                  Finset.mem_erase.mpr ⟨hxa₁, Finset.mem_erase.mpr ⟨hx1, hxR⟩⟩⟩⟩)).2.2.1
              exact (c.p.not_isKBlockingPair_of_le μ hrk y hb).elim
    · exfalso
      by_cases hxu : x = u
      · subst hxu; exact c.p.not_isKBlockingPair_of_le μ (hμu ▸ hua₁_lek) y hb
      · have hnn := c.hn
        by_cases hxs : x = s
        · subst hxs
          have hry_lt := c.partnerRank_lt_of_ne (hmatched_ne_s y hxy.symm)
          rcases hb with ⟨_, _, hgs, hgy⟩
          rw [hμs, c.p.partnerRank_self] at hgs
          have hy_lek : c.p.partnerRank y s ≤ k := by omega
          have hs_gek1 : k + 1 ≤ c.p.partnerRank s y := by
            by_contra hlt; exact c.not_isHkEdge_of_mem_U hsU ⟨hxy, by omega, hy_lek⟩
          exact hy_ne_u (((c.eq_w_iff s y).mp (by omega)).trans hws_eq)
        · have hrx_lt := c.partnerRank_lt_of_ne (hmatched_ne_s x hxs)
          by_cases hys : y = s
          · subst hys
            rcases hb with ⟨_, _, hgx, hgs⟩
            rw [hμs, c.p.partnerRank_self] at hgs
            have hx_lek : c.p.partnerRank x s ≤ k := by omega
            have hs_gek1 : k + 1 ≤ c.p.partnerRank s x := by
              by_contra hlt; exact c.not_isHkEdge_of_mem_U hsU ⟨hxy.symm, by omega, hx_lek⟩
            exact hxu (((c.eq_w_iff s x).mp (by omega)).trans hws_eq)
          · have hry_lt := c.partnerRank_lt_of_ne (hmatched_ne_s y hys)
            rcases hb with ⟨_, _, hgx, hgy⟩
            exact c.not_isHkEdge_of_mem_U hxU ⟨hxy, by omega, by omega⟩
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hblk.1
  rcases hcand3 i j hblk with rfl | rfl | rfl <;>
    rcases hcand3 j i hblk.symm with rfl | rfl | rfl
  · exact (hij rfl).elim
  · left; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμz₂] at h1; rw [hμa₁] at h2; exact ⟨h1, h2⟩
  · right; left; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμz₂] at h1; rw [hμa₂] at h2; exact ⟨h1, h2⟩
  · left; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμa₁] at h1; rw [hμz₂] at h2; exact ⟨h2, h1⟩
  · exact (hij rfl).elim
  · right; right; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμa₁] at h1; rw [hμa₂] at h2; exact ⟨h1, h2⟩
  · right; left; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμa₂] at h1; rw [hμz₂] at h2; exact ⟨h2, h1⟩
  · right; right; rcases hblk with ⟨_, _, h1, h2⟩; rw [hμa₂] at h1; rw [hμa₁] at h2; exact ⟨h2, h1⟩
  · exact (hij rfl).elim

end OddCounterexampleCtx

end Roommates

end
