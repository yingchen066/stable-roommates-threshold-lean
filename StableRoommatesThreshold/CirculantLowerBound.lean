/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import StableRoommatesThreshold.Monotonicity

@[expose] public section

/-!
# Circulant-Tournament Lower Bound: $K(N) \ge \lfloor (N - 1)/2 \rfloor$ for All $N \ge 7$

Fanelli and Moscardelli (ECAI 2025, Theorem 3) constructed profiles on $2k^2 - k$ (odd) and
$6k^2 - 4k$ (even) agents showing $K(N) = \Omega(\sqrt{N})$. In this module, we close the
quadratic gap completely by constructing for every $k \ge 2$ an explicit algebraic profile
`circulantTournamentProfile k` on $N = 2k + 3$ agents with **no $k$-stable matching**.

Combined with Universal Monotonicity (`stabilityThreshold_mono`), this proves:
* `k + 1 ≤ stabilityThreshold (2 * k + 3)` and `k + 1 ≤ stabilityThreshold (2 * k + 4)` for all $k \ge 2$;
* `(N - 1) / 2 ≤ stabilityThreshold N` for every $N \ge 7$.
-/

namespace Roommates

/-- Zero-based rank function for the $(2k + 3)$-agent circulant-tournament + cyclic-3-party
construction ($k \ge 2$). Agents `0 .. 2k - 1` are red; agents `2k, 2k + 1, 2k + 2` are black. -/
def circulantZeroRank (k : ℕ) (i j : Fin (2 * k + 3)) : ℕ :=
  if i.val < 2 * k then
    if j.val < 2 * k then
      if (j.val + 2 * k - i.val) % (2 * k) = 0 then 2 * k + 2
      else if (j.val + 2 * k - i.val) % (2 * k) = k then 0
      else if (j.val + 2 * k - i.val) % (2 * k) < k then (j.val + 2 * k - i.val) % (2 * k)
      else (j.val + 2 * k - i.val) % (2 * k) + 2
    else
      k + (j.val - 2 * k)
  else
    if j.val = i.val then 2 * k + 2
    else if j.val = 2 * k + (i.val - 2 * k + 1) % 3 then 0
    else if j.val < k - 1 then j.val + 1
    else if j.val = 2 * k + (i.val - 2 * k + 2) % 3 then k
    else j.val + 2

lemma circulantZeroRank_lt {k : ℕ} (hk : 2 ≤ k) (i j : Fin (2 * k + 3)) :
    circulantZeroRank k i j < 2 * k + 3 := by
  unfold circulantZeroRank
  have hi := i.isLt
  have hj := j.isLt
  have hd : (j.val + 2 * k - i.val) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
  split_ifs <;> omega

lemma circulantZeroRank_self {k : ℕ} (i : Fin (2 * k + 3)) :
    circulantZeroRank k i i = 2 * k + 2 := by
  unfold circulantZeroRank
  by_cases hi : i.val < 2 * k
  · have hd : (i.val + 2 * k - i.val) % (2 * k) = 0 := by
      have : i.val + 2 * k - i.val = 2 * k := by omega
      rw [this, Nat.mod_self]
    simp only [hi, hd, ↓reduceIte]
  · simp [hi]

lemma mod_sub_eq_zero_iff {m a b : ℕ} (hm : 0 < m) (ha : a < m) (hb : b < m) :
    (b + m - a) % m = 0 ↔ b = a := by
  constructor
  · intro h
    by_cases hba : a ≤ b
    · have : b + m - a = (b - a) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · have : (b + m - a) % m = b + m - a := Nat.mod_eq_of_lt (by omega)
      omega
  · rintro rfl
    have : b + m - b = m := by omega
    rw [this, Nat.mod_self]

lemma mod_sub_injective {m a b₁ b₂ : ℕ} (_hm : 0 < m) (ha : a < m) (hb₁ : b₁ < m) (hb₂ : b₂ < m)
    (h : (b₁ + m - a) % m = (b₂ + m - a) % m) : b₁ = b₂ := by
  have key : ∀ b < m, ((b + m - a) % m + a) % m = b := by
    intro b hb
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : b + m - a + a = b + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have := congrArg (fun x ↦ (x + a) % m) h
  simpa [key b₁ hb₁, key b₂ hb₂] using this

lemma circulantZeroRank_injective {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k + 3)) :
    Function.Injective (fun j : Fin (2 * k + 3) ↦
      (⟨circulantZeroRank k i j, circulantZeroRank_lt hk i j⟩ : Fin (2 * k + 3))) := by
  intro j₁ j₂ heq
  have hval : circulantZeroRank k i j₁ = circulantZeroRank k i j₂ := congrArg Fin.val heq
  ext
  have hi := i.isLt
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  unfold circulantZeroRank at hval
  by_cases hir : i.val < 2 * k
  · simp only [hir, ↓reduceIte] at hval
    by_cases h1 : j₁.val < 2 * k <;> by_cases h2 : j₂.val < 2 * k
    · simp only [h1, h2, ↓reduceIte] at hval
      have hd₁_lt : (j₁.val + 2 * k - i.val) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
      have hd₂_lt : (j₂.val + 2 * k - i.val) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
      have hd_eq : (j₁.val + 2 * k - i.val) % (2 * k) = (j₂.val + 2 * k - i.val) % (2 * k) := by
        split_ifs at hval <;> omega
      exact mod_sub_injective (by omega) hir h1 h2 hd_eq
    · simp only [h1, h2, ↓reduceIte] at hval
      have hd₁_lt : (j₁.val + 2 * k - i.val) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
      split_ifs at hval <;> omega
    · simp only [h1, h2, ↓reduceIte] at hval
      have hd₂_lt : (j₂.val + 2 * k - i.val) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
      split_ifs at hval <;> omega
    · simp only [h1, h2, ↓reduceIte] at hval
      omega
  · simp only [hir, ↓reduceIte] at hval
    split_ifs at hval <;> omega

/-- The explicit $(2k + 3)$-agent complete preference profile with no $k$-stable matching ($k \ge 2$). -/
noncomputable def circulantTournamentProfile (k : ℕ) (hk : 2 ≤ k) : CompleteProfile (2 * k + 3) where
  rank i := Equiv.ofBijective
    (fun j ↦ ⟨circulantZeroRank k i j, circulantZeroRank_lt hk i j⟩)
    (Finite.injective_iff_bijective.mp (circulantZeroRank_injective hk i))
  self_last i := by
    simp [Equiv.ofBijective_apply, circulantZeroRank_self]

@[simp]
lemma circulantTournamentProfile_partnerRank {k : ℕ} (hk : 2 ≤ k)
    (i j : Fin (2 * k + 3)) :
    (circulantTournamentProfile k hk).partnerRank i j = circulantZeroRank k i j + 1 := by
  simp [CompleteProfile.partnerRank, circulantTournamentProfile]

/-- Every involution preserving the 3 black agents `{2k, 2k+1, 2k+2}` fixes at least one of them. -/
lemma exists_fixed_black_of_closed {k : ℕ} (μ : Matching (Fin (2 * k + 3)))
    (hclosed : ∀ b : Fin (2 * k + 3), 2 * k ≤ b.val → 2 * k ≤ (μ.val b).val) :
    ∃ bi : Fin 3, μ.val ⟨2 * k + bi.val, by omega⟩ = ⟨2 * k + bi.val, by omega⟩ := by
  let b0 : Fin (2 * k + 3) := ⟨2 * k, by omega⟩
  let b1 : Fin (2 * k + 3) := ⟨2 * k + 1, by omega⟩
  let b2 : Fin (2 * k + 3) := ⟨2 * k + 2, by omega⟩
  have hb0_ge : 2 * k ≤ (μ.val b0).val := hclosed b0 (by simp [b0])
  have hb0_lt := (μ.val b0).isLt
  rcases (show (μ.val b0).val = 2 * k ∨ (μ.val b0).val = 2 * k + 1 ∨
      (μ.val b0).val = 2 * k + 2 by omega) with h0 | h1 | h2
  · refine ⟨0, ?_⟩
    ext; simpa [b0] using h0
  · refine ⟨2, ?_⟩
    have hm0 : μ.val b0 = b1 := by ext; exact h1
    have hm1 : μ.val b1 = b0 := by simpa [hm0] using μ.prop b0
    have hb2_ge : 2 * k ≤ (μ.val b2).val := hclosed b2 (by simp [b2])
    have hb2_lt := (μ.val b2).isLt
    have hne0 : μ.val b2 ≠ b0 := by
      rw [← hm1]; exact μ.val.injective.ne (by simp [b2, b1])
    have hne1 : μ.val b2 ≠ b1 := by
      rw [← hm0]; exact μ.val.injective.ne (by simp [b2, b0])
    have hne0v : (μ.val b2).val ≠ 2 * k := fun h ↦ hne0 (Fin.ext h)
    have hne1v : (μ.val b2).val ≠ 2 * k + 1 := fun h ↦ hne1 (Fin.ext h)
    ext; simp only [Fin.val_two]; dsimp [b2] at hne0v hne1v hb2_ge hb2_lt ⊢; omega
  · refine ⟨1, ?_⟩
    have hm0 : μ.val b0 = b2 := by ext; exact h2
    have hm2 : μ.val b2 = b0 := by simpa [hm0] using μ.prop b0
    have hb1_ge : 2 * k ≤ (μ.val b1).val := hclosed b1 (by simp [b1])
    have hb1_lt := (μ.val b1).isLt
    have hne0 : μ.val b1 ≠ b0 := by
      rw [← hm2]; exact μ.val.injective.ne (by simp [b1, b2])
    have hne2 : μ.val b1 ≠ b2 := by
      rw [← hm0]; exact μ.val.injective.ne (by simp [b1, b0])
    have hne0v : (μ.val b1).val ≠ 2 * k := fun h ↦ hne0 (Fin.ext h)
    have hne2v : (μ.val b1).val ≠ 2 * k + 2 := fun h ↦ hne2 (Fin.ext h)
    ext; simp only [Fin.val_one]; dsimp [b1] at hne0v hne2v hb1_ge hb1_lt ⊢; omega

/-- **Core Lower-Bound Theorem**: For every `k ≥ 2`, `circulantTournamentProfile k` admits no
$k$-stable matching. -/
theorem not_isKStable_circulantTournamentProfile {k : ℕ} (hk : 2 ≤ k)
    (μ : Matching (Fin (2 * k + 3))) :
    ¬ IsKStable ⊤ (circulantTournamentProfile k hk).partnerRank k μ := by
  classical
  set p := circulantTournamentProfile k hk
  rintro ⟨_, hno⟩
  have hex_br : ∃ b : Fin (2 * k + 3), 2 * k ≤ b.val ∧ (μ.val b).val < 2 * k := by
    by_contra h_all
    push Not at h_all
    obtain ⟨bi, hfix⟩ := exists_fixed_black_of_closed μ h_all
    have hbi_lt : bi.val < 3 := bi.isLt
    let b_curr : Fin (2 * k + 3) := ⟨2 * k + bi.val, by omega⟩
    let prev_idx := (bi.val + 2) % 3
    let b_prev : Fin (2 * k + 3) := ⟨2 * k + prev_idx, by omega⟩
    have hprev_ge : 2 * k ≤ (μ.val b_prev).val := h_all b_prev (by simp [b_prev])
    have hprev_ne_curr : μ.val b_prev ≠ b_curr := by
      intro heq
      have := congrArg μ.val heq
      rw [μ.prop b_prev, hfix] at this
      have hval := congrArg Fin.val this
      simp only [b_prev, prev_idx] at hval
      omega
    apply hno b_prev b_curr
    refine ⟨(SimpleGraph.top_adj _ _).2 ?_, hprev_ne_curr, ?_, ?_⟩
    · intro heq
      have hval := congrArg Fin.val heq
      simp only [b_prev, b_curr, prev_idx] at hval
      omega
    · have hrk_curr : p.partnerRank b_prev b_curr = 1 := by
        rw [circulantTournamentProfile_partnerRank]
        unfold circulantZeroRank
        dsimp [b_prev, b_curr, prev_idx]
        split_ifs <;> omega
      have hrk_mu : k + 1 ≤ p.partnerRank b_prev (μ.val b_prev) := by
        rw [circulantTournamentProfile_partnerRank]
        unfold circulantZeroRank
        have hmu_lt := (μ.val b_prev).isLt
        have hnot_curr : (μ.val b_prev).val ≠ b_curr.val := fun h ↦ hprev_ne_curr (Fin.ext h)
        dsimp [b_prev, b_curr, prev_idx] at hprev_ge hmu_lt hnot_curr ⊢
        split_ifs <;> omega
      omega
    · have hself_rk : p.partnerRank b_curr (μ.val b_curr) = 2 * k + 3 := by
        change p.partnerRank b_curr (μ.val ⟨2 * k + bi.val, _⟩) = 2 * k + 3
        rw [hfix]
        exact p.partnerRank_self b_curr
      have hrk_prev : p.partnerRank b_curr b_prev = k + 1 := by
        rw [circulantTournamentProfile_partnerRank]
        unfold circulantZeroRank
        dsimp [b_prev, b_curr, prev_idx]
        split_ifs <;> omega
      omega

  obtain ⟨b_star, hb_star_ge, hr_star_lt⟩ := hex_br
  let r_star := μ.val b_star
  have hmu_r_star : μ.val r_star = b_star := μ.prop b_star

  let BrokenPairs : Finset (Fin k) :=
    Finset.univ.filter (fun t : Fin k ↦
      (μ.val ⟨t.val, by omega⟩).val ≠ t.val + k)
  let W : Finset (Fin (2 * k + 3)) :=
    Finset.univ.filter (fun x : Fin (2 * k + 3) ↦
      x.val < 2 * k ∧ (μ.val x).val ≠ (x.val + k) % (2 * k))
  let Happy : Finset (Fin (2 * k + 3)) :=
    W.filter (fun x ↦ p.partnerRank x (μ.val x) ≤ k)

  let W_lo : Finset (Fin (2 * k + 3)) := W.filter (fun x ↦ x.val < k)
  let W_hi : Finset (Fin (2 * k + 3)) := W.filter (fun x ↦ k ≤ x.val)
  have hW_union : W = W_lo ∪ W_hi := by
    ext x
    simp only [W_lo, W_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      by_cases hlt : x.val < k
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hW_disj : Disjoint W_lo W_hi := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2; omega
  have hW_lo_card : W_lo.card = BrokenPairs.card := by
    apply Finset.card_bij (fun (x : Fin (2 * k + 3)) (hx : x ∈ W_lo) ↦
      (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin k))
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxW, hxk⟩
      rcases (Finset.mem_filter.mp hxW).2 with ⟨_, hne⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmod : (x.val + k) % (2 * k) = x.val + k := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using hne
    · intro x₁ _ x₂ _ h
      ext; simpa using congrArg Fin.val h
    · intro t ht
      have ht_ne := (Finset.mem_filter.mp ht).2
      have htl := t.isLt
      refine ⟨⟨t.val, by omega⟩, ?_, by ext; rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp; omega, ?_⟩⟩, htl⟩
      simp only
      have hmod : (t.val + k) % (2 * k) = t.val + k := Nat.mod_eq_of_lt (by omega)
      rwa [hmod]
  have hW_hi_card : W_hi.card = BrokenPairs.card := by
    apply Finset.card_bij (fun (x : Fin (2 * k + 3)) (hx : x ∈ W_hi) ↦
      (⟨x.val - k, by
        have hxlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
        omega⟩ : Fin k))
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxW, hkx⟩
      rcases (Finset.mem_filter.mp hxW).2 with ⟨hx2k, hne⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only
      intro heq
      apply hne
      have hmod : (x.val + k) % (2 * k) = x.val - k := by
        have : x.val + k = (x.val - k) + 2 * k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hmate : μ.val ⟨x.val - k, by omega⟩ = x := by
        ext; omega
      have := congrArg μ.val hmate
      rw [μ.prop] at this
      exact congrArg Fin.val this.symm
    · intro x₁ hx₁ x₂ hx₂ h
      have hk1 := (Finset.mem_filter.mp hx₁).2
      have hk2 := (Finset.mem_filter.mp hx₂).2
      have hv : x₁.val - k = x₂.val - k := congrArg Fin.val h
      ext; omega
    · intro t ht
      have ht_ne := (Finset.mem_filter.mp ht).2
      have htl := t.isLt
      refine ⟨⟨t.val + k, by omega⟩, ?_, by ext; simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp; omega, ?_⟩⟩, by simp⟩
      simp only
      intro heq
      apply ht_ne
      have hmod : (t.val + k + k) % (2 * k) = t.val := by
        have : t.val + k + k = t.val + 2 * k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at heq
      have hmate : μ.val ⟨t.val + k, by omega⟩ = ⟨t.val, by omega⟩ := by ext; exact heq
      have := congrArg μ.val hmate
      rw [μ.prop] at this
      exact congrArg Fin.val this.symm
  have hW_card : W.card = 2 * BrokenPairs.card := by
    rw [hW_union, Finset.card_union_of_disjoint hW_disj, hW_lo_card, hW_hi_card]
    omega

  have hBP_le_Happy : BrokenPairs.card ≤ Happy.card := by
    have hsub : BrokenPairs ⊆ Happy.image (fun x ↦ (⟨x.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k)) := by
      intro t ht
      have ht_ne := (Finset.mem_filter.mp ht).2
      have htl := t.isLt
      let u : Fin (2 * k + 3) := ⟨t.val, by omega⟩
      let v : Fin (2 * k + 3) := ⟨t.val + k, by omega⟩
      have huW : u ∈ W := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by simp [u]; omega, ?_⟩
        have hmod : (t.val + k) % (2 * k) = t.val + k := Nat.mod_eq_of_lt (by omega)
        simpa [u, hmod] using ht_ne
      have hvW : v ∈ W := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by simp [v]; omega, ?_⟩
        intro heq
        apply ht_ne
        have hmod : (t.val + k + k) % (2 * k) = t.val := by
          have : t.val + k + k = t.val + 2 * k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [v] at heq
        rw [hmod] at heq
        have hmate : μ.val v = u := by ext; exact heq
        have := congrArg μ.val hmate
        rw [μ.prop] at this
        exact congrArg Fin.val this.symm
      have hrk_uv : p.partnerRank u v = 1 := by
        rw [circulantTournamentProfile_partnerRank]
        unfold circulantZeroRank
        have hu_lt : u.val < 2 * k := by simp [u]; omega
        have hv_lt : v.val < 2 * k := by simp [v]; omega
        have hd : (v.val + 2 * k - u.val) % (2 * k) = k := by
          have : v.val + 2 * k - u.val = k + 2 * k := by simp [u, v]; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp [hu_lt, hv_lt, hd, show k ≠ 0 by omega]
      have hrk_vu : p.partnerRank v u = 1 := by
        rw [circulantTournamentProfile_partnerRank]
        unfold circulantZeroRank
        have hu_lt : u.val < 2 * k := by simp [u]; omega
        have hv_lt : v.val < 2 * k := by simp [v]; omega
        have hd : (u.val + 2 * k - v.val) % (2 * k) = k := by
          have : u.val + 2 * k - v.val = k := by simp [u, v]; omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        simp [hu_lt, hv_lt, hd, show k ≠ 0 by omega]
      have hor : p.partnerRank u (μ.val u) ≤ k ∨ p.partnerRank v (μ.val v) ≤ k := by
        by_contra hboth
        push Not at hboth
        apply hno u v
        refine ⟨(SimpleGraph.top_adj _ _).2 (by intro h; have := congrArg Fin.val h; simp [u, v] at this; omega),
          fun h ↦ ht_ne (congrArg Fin.val h), ?_, ?_⟩ <;> omega
      rcases hor with huH | hvH
      · refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huW, huH⟩, ?_⟩
        ext; simp [u, Nat.mod_eq_of_lt t.isLt]
      · refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvW, hvH⟩, ?_⟩
        ext; simp [v, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

  have hHappy_props : ∀ x ∈ Happy,
      μ.val x ∈ W ∧
      1 ≤ ((μ.val x).val + 2 * k - x.val) % (2 * k) ∧
      ((μ.val x).val + 2 * k - x.val) % (2 * k) < k := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxW, hx_rk⟩
    rcases (Finset.mem_filter.mp hxW).2 with ⟨hx_lt, hx_ne_mate⟩
    rw [circulantTournamentProfile_partnerRank] at hx_rk
    unfold circulantZeroRank at hx_rk
    simp only [hx_lt, ↓reduceIte] at hx_rk
    have hy_lt : (μ.val x).val < 2 * k := by
      by_contra hy_ge
      simp only [hy_ge, ↓reduceIte] at hx_rk
      omega
    simp only [hy_lt, ↓reduceIte] at hx_rk
    set d := ((μ.val x).val + 2 * k - x.val) % (2 * k)
    have hd_lt2k : d < 2 * k := Nat.mod_lt _ (by omega)
    have hd_ne0 : d ≠ 0 := by
      intro hd0
      simp only [hd0, ↓reduceIte] at hx_rk
      omega
    have hd_nek : d ≠ k := by
      intro hdk
      apply hx_ne_mate
      have h1 : (d + x.val) % (2 * k) = (k + x.val) % (2 * k) := by rw [hdk]
      have h1' : (((μ.val x).val + 2 * k - x.val) % (2 * k) + x.val) % (2 * k) =
          (k + x.val) % (2 * k) := h1
      rw [Nat.mod_add_mod] at h1'
      have h2 : (μ.val x).val + 2 * k - x.val + x.val = (μ.val x).val + 2 * k := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy_lt] at h1'
      simpa [Nat.add_comm] using h1'
    have hd_ltk : d < k := by
      by_contra hge
      simp only [hd_ne0, hd_nek, hge, ↓reduceIte] at hx_rk
      omega
    refine ⟨?_, by omega, hd_ltk⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hy_lt, ?_⟩
    intro hy_mate
    rw [μ.prop x] at hy_mate
    have hsum : ((μ.val x).val + 2 * k - x.val) % (2 * k) = k := by
      rw [hy_mate]
      by_cases hlow : (μ.val x).val < k
      · have hm : ((μ.val x).val + k) % (2 * k) = (μ.val x).val + k := Nat.mod_eq_of_lt (by omega)
        rw [hm]
        have : (μ.val x).val + 2 * k - ((μ.val x).val + k) = k := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · have hm : ((μ.val x).val + k) % (2 * k) = (μ.val x).val - k := by
          have : (μ.val x).val + k = ((μ.val x).val - k) + 2 * k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm]
        have : (μ.val x).val + 2 * k - ((μ.val x).val - k) = k + 2 * k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact hd_nek hsum

  have hDisj : Disjoint Happy (Happy.image μ.val) := by
    rw [Finset.disjoint_left]
    intro y hyH hyImg
    obtain ⟨x, hxH, rfl⟩ := Finset.mem_image.mp hyImg
    obtain ⟨hxW, hd1_pos, hd1_lt⟩ := hHappy_props x hxH
    obtain ⟨_, hd2_pos, hd2_lt⟩ := hHappy_props (μ.val x) hyH
    rw [μ.prop x] at hd2_pos hd2_lt
    have hx_lt : x.val < 2 * k := (Finset.mem_filter.mp (Finset.mem_filter.mp hxH).1).2.1
    have hy_lt : (μ.val x).val < 2 * k := (Finset.mem_filter.mp hxW).2.1
    have hne : x.val ≠ (μ.val x).val := by
      intro heq
      have : ((μ.val x).val + 2 * k - x.val) % (2 * k) = 0 := by
        rw [heq]
        have : (μ.val x).val + 2 * k - (μ.val x).val = 2 * k := by omega
        rw [this, Nat.mod_self]
      omega
    by_cases hxy : x.val < (μ.val x).val
    · have e1 : ((μ.val x).val + 2 * k - x.val) % (2 * k) = (μ.val x).val - x.val := by
        have : (μ.val x).val + 2 * k - x.val = ((μ.val x).val - x.val) + 2 * k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have e2 : (x.val + 2 * k - (μ.val x).val) % (2 * k) = x.val + 2 * k - (μ.val x).val :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have hyx : (μ.val x).val < x.val := by omega
      have e1 : ((μ.val x).val + 2 * k - x.val) % (2 * k) = (μ.val x).val + 2 * k - x.val :=
        Nat.mod_eq_of_lt (by omega)
      have e2 : (x.val + 2 * k - (μ.val x).val) % (2 * k) = x.val - (μ.val x).val := by
        have : x.val + 2 * k - (μ.val x).val = (x.val - (μ.val x).val) + 2 * k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega

  have hr_star_W : r_star ∈ W := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hr_star_lt, ?_⟩
    rw [hmu_r_star]
    have : (r_star.val + k) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    omega
  have hsub_erase : Happy ∪ Happy.image μ.val ⊆ W.erase r_star := by
    intro z hz
    rw [Finset.mem_erase]
    rcases Finset.mem_union.mp hz with hzH | hzImg
    · refine ⟨?_, (Finset.mem_filter.mp hzH).1⟩
      intro heq
      rw [heq] at hzH
      have hmw := (hHappy_props r_star hzH).1
      have : (μ.val r_star).val < 2 * k := (Finset.mem_filter.mp hmw).2.1
      rw [hmu_r_star] at this
      omega
    · obtain ⟨x, hxH, rfl⟩ := Finset.mem_image.mp hzImg
      refine ⟨?_, (hHappy_props x hxH).1⟩
      intro heq
      have hxb : x = b_star := by
        have := congrArg μ.val heq
        rwa [μ.prop x, hmu_r_star] at this
      have hx_lt : x.val < 2 * k := (Finset.mem_filter.mp (Finset.mem_filter.mp hxH).1).2.1
      rw [hxb] at hx_lt
      omega

  have hcard_img : (Happy.image μ.val).card = Happy.card :=
    Finset.card_image_of_injective _ μ.val.injective
  have hcard_u : (Happy ∪ Happy.image μ.val).card = 2 * Happy.card := by
    rw [Finset.card_union_of_disjoint hDisj, hcard_img]
    omega
  have hcard_le : (Happy ∪ Happy.image μ.val).card ≤ (W.erase r_star).card :=
    Finset.card_le_card hsub_erase
  have herase_card : (W.erase r_star).card = W.card - 1 := Finset.card_erase_of_mem hr_star_W
  have hW_pos : 1 ≤ W.card := Finset.card_pos.mpr ⟨r_star, hr_star_W⟩
  omega

/-- **Theorem 2a (Odd Market Circulant Lower Bound)**: For every `k ≥ 2`,
`k + 1 ≤ stabilityThreshold (2 * k + 3)`. -/
theorem stabilityThreshold_ge_odd_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    k + 1 ≤ stabilityThreshold (2 * k + 3) :=
  le_stabilityThreshold_of_witness (circulantTournamentProfile k hk)
    (not_isKStable_circulantTournamentProfile hk)

/-- **Theorem 2b (Even Market Circulant Lower Bound)**: For every `k ≥ 2`,
`k + 1 ≤ stabilityThreshold (2 * k + 4)`. -/
theorem stabilityThreshold_ge_even_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    k + 1 ≤ stabilityThreshold (2 * k + 4) :=
  le_trans (stabilityThreshold_ge_odd_of_two_le hk)
    (stabilityThreshold_mono (by omega))

/-- **Theorem 2 (Universal Tight Lower Bound for All $N \ge 7$)**:
For every integer `N ≥ 7`, `(N - 1) / 2 ≤ stabilityThreshold N`. -/
theorem stabilityThreshold_ge_of_seven_le {N : ℕ} (hN : 7 ≤ N) :
    (N - 1) / 2 ≤ stabilityThreshold N := by
  let m := N / 2
  by_cases hpar : N % 2 = 0
  · have hN_eq : N = 2 * m := by omega
    have hm : 2 ≤ m - 2 := by omega
    have h1 := stabilityThreshold_ge_even_of_two_le (k := m - 2) hm
    have heq1 : 2 * (m - 2) + 4 = N := by omega
    have heq2 : m - 2 + 1 = (N - 1) / 2 := by omega
    rwa [heq1, heq2] at h1
  · have hN_eq : N = 2 * m + 1 := by omega
    have hm : 2 ≤ m - 1 := by omega
    have h1 := stabilityThreshold_ge_odd_of_two_le (k := m - 1) hm
    have heq1 : 2 * (m - 1) + 3 = N := by omega
    have heq2 : m - 1 + 1 = (N - 1) / 2 := by omega
    rwa [heq1, heq2] at h1

end Roommates

end
