/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import StableRoommatesThreshold.UpperBoundSeven
public import StableRoommatesThreshold.EvenSmallMarkets
public import StableRoommatesThreshold.OddMarkets
public import StableRoommatesThreshold.DynamicsAndTopology

@[expose] public section

/-!
# Main Theorems on Approximate Stable Roommates Thresholds

This module collects the main formally verified theorems of the library resolving the open
questions posed by A. Fanelli and L. Moscardelli (*Approximately Stable Matching*, ECAI 2025,
Section 5, `doi:10.3233/FAIA251234`) and disproving `FanelliMoscardelli.stability_threshold_tight`
in `google-deepmind/formal-conjectures`:

1. **Universal Monotonicity (`stabilityThreshold_mono`)**:
   $\forall m \le n,\; \mathrm{stabilityThreshold}(m) \le \mathrm{stabilityThreshold}(n)$.
2. **Exact Odd-Market Threshold for All $k \ge 3$ and Complete Disproof of Eventual Tightness
   (`exists_kStable_odd`, `stabilityThreshold_odd`, `not_stability_threshold_tight`)**:
   For every $k \ge 3$, every complete profile on $2k + 1$ agents admits a $k$-stable matching, so
   $\mathrm{stabilityThreshold}(2k + 1) = k < k + 1 = \lceil (2k + 1)/2 \rceil$, unconditionally
   refuting $\exists N_0 \ge 3,\; \forall N \ge N_0,\; \mathrm{stabilityThreshold}(N) = \lceil N/2 \rceil$.
3. **Exact Thresholds up to $N = 10$
   (`stabilityThreshold_exact_le_ten`, `not_forall_three_le_stabilityThreshold_eq_ceil_half`)**:
   $K(0..10) = 1, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4$, establishing both the four-market plateau
   $K(5) = K(6) = K(7) = K(8) = 3 < 4$ and $K(9) = K(10) = 4 < 5$.
4. **Optimal $\Theta(N)$ Asymptotic Sandwich Closing the $\Omega(\sqrt{N})$ Gap
   (`stabilityThreshold_sandwich_of_seven_le`)**:
   For every $N \ge 7$,
   $$\lfloor (N - 1)/2 \rfloor \le \mathrm{stabilityThreshold}(N) \le \lfloor (N + 1)/2 \rfloor,$$
   improving Fanelli and Moscardelli's $2k^2 - k$ (odd) and $6k^2 - 4k$ (even) constructions to
   $2k + 3$ and $2k + 4$, and pinning $K(N)$ to at most two consecutive integers for all $N \ge 7$.
5. **Strict Separation of Static Existence vs. Dynamic Convergence
   (`separation_existence_vs_convergence_seven`)**:
   At $(N, k) = (7, 3)$, every complete preference profile admits a $3$-stable matching, whereas
   $3$-blocking dynamics admits a periodic $3$-cycle $m_0 \to m_1 \to m_2 \to m_0$.
6. **Exact Universal Threshold on Odd Cycles (`oddCycle_universal_threshold_two`)**:
   On every odd cycle acceptability graph $C_{2m+1}$ ($m \ge 1$), every neighbor ranking admits a
   $2$-stable matching while a cyclic orientation admits no $1$-stable matching.
-/

namespace Roommates

/-- Exact table of `stabilityThreshold N` for `0 ≤ N ≤ 7`, exhibiting the phase transition
`K(5) = K(6) = K(7) = 3`. -/
theorem stabilityThreshold_exact_le_seven :
    stabilityThreshold 0 = 1 ∧
    stabilityThreshold 1 = 1 ∧
    stabilityThreshold 2 = 1 ∧
    stabilityThreshold 3 = 2 ∧
    stabilityThreshold 4 = 2 ∧
    stabilityThreshold 5 = 3 ∧
    stabilityThreshold 6 = 3 ∧
    stabilityThreshold 7 = 3 :=
  ⟨stabilityThreshold_zero, stabilityThreshold_one, stabilityThreshold_two,
   stabilityThreshold_three, stabilityThreshold_four, stabilityThreshold_five,
   stabilityThreshold_six, stabilityThreshold_seven⟩

/-- Exact table of `stabilityThreshold N` for `0 ≤ N ≤ 10`, establishing the full `K(5)..K(8) = 3`
four-market plateau (including the first post-$N = 7$ even threshold `K(8) = 3 < 4 = ⌈8/2⌉`) and
the next plateau `K(9) = K(10) = 4 < 5 = ⌈9/2⌉ = ⌈10/2⌉`. -/
theorem stabilityThreshold_exact_le_ten :
    stabilityThreshold 0 = 1 ∧
    stabilityThreshold 1 = 1 ∧
    stabilityThreshold 2 = 1 ∧
    stabilityThreshold 3 = 2 ∧
    stabilityThreshold 4 = 2 ∧
    stabilityThreshold 5 = 3 ∧
    stabilityThreshold 6 = 3 ∧
    stabilityThreshold 7 = 3 ∧
    stabilityThreshold 8 = 3 ∧
    stabilityThreshold 9 = 4 ∧
    stabilityThreshold 10 = 4 :=
  ⟨stabilityThreshold_zero, stabilityThreshold_one, stabilityThreshold_two,
   stabilityThreshold_three, stabilityThreshold_four, stabilityThreshold_five,
   stabilityThreshold_six, stabilityThreshold_seven, stabilityThreshold_eight,
   stabilityThreshold_nine, stabilityThreshold_ten⟩

/-- **Disproof of Universal $\lceil N/2 \rceil$ Tightness**:
It is false that `stabilityThreshold N = (N + 1) / 2` holds for all `N ≥ 3`; the formula fails at
`N = 7`, where `stabilityThreshold 7 = 3` while `(7 + 1) / 2 = 4`. -/
theorem not_forall_three_le_stabilityThreshold_eq_ceil_half :
    ¬ (∀ N ≥ 3, stabilityThreshold N = (N + 1) / 2) := by
  intro hall
  have h7 := hall 7 (by decide)
  rw [stabilityThreshold_seven] at h7
  omega

/-- **Complete Asymptotic Resolution ($\Omega(\sqrt{N}) \to \frac{N}{2} + O(1)$)**:
For every market size `N ≥ 7`, `stabilityThreshold N` lies in the unit-width interval
`[(N - 1) / 2, (N + 1) / 2]`. -/
theorem stabilityThreshold_sandwich_of_seven_le {N : ℕ} (hN : 7 ≤ N) :
    (N - 1) / 2 ≤ stabilityThreshold N ∧ stabilityThreshold N ≤ (N + 1) / 2 :=
  ⟨stabilityThreshold_ge_of_seven_le hN, stabilityThreshold_le_ceil_half (by omega)⟩

/-- **Strict Separation of Static Existence and Dynamic Convergence at $(N, k) = (7, 3)$**:
Every $7$-agent complete preference profile admits a static $3$-stable matching, yet there exist a
$7$-agent complete preference profile and three distinct matchings forming a periodic $3$-blocking
cycle `m₀ → m₁ → m₂ → m₀`. -/
theorem separation_existence_vs_convergence_seven :
    (∀ p : CompleteProfile 7, ∃ μ : Matching (Fin 7), IsKStable ⊤ p.partnerRank 3 μ) ∧
    (∃ (p : CompleteProfile 7) (m₀ m₁ m₂ : Matching (Fin 7)),
      m₀ ≠ m₁ ∧ m₁ ≠ m₂ ∧ m₂ ≠ m₀ ∧
      IsKBlockingStep ⊤ p.partnerRank 3 m₀ m₁ ∧
      IsKBlockingStep ⊤ p.partnerRank 3 m₁ m₂ ∧
      IsKBlockingStep ⊤ p.partnerRank 3 m₂ m₀) :=
  ⟨exists_threeStable_seven, exists_cyclic_kDynamics (n := 7) (by decide)⟩

/-- **Exact Universal Threshold $2$ on Odd Cycles $C_{2m+1}$ ($m \ge 1$)**:
Every neighbor preference ranking on $C_{2m+1}$ (`1 ≤ rank i j` on edges, `rank i i ≤ 3`) admits a
$2$-stable matching, whereas there exists a strict neighbor-preference bijection into `{1, 2}` with
`rank i i = 3` (`cyclicCycleRank`) admitting no $1$-stable matching. -/
theorem oddCycle_universal_threshold_two {m : ℕ} (hm : 1 ≤ m) :
    (∀ rank : Fin (2 * m + 1) → Fin (2 * m + 1) → ℕ,
      (∀ i j, (cycleGraph (2 * m + 1) (by omega)).Adj i j → 1 ≤ rank i j) →
      (∀ i, rank i i ≤ 3) →
      ∃ μ : Matching (Fin (2 * m + 1)),
        IsKStable (cycleGraph (2 * m + 1) (by omega)) rank 2 μ) ∧
    (∃ rank : Fin (2 * m + 1) → Fin (2 * m + 1) → ℕ,
      (∀ i j, (cycleGraph (2 * m + 1) (by omega)).Adj i j → rank i j = 1 ∨ rank i j = 2) ∧
      (∀ i j₁ j₂, (cycleGraph (2 * m + 1) (by omega)).Adj i j₁ →
        (cycleGraph (2 * m + 1) (by omega)).Adj i j₂ → rank i j₁ = rank i j₂ → j₁ = j₂) ∧
      (∀ i, rank i i = 3) ∧
      ∀ μ : Matching (Fin (2 * m + 1)),
        ¬ IsKStable (cycleGraph (2 * m + 1) (by omega)) rank 1 μ) := by
  refine ⟨fun rank hpos hself ↦ cycleGraph_exists_twoStable (by omega) rank hpos hself,
    ⟨cyclicCycleRank (2 * m + 1), ?_, ?_, ?_, oddCycle_not_oneStable hm⟩⟩
  · intro i j hadj
    unfold cyclicCycleRank
    simp only [hadj.2.symm, ↓reduceIte]
    split_ifs <;> simp
  · intro i j₁ j₂ hadj₁ hadj₂ heq
    unfold cyclicCycleRank at heq
    simp only [hadj₁.2.symm, hadj₂.2.symm, ↓reduceIte] at heq
    by_cases h1 : j₁.val = (i.val + 1) % (2 * m + 1) <;>
      by_cases h2 : j₂.val = (i.val + 1) % (2 * m + 1)
    · exact Fin.ext (h1.trans h2.symm)
    · simp only [h1, h2, ↓reduceIte] at heq; omega
    · simp only [h1, h2, ↓reduceIte] at heq; omega
    · have e1 := hadj₁.1.resolve_left h1
      have e2 := hadj₂.1.resolve_left h2
      have hmod : (j₁.val + 1) % (2 * m + 1) = (j₂.val + 1) % (2 * m + 1) := e1.symm.trans e2
      have lt1 := j₁.isLt
      have lt2 := j₂.isLt
      by_cases c1 : j₁.val + 1 = 2 * m + 1 <;> by_cases c2 : j₂.val + 1 = 2 * m + 1
      · exact Fin.ext (by omega)
      · rw [c1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [c2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        exact Fin.ext (by omega)
  · intro i
    simp [cyclicCycleRank]

end Roommates

end
