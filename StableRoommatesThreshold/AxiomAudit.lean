/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import StableRoommatesThreshold

@[expose] public section

/-!
# Axiom Audit for `StableRoommatesThreshold`

Verify that every main theorem depends exclusively on the standard foundations
`[propext, Classical.choice, Quot.sound]` (with zero `sorryAx`, zero custom axioms, and zero
`Lean.ofReduceBool` / `native_decide`).
-/

#print axioms Roommates.stabilityThreshold_mono
#print axioms Roommates.exists_isKStable_of_self_rank_le
#print axioms Roommates.stabilityThreshold_le_ceil_half
#print axioms Roommates.not_isKStable_circulantTournamentProfile
#print axioms Roommates.stabilityThreshold_ge_of_seven_le
#print axioms Roommates.exists_threeStable_seven
#print axioms Roommates.stabilityThreshold_seven
#print axioms Roommates.exists_threeStable_eight
#print axioms Roommates.stabilityThreshold_eight
#print axioms Roommates.exists_fourStable_nine
#print axioms Roommates.stabilityThreshold_nine
#print axioms Roommates.exists_fourStable_ten
#print axioms Roommates.stabilityThreshold_ten
#print axioms Roommates.exists_kStable_odd
#print axioms Roommates.stabilityThreshold_odd
#print axioms Roommates.not_stability_threshold_tight
#print axioms Roommates.stabilityThreshold_exact_le_seven
#print axioms Roommates.stabilityThreshold_exact_le_ten
#print axioms Roommates.not_forall_three_le_stabilityThreshold_eq_ceil_half
#print axioms Roommates.stabilityThreshold_sandwich_of_seven_le
#print axioms Roommates.exists_cyclic_kDynamics
#print axioms Roommates.separation_existence_vs_convergence_seven
#print axioms Roommates.oddCycle_universal_threshold_two

end
