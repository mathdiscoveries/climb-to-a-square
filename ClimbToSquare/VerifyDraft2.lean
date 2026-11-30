/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClimbToSquare.PaperDraft2

/-!
# Complete Unified Pure-Kernel Axiom Verification Audit for `ClimbToSquare` (Draft 2)

Prints the Lean 4 kernel axioms used by 100% of public theorems across `ClimbToSquare`
(`Defs`, `InjectivityAndChains`, `ExactFamilies`, `NoEternalAffine`, `ExamplesAndCensus`,
and `PaperDraft2` — `147` core theorems + `8` Draft 2 proposition alignment theorems = `155`
audited declarations). A clean pure-kernel audit must show ONLY Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or any custom axiom.
-/

-- Defs.lean (45 public theorems)
#print axioms ClimbToSquare.step_def
#print axioms ClimbToSquare.brocardStep_def
#print axioms ClimbToSquare.plusTwoStep_def
#print axioms ClimbToSquare.twiceStep_def
#print axioms ClimbToSquare.sqrt_eq_iff
#print axioms ClimbToSquare.sqrt_sq_add_of_le
#print axioms ClimbToSquare.leftover_le_two_mul_sqrt
#print axioms ClimbToSquare.sq_add_leftover
#print axioms ClimbToSquare.leftover_sq_add_of_le
#print axioms ClimbToSquare.isSquare_iff_sqrt_mul_sqrt
#print axioms ClimbToSquare.leftover_eq_zero_iff_isSquare
#print axioms ClimbToSquare.isSquare_sq_add_iff
#print axioms ClimbToSquare.step_eq_add_leftover_add_one
#print axioms ClimbToSquare.step_eq_two_mul_sub_sq_add_one
#print axioms ClimbToSquare.step_eq_two_mul_add_one_sub_sq
#print axioms ClimbToSquare.lt_step
#print axioms ClimbToSquare.step_pos
#print axioms ClimbToSquare.step_sub_bounds
#print axioms ClimbToSquare.step_iterate_strictMono
#print axioms ClimbToSquare.le_step_iterate
#print axioms ClimbToSquare.no_cycles
#print axioms ClimbToSquare.step_of_lt
#print axioms ClimbToSquare.sqrt_step_of_lt
#print axioms ClimbToSquare.leftover_step_of_lt
#print axioms ClimbToSquare.not_isSquare_step_of_lt
#print axioms ClimbToSquare.step_of_ge
#print axioms ClimbToSquare.sqrt_step_of_ge
#print axioms ClimbToSquare.leftover_step_of_ge
#print axioms ClimbToSquare.sqrt_step_eq_or_succ
#print axioms ClimbToSquare.sqrt_le_sqrt_step
#print axioms ClimbToSquare.sqrt_step_le_succ
#print axioms ClimbToSquare.step_door
#print axioms ClimbToSquare.isSquare_step_iff_leftover_eq_sqrt
#print axioms ClimbToSquare.isSquare_step_iff
#print axioms ClimbToSquare.isSquare_step_iff_pos
#print axioms ClimbToSquare.step_eq_sq_iff
#print axioms ClimbToSquare.toClock_valid
#print axioms ClimbToSquare.fromClock_toClock
#print axioms ClimbToSquare.toClock_fromClock
#print axioms ClimbToSquare.toClock_step
#print axioms ClimbToSquare.toClock_iterate
#print axioms ClimbToSquare.isSquare_iff_clock_hand_one
#print axioms ClimbToSquare.conjecture_iff_pos
#print axioms ClimbToSquare.conjecture_iff_strict
#print axioms ClimbToSquare.conjecture_iff_infinitely_many_squares

-- InjectivityAndChains.lean (50 public theorems)
#print axioms ClimbToSquare.prev?_step
#print axioms ClimbToSquare.step_of_prev?_eq_some
#print axioms ClimbToSquare.prev?_eq_none_iff
#print axioms ClimbToSquare.step_injective
#print axioms ClimbToSquare.mem_range_step_iff
#print axioms ClimbToSquare.not_mem_range_step_iff
#print axioms ClimbToSquare.not_mem_range_step_iff_pos
#print axioms ClimbToSquare.not_isSquare_step_add_one
#print axioms ClimbToSquare.chainSource_of_none
#print axioms ClimbToSquare.chainSource_of_some
#print axioms ClimbToSquare.chainAge_of_none
#print axioms ClimbToSquare.chainAge_of_some
#print axioms ClimbToSquare.chainSource_step
#print axioms ClimbToSquare.chainSource_step_iterate
#print axioms ClimbToSquare.chainAge_step
#print axioms ClimbToSquare.prev?_chainSource
#print axioms ClimbToSquare.isSource_chainSource
#print axioms ClimbToSquare.step_iterate_chainAge
#print axioms ClimbToSquare.chainSource_le
#print axioms ClimbToSquare.chain_representation_unique
#print axioms ClimbToSquare.same_chain_iff
#print axioms ClimbToSquare.conjecture_iff_every_chain_infinitely_many_squares
#print axioms ClimbToSquare.mem_blockFinset_iff
#print axioms ClimbToSquare.card_blockFinset
#print axioms ClimbToSquare.card_evenBlockFinset
#print axioms ClimbToSquare.card_sourceFinset
#print axioms ClimbToSquare.evenBlockFinset_subset_blockFinset
#print axioms ClimbToSquare.inside_block_entry
#print axioms ClimbToSquare.chainSource_injOn_evenBlock
#print axioms ClimbToSquare.blockFinset_image_chainSource_eq_even
#print axioms ClimbToSquare.card_chains_in_block
#print axioms ClimbToSquare.chains_in_block_eq_sources
#print axioms ClimbToSquare.blockFinset_filter_isSquare_step
#print axioms ClimbToSquare.card_landers_in_block
#print axioms ClimbToSquare.block_exit_conservation
#print axioms ClimbToSquare.landing_sq_injective
#print axioms ClimbToSquare.brocardStep_sq
#print axioms ClimbToSquare.brocardStep_of_le
#print axioms ClimbToSquare.brocardStep_of_gt
#print axioms ClimbToSquare.not_isSquare_brocardStep_of_not_isSquare
#print axioms ClimbToSquare.not_isSquare_brocardStep_iterate
#print axioms ClimbToSquare.brocardStep_eq_self_iff_isSquare
#print axioms ClimbToSquare.brocardStep_eventually_const_iff_isSquare
#print axioms ClimbToSquare.not_isSquare_plusTwoStep
#print axioms ClimbToSquare.not_isSquare_plusTwoStep_iterate
#print axioms ClimbToSquare.step_add_one_eq_brocardStep
#print axioms ClimbToSquare.brocardStep_iterate_eq_step_add_one
#print axioms ClimbToSquare.conjecture_iff_brocard_hits_sq_add_one
#print axioms ClimbToSquare.twiceStep_eternal_orbit
#print axioms ClimbToSquare.twiceStep_eternal_never_square

-- ExactFamilies.lean (10 public theorems)
#print axioms ClimbToSquare.step_iterate_inside_block
#print axioms ClimbToSquare.step_iterate_wrap_block
#print axioms ClimbToSquare.exists_unique_block_wrap
#print axioms ClimbToSquare.one_block_law
#print axioms ClimbToSquare.one_block_law_sq
#print axioms ClimbToSquare.family_mersenne
#print axioms ClimbToSquare.exists_unique_even_entry_landing_in_block
#print axioms ClimbToSquare.family_pow2_sub_two
#print axioms ClimbToSquare.family_deficit_source
#print axioms ClimbToSquare.all_lt_sq_land_of_block_even_land

-- NoEternalAffine.lean (20 public theorems)
#print axioms ClimbToSquare.blockCoeff_periodic
#print axioms ClimbToSquare.blockCoeff_bounds
#print axioms ClimbToSquare.blockCoeff_all_ones
#print axioms ClimbToSquare.blockCoeff_eval
#print axioms ClimbToSquare.affineSlope_periodic
#print axioms ClimbToSquare.affineIntercept_periodic
#print axioms ClimbToSquare.affineSlope_pos_le_one
#print axioms ClimbToSquare.periodic_orbit_eq_affine
#print axioms ClimbToSquare.affineSlope_step
#print axioms ClimbToSquare.exp_eq_of_affineSlope_eq
#print axioms ClimbToSquare.affineSlope_eq_shift
#print axioms ClimbToSquare.affine_solution_forces_all_ones
#print axioms ClimbToSquare.no_periodic_clock_pattern
#print axioms ClimbToSquare.blockWrapExp_exists
#print axioms ClimbToSquare.blockWrapExp_spec
#print axioms ClimbToSquare.orbitBlockState_valid
#print axioms ClimbToSquare.step_iterate_orbitBlockTime
#print axioms ClimbToSquare.orbitBlockState_rec
#print axioms ClimbToSquare.no_eventually_periodic_block_pattern
#print axioms ClimbToSquare.no_eternal_affine_family

-- ExamplesAndCensus.lean (22 public theorems)
#print axioms ClimbToSquare.doubleJumpAux_sound
#print axioms ClimbToSquare.validJumpState_init
#print axioms ClimbToSquare.validJumpState_stepJump
#print axioms ClimbToSquare.validJumpState_runBlocksPow2
#print axioms ClimbToSquare.exact_landing_of_validJumpState
#print axioms ClimbToSquare.checkEvenBlockSlice_sound
#print axioms ClimbToSquare.example_climb_2
#print axioms ClimbToSquare.example_climb_3
#print axioms ClimbToSquare.example_climb_7
#print axioms ClimbToSquare.example_climb_5
#print axioms ClimbToSquare.example_clock_7
#print axioms ClimbToSquare.example_doors_1_to_7
#print axioms ClimbToSquare.example_climb_15
#print axioms ClimbToSquare.example_brocard_from_7_orbit_20
#print axioms ClimbToSquare.example_brocard_from_7_never_square
#print axioms ClimbToSquare.example_record_sq_18
#print axioms ClimbToSquare.example_chain_from_zero_squares
#print axioms ClimbToSquare.block_99_hand_187_lands
#print axioms ClimbToSquare.slow_start_2602
#print axioms ClimbToSquare.slow_start_sq_51
#print axioms ClimbToSquare.all_lt_10000_land
#print axioms ClimbToSquare.all_le_3000_land

-- PaperDraft2.lean (8 public theorems)
#print axioms ClimbToSquare.toClock_door
#print axioms ClimbToSquare.conjecture_iff_brocard_hits_sq_add_one_pos
#print axioms ClimbToSquare.one_block_law_sq_pos
#print axioms ClimbToSquare.paper_prop1_structure
#print axioms ClimbToSquare.paper_prop2_chains_blocks
#print axioms ClimbToSquare.paper_prop3_exact_families
#print axioms ClimbToSquare.paper_thm4_no_periodic_branch_pattern
#print axioms ClimbToSquare.paper_prop5_kernel_verification
