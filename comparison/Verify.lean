module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RunningComparison
import Lean

/-! Axiom reports for the finite approximation input, comparison and memory bounds. -/

open Lean in
run_cmd do
  let modules := (← getEnv).header.moduleNames
  if modules.any (`ProphetSecretary).isPrefixOf then
    throwError "The conditional comparison imports the external proof package"

#print axioms RunningComparison.FiniteIdentities
#print axioms RunningComparison.FiniteModel
#print axioms RunningComparison.Approximation
#print axioms RunningComparison.UpstreamFiniteApproximation
#print axioms RunningComparison.offers
#print axioms RunningComparison.prophet_eq
#print axioms RunningComparison.bellman_eq
#print axioms RunningComparison.secretary_eq
#print axioms RunningComparison.sharp_le_adaptive
#print axioms RunningComparison.positiveMarks_moment
#print axioms RunningComparison.limiting_game
#print axioms RunningComparison.augmented
#print axioms RunningComparison.slot
#print axioms RunningComparison.finiteGame
#print axioms RunningComparison.maxLaw_cdf
#print axioms RunningComparison.augmented_finite
#print axioms RunningComparison.augmented_tail_integrable
#print axioms RunningComparison.slot_cdf
#print axioms RunningComparison.slot_offer
#print axioms RunningComparison.finite_values
#print axioms RunningComparison.finiteGame_unit
#print axioms RunningComparison.step_nonexpansive
#print axioms RunningComparison.slotGain
#print axioms RunningComparison.gain_error
#print axioms RunningComparison.finite_prophet
#print axioms RunningComparison.prophet_limit
#print axioms RunningComparison.online_limit
#print axioms RunningComparison.ratio_limit
#print axioms RunningComparison.approximant_limit
#print axioms RunningComparison.running_witness
#print axioms ProphetSeparation.c_running_le_c_adaptive_of
#print axioms ProphetSeparation.c_running_eq_c_adaptive_of
#print axioms ProphetSeparation.WidthBarrier.hard_family_at_C_of
#print axioms ProphetSeparation.WidthBarrier.memory_deficit_at_C_of
#print axioms ProphetSeparation.WidthBarrier.joint_obstruction_at_C_of
#print axioms ProphetSeparation.WidthBarrier.matching_rates_at_C_of
#print axioms ProphetSeparation.Flags.adaptive_deficit_at_C_of
