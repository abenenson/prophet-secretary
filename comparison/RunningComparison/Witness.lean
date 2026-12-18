module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import RunningComparison.Input
public import ProphetSeparation.WidthBarrier.Running

/-!
# From limiting marks to a running game

`limiting_game` retains the sure price and mark measure of Singhal's limiting
instance and gives the running game unit drift.
-/

public section
namespace RunningComparison

open MeasureTheory Set
open ProphetSeparation (RunningGame)

/-- Finite mass and a bounded positive support give a finite first moment. -/
theorem positiveMarks_moment {ν : Law} {B : ℝ}
    (h : positiveMarks ν B) : Integrable id ν := by
  let : IsFiniteMeasure ν := ⟨h.1⟩
  apply (integrable_const B).mono' measurable_id.aestronglyMeasurable
  filter_upwards [h.2] with x hx
  simpa only [id_eq, Real.norm_of_nonneg hx.1.le] using hx.2

/-- The limiting sure offer and marks define a unit-drift game with positive benchmark. -/
theorem limiting_game (M : FiniteModel) {a : ℝ} {ν : Law}
    (h : limiting M.restrictedValue M.restrictedBenchmark M.c a ν) :
    ∃ g : RunningGame, g.a = a ∧ g.d = 1 ∧ g.Λ = ν ∧ 0 < g.benchmark := by
  obtain ⟨ha, ⟨_, hν⟩, _⟩ := h
  let g : RunningGame := ⟨a, 1, ν, ha.le, zero_le_one, ⟨hν.1⟩,
    hν.2.mono fun _ hx ↦ hx.1, positiveMarks_moment hν⟩
  refine ⟨g, rfl, rfl, rfl, add_pos_of_pos_of_nonneg (add_pos zero_lt_one ha) ?_⟩
  exact integral_nonneg fun _ ↦ sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))

end RunningComparison
