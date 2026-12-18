module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import RunningComparison.Finite
public import RunningComparison.Limits
public import RunningComparison.Witness

/-!
# Comparison from finite approximations

The existence part of Singhal's Corollary 13.1 supplies a pair, and the limit
part gives its ratio along the finite approximations. The Euler argument gives
the ratio of the same sequence in the first-event model. Uniqueness of limits
then gives `running_witness`. The only comparison input is
`UpstreamFiniteApproximation`.
-/

public section
open RunningComparison

/-- A unit-drift running game has the given finite model's limiting ratio. -/
theorem RunningComparison.running_witness (M : FiniteModel) :
    ∃ g : ProphetSeparation.RunningGame, g.d = 1 ∧ 0 < g.benchmark ∧
      g.online / g.benchmark = M.c := by
  obtain ⟨a, ν, hl⟩ := M.finite_approximations.1
  obtain ⟨g, ha, hd, hν, hp⟩ := limiting_game M hl
  refine ⟨g, hd, hp, tendsto_nhds_unique (approximant_limit M.toFiniteIdentities g hd hp) ?_⟩
  rw [ha, hν]
  exact M.finite_approximations.2 a ν hl

/-- A finite approximation model bounds the running infimum by the adaptive one. -/
theorem ProphetSeparation.c_running_le_c_adaptive_of (h : UpstreamFiniteApproximation) :
    ProphetSeparation.c_running ≤ ProphetSeparation.c_adaptive := by
  obtain ⟨M⟩ := h
  obtain ⟨g, _, hp, hratio⟩ := running_witness M
  exact (ProphetSeparation.c_running_le g hp).trans (hratio.le.trans (sharp_le_adaptive M))
