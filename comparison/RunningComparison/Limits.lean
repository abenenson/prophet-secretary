module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import RunningComparison.Grid
public import RunningComparison.Prophet

/-!
# Competitive ratios of finite approximations

Under `FiniteIdentities`, `ratio_limit` combines the two value limits for any running game with positive
benchmark. At unit drift, `approximant_limit` identifies the very same sequence
of finite instances used in Singhal's Corollary 13.1.
-/

public section
namespace RunningComparison
open Filter
open scoped Topology
open ProphetSeparation (RunningGame)
variable (M : FiniteIdentities)

/-- Under `FiniteIdentities`, a positive limiting benchmark suffices for the ratio limit. -/
theorem ratio_limit (g : RunningGame) (hp : 0 < g.benchmark) :
    Tendsto (fun m ↦ M.secretary (finiteGame M g m) /
      prophet (finiteGame M g m)) atTop (𝓝 (g.online / g.benchmark)) := by
  exact (online_limit M g).div (prophet_limit M g) hp.ne'

/-- With `FiniteIdentities` and unit drift the approximants recover the running game ratio. -/
theorem approximant_limit (g : RunningGame) (hd : g.d = 1) (hp : 0 < g.benchmark) :
    Tendsto (fun m ↦ M.secretary (approximant M.maxLaw g.a g.Λ m) /
      prophet (approximant M.maxLaw g.a g.Λ m)) atTop (𝓝 (g.online / g.benchmark)) := by
  simpa only [finiteGame_unit M g hd] using ratio_limit M g hp

end RunningComparison
