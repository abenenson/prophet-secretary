module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import RunningComparison.Result

/-!
# The finite comparison for the running prophet secretary game

`ProphetSeparation.c_running_eq_c_adaptive_of` and its memory consequences
take `RunningComparison.UpstreamFiniteApproximation` as an explicit hypothesis.
The four limits hold for every model satisfying `RunningComparison.FiniteIdentities`
without any comparison, limiting pair or infimum hypothesis.
The sole package dependency is the parent project.
-/
