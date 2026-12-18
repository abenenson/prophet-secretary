module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import RunningComparison.Assembly
public import ProphetSeparation.WidthBarrier.Existence.Result

/-!
# Equality of competitive constants and consequences for memory

`c_running_eq_c_adaptive_of` combines the finite approximation argument with the
flag bounds. The separate construction of a negative depletion slice in the
running model then yields the obstructions and rates at the adaptive constant.
-/

public section
open RunningComparison
namespace ProphetSeparation

/-- Under the finite approximation input the two core infima agree. -/
theorem c_running_eq_c_adaptive_of (h : UpstreamFiniteApproximation) :
    c_running = c_adaptive := by
  exact le_antisymm (c_running_le_c_adaptive_of h) c_adaptive_le_c_running

/-- The hard family applies at the adaptive competitive constant. -/
theorem WidthBarrier.hard_family_at_C_of (h : UpstreamFiniteApproximation) :
    ∃ p : WidthBarrier.HardParameters, p.HardFamily c_adaptive := by
  rw [← c_running_eq_c_adaptive_of h]
  exact WidthBarrier.hard_family_running

/-- A fixed number of states gives a strict gap. With one state the gap for
designated records is at least reciprocal in the record budget. -/
theorem WidthBarrier.memory_deficit_at_C_of (h : UpstreamFiniteApproximation) :
    (∀ S : ℕ, 0 < S → WidthBarrier.memoryBound 0 S < c_adaptive) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ,
      WidthBarrier.memoryBound k 1 ≤ c_adaptive - a / (1 + k) := by
  exact WidthBarrier.memory_deficit_of_comparison (c_running_le_c_adaptive_of h)

/-- Simultaneously budgeted states and records incur an inverse polynomial gap. -/
theorem WidthBarrier.joint_obstruction_at_C_of (h : UpstreamFiniteApproximation) :
    ∃ c₂ r : ℝ, 0 < c₂ ∧ 0 < r ∧ ∀ k S : ℕ, 0 < S →
      WidthBarrier.memoryBound k S ≤ c_adaptive - c₂ / (1 + k + (S : ℝ)^r) := by
  exact WidthBarrier.joint_obstruction_of_comparison (c_running_le_c_adaptive_of h)

/-- Matching memory rates for two populations and for each law budget at least three. -/
theorem WidthBarrier.matching_rates_at_C_of (h : UpstreamFiniteApproximation) :
    WidthBarrier.MatchingRates (fun _ ↦ WidthBarrier.TwoPopulations) ∧
      ∀ d : ℕ, 3 ≤ d → WidthBarrier.MatchingRates (fun _ ↦ WidthBarrier.LawTypes d) := by
  exact WidthBarrier.matching_rates_of_comparison (c_running_le_c_adaptive_of h)

/-- The positional flag deficit has matching reciprocal bounds. -/
theorem Flags.adaptive_deficit_at_C_of (h : UpstreamFiniteApproximation) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, 1 ≤ k →
      a / (1 + k) ≤ c_adaptive - Flags.D k ∧
      c_adaptive - Flags.D k ≤ c_adaptive / (4*k + 1) := by
  exact Flags.adaptive_deficit (c_running_le_c_adaptive_of h)

end ProphetSeparation
