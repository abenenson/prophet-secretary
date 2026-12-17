module

public import ProphetSeparation.Barrier.Cover
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-!
# A barrier for first-eligible arrivals

On the fixed instance `Barrier.Example.instance8`, eligibility based on the
slot, identity, value and independent randomness gives strictly less than
0.7223 times the prophet. This restriction concerns the first-eligible class
only. A policy with access to the identities previously rejected may choose
a different continuation.
-/

@[expose] public noncomputable section

namespace ProphetSeparation

open MeasureTheory

namespace Barrier.Example

open Upper

/-- One sure label and one hundred million independent competitors. -/
def instance8 : Instance (10^8 + 1) :=
  (grid.profile valid).witness (N := 10^8) (K := 10^16) (by norm_num) (by norm_num)

/-- A common absolute payment bound, independent of the eligibility table. -/
theorem payment (e : FirstEligible (10^8 + 1)) :
    reward instance8 (first e) ≤ 143953805 / 10^8 := by
  refine (span_reward (N := 10^8) (K := 10^16) (by norm_num) (by norm_num) full e).trans ?_
  norm_num [unit, grid]

/-- A positive lower bound for the prophet on this same instance. -/
theorem benchmark : 1992992225 / 10^9 ≤ prophet instance8 := by
  refine le_trans ?_ ((grid.profile valid).witness_prophet (N := 10^8) (K := 10^16)
    (by norm_num) (by norm_num))
  refine le_trans ?_ (add_le_add (add_le_add le_rfl intermediate) le_rfl)
  change _ ≤ unit grid.S grid.base + _ + _
  norm_num [unit, grid]

theorem strict : 143953805 / 10^8 < 7223 / 10000 * prophet instance8 :=
  lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left benchmark (by norm_num))

/-- The payment bound holds for an independent choice of table. If the reward is
nonintegrable, its Bochner integral is zero by convention. -/
theorem mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Ω → FirstEligible (10^8 + 1)) :
    (∫ ω, reward instance8 (first (e ω)) ∂μ) ≤ 143953805 / 10^8 := by
  by_cases h : Integrable (fun ω ↦ reward instance8 (first (e ω))) μ
  · simpa using integral_mono h (integrable_const (143953805 / 10^8 : ℝ))
      (fun ω ↦ payment (e ω))
  · rw [integral_undef h]
    norm_num

end Barrier.Example

open Barrier.Example

/-- Every rule taking the first eligible arrival falls strictly below 0.7223
times the prophet on this single positive-benchmark instance. -/
theorem first_eligible_barrier (e : FirstEligible (10^8 + 1)) :
    reward instance8 (first e) < 7223 / 10000 * prophet instance8 :=
  (payment e).trans_lt strict

/-- The same witness works for any independent random seed. The seed fixes
the entire table before any of the labels or values are observed.
On any probability space the bounded reward has an expectation if it is
almost everywhere measurable. Otherwise its Bochner integral is zero. -/
theorem first_eligible_barrier_mixture {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → FirstEligible (10^8 + 1)) :
    (∫ ω, reward instance8 (first (e ω)) ∂μ) < 7223 / 10000 * prophet instance8 :=
  (mixture μ e).trans_lt strict

end ProphetSeparation
