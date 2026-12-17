module

public import ProphetSeparation.Conflict.Adaptive
public import ProphetSeparation.Conflict.Benchmark
import Mathlib.Tactic.Linarith

/-!
# Adaptive separation on a single finite instance

`adaptive_separation` and `adaptive_separation_mixture` put the adaptive
optimum and the first-eligible payments on opposite sides of a common
threshold. `conflict` and `conflict_mixture` give the resulting strict gap.
All four claims concern the same finite instance. The comparison between
worst-case guarantees over all instances is `c_first_add_le_c_adaptive` in `WindowStrong.Result`.
-/

@[expose] public noncomputable section

namespace ProphetSeparation

open Barrier.Example MeasureTheory

/-- The adaptive optimum earns at least 0.722716 times the prophet on this instance. -/
theorem adaptive_lower :
    722716 / 10^6 * prophet instance8 ≤ online instance8 := by
  exact (mul_le_mul_of_nonneg_left Conflict.benchmark_upper
    (by norm_num : (0 : ℝ) ≤ 722716 / 10^6)).trans
    (le_trans (by norm_num) Conflict.adaptive)

/-- On this single instance every first-eligible rule loses strictly more
than 0.000416 times the prophet relative to the adaptive optimum. -/
theorem conflict (e : FirstEligible (10^8 + 1)) :
    online instance8 - reward instance8 (first e) > 416 / 10^6 * prophet instance8 := by
  linarith only [adaptive_lower, first_eligible_barrier e]

/-- The normalized gap holds for any independent seed. A nonintegrable
reward has Bochner integral zero by convention. -/
theorem conflict_mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (e : Ω → FirstEligible (10^8 + 1)) :
    online instance8 - (∫ ω, reward instance8 (first (e ω)) ∂μ) >
      416 / 10^6 * prophet instance8 := by
  linarith only [adaptive_lower, first_eligible_barrier_mixture μ e]

/-- The adaptive advantage exceeds 0.000829 in the price units of the original game. -/
theorem conflict_absolute (e : FirstEligible (10^8 + 1)) :
    online instance8 - reward instance8 (first e) > 829 / 10^6 := by
  linarith only [Conflict.adaptive, payment e]

/-- The absolute advantage persists under independent mixing, including the case
where the Bochner integral is zero by convention. -/
theorem conflict_absolute_mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (e : Ω → FirstEligible (10^8 + 1)) :
    online instance8 - (∫ ω, reward instance8 (first (e ω)) ∂μ) > 829 / 10^6 := by
  linarith only [Conflict.adaptive, mixture μ e]

/-- One finite witness separates the two classes on opposite sides of
0.7223, with an explicit margin on the adaptive side. -/
theorem adaptive_separation (e : FirstEligible (10^8 + 1)) :
    reward instance8 (first e) < 7223 / 10000 * prophet instance8 ∧
      722716 / 10^6 * prophet instance8 ≤ online instance8 := by
  exact ⟨first_eligible_barrier e, adaptive_lower⟩

/-- The same separation for first-eligible rules with an independent seed.
For a nonintegrable reward the Bochner integral is zero by convention. -/
theorem adaptive_separation_mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (e : Ω → FirstEligible (10^8 + 1)) :
    (∫ ω, reward instance8 (first (e ω)) ∂μ) < 7223 / 10000 * prophet instance8 ∧
      722716 / 10^6 * prophet instance8 ≤ online instance8 := by
  exact ⟨first_eligible_barrier_mixture μ e, adaptive_lower⟩

end ProphetSeparation
