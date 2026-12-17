module

public import ProphetSeparation.Calibration.Coverage
public import ProphetSeparation.Calibration.Transfer
import Mathlib.Tactic.NormNum

/-!
# A first-eligible guarantee of 0.720

The kernel-checked certificate uses a 64 × 64 grid of crossing
times and prior masses, with 128 columns for the clock deficit.
Its lower availability and upper bill differ by 25094880 / 10^12.

The priority selector chooses a maximum even on ties. Its clock
windows give a first-eligible date rule. Transferring this rule to
positions yields the guarantee for every finite instance.
-/

public noncomputable section

namespace ProphetSeparation

namespace Calibration

variable {n : ℕ} {I : Instance n} {hn : 0 < n}

/-- At the target speed the calibrated clock traverses the unit interval in less than one. -/
theorem integral_speed_lt_one (s : Clock.Schedule I (priority hn) (720 / 1000)) :
    (∫ z in (0 : ℝ)..1, speed s z) < 1 := by
  by_contra! h
  have hb : (532225503081 : ℝ) / 10^12 ≤ 532200408201 / 10^12 :=
    Grid.availability_lower.trans (Grid.nominal_plan.bound s h Grid.menu Grid.prices_book)
  norm_num at hb

/-- The calibrated threshold is reached by time one. -/
theorem fits (s : Clock.Schedule I (priority hn) (720 / 1000)) :
    (720 : ℝ) / 1000 ≤ s.clock 1 :=
  fits_of_integral s (integral_speed_lt_one s).le

end Calibration

/-- A first-eligible strategy attaining 0.720 from the kernel-checked certificate. -/
theorem calibrated_first {n : ℕ} (I : Instance n) :
    ∃ e : FirstEligible n, (720 / 1000) * prophet I ≤ reward I (first e) :=
  Calibration.table_of_time (fun _ _ s ↦ Calibration.integral_speed_lt_one s) I

/-- The kernel-checked certificate gives a first-eligible ratio of at least 0.720. -/
theorem c_first_ge_720 : (720 : ℝ) / 1000 ≤ c_first :=
  le_c_first fun _ I ↦ calibrated_first I

/-- The first-eligible lower bound from the kernel-checked certificate also bounds c_adaptive. -/
theorem c_adaptive_ge_720 : (720 : ℝ) / 1000 ≤ c_adaptive :=
  c_first_ge_720.trans Calibration.first_le_full

end ProphetSeparation
