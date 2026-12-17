module

public import ProphetSeparation.Calibration.Path
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primitives of decreasing clock speeds

Both the true elapsed-time clock and the nominal polygon define a
nonnegative primitive. Extend that primitive by zero on the negative
half-line, keeping denominators positive on the whole line.
-/

@[expose] public noncomputable section

namespace ProphetSeparation.Calibration


open Set

open Clock

/-- Data for a decreasing speed and its primitive. -/
structure Drift where
  G : ℝ → ℝ
  T : ℝ → ℝ
  cont : ContinuousOn G (Ici 0)
  anti : AntitoneOn G (Ici 0)
  bounds : ∀ z, 0 ≤ z → G z ∈ Icc (0 : ℝ) (261 / 100)
  integral : ∀ z, 0 ≤ z → T z = ∫ x in (0 : ℝ)..z, G x
  left : ∀ z, z ≤ 0 → T z = 0

variable {n : ℕ} {I : Instance n} {w : Selector n}

/-- The true drift, without any horizon assumption. -/
def actual (s : Schedule I w (720 / 1000)) : Drift where
  G := speed s
  T := timeAt s
  cont := speed_cont s
  anti := speed_anti s
  bounds z _ := by
    have h := speed_bounds s z
    constructor <;> linarith only [h.1, h.2]
  integral _ hz := time_eq_integral_to s hz
  left z hz := by
    apply (s.clock_strict.injOn (timeAt_nonneg s z) le_rfl)
    have ht := (s.reaches (max z 0) (le_max_right _ _)).choose_spec.2
    rw [timeAt, ht, max_eq_right hz, mul_zero, s.clock_zero]

namespace Drift

open intervalIntegral

variable (D : Drift) {x y d : ℝ}

/-- Constant extension of the speed to the left of the origin. -/
def flow (z : ℝ) := D.G (max z 0)

theorem flow_cont : Continuous D.flow :=
  D.cont.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _

theorem T_zero : D.T 0 = 0 := D.left 0 le_rfl

theorem T_flow (hx : 0 ≤ x) : D.T x = ∫ t in (0 : ℝ)..x, D.flow t := by
  rw [D.integral x hx]
  apply integral_congr
  rw [uIcc_of_le hx]
  intro y hy
  rw [flow, max_eq_left hy.1]

theorem T_cont : Continuous D.T := by
  have he : D.T = fun z ↦ ∫ t in (0 : ℝ)..max z 0, D.flow t := by
    ext z
    rcases le_total 0 z with h | h
    · rw [max_eq_left h, D.T_flow h]
    · rw [D.left z h, max_eq_right h, integral_same]
  rw [he]
  exact (continuous_primitive D.flow_cont.intervalIntegrable 0).comp
    (continuous_id.max continuous_const)

theorem T_deriv (hx : 0 < x) : HasDerivAt D.T (D.G x) x := by
  have h := integral_hasDerivAt_right (D.flow_cont.intervalIntegrable 0 x)
    D.flow_cont.aestronglyMeasurable.stronglyMeasurableAtFilter D.flow_cont.continuousAt
  have he : D.flow x = D.G x := by rw [flow, max_eq_left hx.le]
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hx] with t ht using D.T_flow ht

theorem T_sub (hx : 0 ≤ x) (hy : 0 ≤ y) :
    D.T y - D.T x = ∫ t in x..y, D.flow t := by
  rw [D.T_flow hx, D.T_flow hy]
  exact sub_eq_of_eq_add' (integral_add_adjacent_intervals
    (D.flow_cont.intervalIntegrable _ _) (D.flow_cont.intervalIntegrable _ _)).symm

theorem T_nonneg (x : ℝ) : 0 ≤ D.T x := by
  rcases le_total x 0 with h | h
  · exact (D.left x h).ge
  rw [D.integral _ h]
  exact integral_nonneg h fun t ht ↦ (D.bounds t ht.1).1

theorem T_mono : Monotone D.T := by
  intro x y h
  rcases le_total x 0 with hx | hx
  · rw [D.left _ hx]
    exact D.T_nonneg _
  apply sub_nonneg.mp
  rw [D.T_sub hx (hx.trans h)]
  exact integral_nonneg h fun t _ ↦ (D.bounds _ (le_max_right t 0)).1

theorem T_le (hx : 0 ≤ x) : D.T x ≤ 261 / 100 * x := by
  rw [D.integral x hx]
  have hi := (D.cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hx
  refine (integral_mono_on hx hi (intervalIntegrable_const (c := 261 / 100))
    fun t ht ↦ (D.bounds t ht.1).2).trans_eq ?_
  rw [integral_const, smul_eq_mul, sub_zero, mul_comm]

/-- The same elapsed interval gains less primitive when shifted to the right. -/
theorem shift (hx : 0 ≤ x) (hy : x ≤ y) (hd : 0 ≤ d) :
    D.T (y + d) - D.T (x + d) ≤ D.T y - D.T x := by
  rw [D.T_sub (add_nonneg hx hd) (add_nonneg (hx.trans hy) hd), D.T_sub hx (hx.trans hy),
    ← integral_comp_add_right]
  refine integral_mono_on hy ((D.flow_cont.comp (continuous_id.add continuous_const)).intervalIntegrable
    _ _) (D.flow_cont.intervalIntegrable _ _) ?_
  intro t _
  exact D.anti (le_max_right _ _) (le_max_right _ _) (max_le_max (le_add_of_nonneg_right hd) le_rfl)

end Drift

end ProphetSeparation.Calibration
